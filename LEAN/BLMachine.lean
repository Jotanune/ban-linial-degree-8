import Init

/-! Computable part of the proof checker. The correctness proofs and graph
    models import this file. No graph hypothesis is implemented as an oracle. -/

namespace BL.Graph

/-- Sharp upper corrections for sets of sizes zero, one and two. -/
def p10Fix (b : Int) : Int :=
  if b ≤ 0 then 6 else if b = 1 then 3 else if b = 2 then 1 else 0

def p10Small (k ε n : Int) : Int :=
  max 0 (2*(n-k)-ε) + p10Fix (2*k+ε-n)

end BL.Graph

namespace BL.Mask
open BL.Graph

structure State where
  n : Nat
  eps : Int
  a0 : Int
  a1 : Int
  f0 : Int
  f1 : Int
  adj : Array Nat
  c0 : Array Int
  c1 : Array Int
  deriving DecidableEq, Inhabited, Repr

def State.a (s : State) (z : Bool) : Int := if z then s.a1 else s.a0

def State.f (s : State) (z : Bool) : Int := if z then s.f1 else s.f0

def State.c (s : State) (z : Bool) (i : Nat) : Int :=
  if z then s.c1[i]?.getD 0 else s.c0[i]?.getD 0

def State.ad (s : State) (i : Nat) := s.adj[i]?.getD 0

def full (n : Nat) : Nat := 2^n-1

structure Limits where
  floor : Int
  extra : Int
  rank : Nat
  deriving DecidableEq, Inhabited, Repr

def sumIx (b : Nat) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumIx b f n + if b.testBit n then f n else 0

def slowCount (n b : Nat) := (sumIx b (fun _ => 1) n).toNat

/-- The kernel checks these byte populations in BLBits.bytePop_small. -/
def byteWeights : Array Nat := #[
  0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,
  1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,
  1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,
  2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,
  1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,
  2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,
  2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,
  3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,
  1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,
  2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,
  2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,
  3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,
  2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,
  3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,
  3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,
  4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8]

def bytePop (x : Nat) := byteWeights[x%256]?.getD 0

def pop (n b : Nat) :=
  let x := b &&& full n
  if n ≤ 8 then bytePop x
  else if n ≤ 16 then bytePop x + bytePop (x >>> 8)
  else if n ≤ 24 then bytePop x + bytePop (x >>> 8) + bytePop (x >>> 16)
  else slowCount n b

def diff (n a b : Nat) := a &&& (full n ^^^ b)

def State.edges (s : State) (b : Nat) : Int :=
  (sumIx b (fun i => (pop s.n (s.ad i &&& b) : Int)) s.n) / 2

def State.cross (s : State) (z : Bool) (b : Nat) := sumIx b (s.c z) s.n

def State.ex (s : State) (z : Bool) (b : Nat) : Int :=
  s.edges b + s.cross z b - 3*(pop s.n b : Int) - s.f z

/-- Loss of the bound at distance j from the two middle sizes. -/
def loss (E b j : Int) : Int :=
  if j ≤ 2 then -E else if b = 2 then
    if j = 3 then 1-E else if j = 4 then 1 else if j = 5 then 2-E else 2
  else b

def cap (E b k t : Int) : Int :=
  max 0 (2*t-E) + loss E b (max (-t) (t-E)) + max (p10Fix (k+t)) (p10Fix (k+E-t))

def State.maxC (s : State) (z : Bool) : Nat → Int
  | 0 => 0
  | i+1 => max (s.maxC z i) (s.c z i)

def State.estimate (s : State) (p : Limits) (z : Bool) : Int :=
  s.a z + max (s.maxC z s.n) (max ((8-s.eps+s.f z)/3)
    ((s.cross z (full s.n) - 11 - 2*s.f z - 2*p.extra)/2))

def State.floorAt (s : State) (p : Limits) : Int :=
  max p.floor (max (s.estimate p false) (s.estimate p true))

def checkAll (b : Nat) (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | j+1 => (!b.testBit j || f j) && checkAll b f j

def State.pin (s : State) (z : Bool) (b : Nat) : Bool :=
  checkAll b (fun i => decide (4 ≤ s.c z i + (pop s.n (s.ad i &&& b) : Int))) s.n

def State.present (s : State) (k : Int) (z : Bool) (b : Nat) : Bool :=
  decide (s.a z < k ∨ -4 ≤ s.f z ∨ 0 < pop s.n b)

def flipSet (n b : Nat) := full n ^^^ b

def State.shift (s : State) (z : Bool) (b : Nat) := (pop s.n b : Int) - s.a z

def State.force (s : State) (p : Limits) (k : Int) (z : Bool) (b : Nat) : Bool :=
  let t := s.shift z b
  let y := s.ex (!z) (flipSet s.n b)
  decide ((t < s.eps ∧ -s.eps ≤ s.ex z b) ∨ (t ≤ s.eps ∧ -s.eps < y) ∨
    p.extra + p10Fix (k + s.eps - t) < y)

def State.tooMany (s : State) (p : Limits) (k : Int) (z : Bool) (b : Nat) : Bool :=
  decide (cap s.eps p.extra k (s.shift z b) < s.ex z b)

def State.small (s : State) (k : Int) (b : Nat) : Bool :=
  let n := pop s.n b
  decide (3 ≤ n ∧ 3*(n:Int)-6+p10Small k s.eps n < s.edges b)

def State.dense (s : State) (k : Int) (b : Nat) : Bool :=
  let n := pop s.n b
  decide (0 < n ∧ (n:Int)+3 ≤ 2*k+s.eps ∧ 5*(n:Int) < s.edges b + 2*k + s.eps + 6) &&
    checkAll b (fun i => decide (4 ≤ pop s.n (s.ad i &&& b))) s.n

structure Request where
  left : Option Nat
  right : Option Nat
  need : Nat
  deriving Inhabited, Repr, DecidableEq

def Request.side (r : Request) (z : Bool) := if z then r.right else r.left

def Request.only (z : Bool) (b : Nat) : Request :=
  if z then ⟨none,some b,0⟩ else ⟨some b,none,0⟩

def State.lowMark (s : State) (z : Bool) (b d : Nat) : Nat → Option Nat
  | 0 => none
  | i+1 =>
    if b.testBit i && decide (s.c z i + (pop s.n (s.ad i &&& b) : Int) ≤ d) then some i
    else s.lowMark z b d i

def State.peel (s : State) (z : Bool) (d : Nat) : Nat → Nat → Bool
  | 0, b => b == 0
  | fuel+1, b =>
    if b = 0 then true else
    match s.lowMark z b d s.n with
    | none => false
    | some i => s.peel z d fuel (diff s.n b (2^i))

def State.tooCheap (s : State) (p : Limits) (z : Bool) (b : Nat) : Bool :=
  let t := s.shift z b
  decide (p.rank ≤ t ∧ t - s.eps - p.rank < s.ex z b) && s.peel z 4 s.n b

def State.usable (s : State) (p : Limits) (k : Int) (z : Bool) (b : Nat) : Bool :=
  let t := s.shift z b
  let c := flipSet s.n b
  let a := s.peel z 4 s.n b
  (a && decide ((p.rank:Int)+1 ≤ t)) ||
    ((a || decide ((p.rank:Int) ≤ s.eps-t+1)) &&
      (s.peel (!z) 3 s.n c || s.force p k (!z) c))

def State.priceLow (s : State) (p : Limits) (z : Bool) (b : Nat) : Int :=
  4 + s.ex z b + s.eps + p.rank - s.shift z b

/-- A marked core inside w rules out a second core in the entire
    complement of w, even when it contains both unmarked sets. -/
def State.unionAsk (s : State) (k : Int) (b w : Nat) : Bool :=
  decide (0 < pop s.n b ∧ (b &&& w) = b ∧ (pop s.n w : Int) < 2*k+s.eps) &&
    checkAll b (fun i => decide (4 ≤ pop s.n (s.ad i &&& b))) s.n &&
    checkAll (flipSet s.n w) (fun i => decide (pop s.n (s.ad i &&& w) ≤ 4)) s.n

inductive Hint where
  | join (b w : Nat)
  | price (z : Bool) (b : Nat)
  | cap (z : Bool) (b : Nat)
  | small (b : Nat)
  | dense (b : Nat)
  | rest (z : Bool)
  | one (z : Bool) (b w : Nat)
  | both (b : Nat)
  deriving Repr, Inhabited

def inspect (p : Limits) (s : State) (k : Int) : Hint → Option Request
  | .join b w =>
    if s.unionAsk k b w then some ⟨some (flipSet s.n w),some (flipSet s.n w),w⟩
    else none
  | .price z b => if s.tooCheap p z b then some ⟨none,none,0⟩ else none
  | .cap z b => if s.tooMany p k z b then some ⟨none,none,0⟩ else none
  | .small b => if s.small k b then some ⟨none,none,0⟩ else none
  | .dense b => if s.dense k b then some ⟨none,none,0⟩ else none
  | .rest z => if s.present k z 0 then some (.only z 0) else none
  | .one z b w =>
    if (w &&& b) = w ∧ s.present k z w ∧ s.pin z w ∧ s.force p k z b then
      some (.only z w)
    else none
  | .both b =>
    let w := flipSet s.n b
    if s.present k false b && s.present k true w && s.pin false b && s.pin true w then
      some ⟨some b,some w,0⟩
    else none

def collect (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => collect f i ||| (if f i then 2^i else 0)

def State.positive (s : State) (z : Bool) : Nat :=
  collect (fun i => decide (0 < s.c z i)) s.n

structure Row where
  z : Bool
  d : Nat
  q : Nat
  deriving Repr, Inhabited, DecidableEq

def State.nextA (s : State) (u : Row) (w : Bool) :=
  if w = u.z then s.a w + 1 else s.a w

def State.nextF (s : State) (u : Row) (w : Bool) :=
  if w = u.z then s.f w + (u.d:Int) - 3 else s.f w

def State.nextC (s : State) (u : Row) (w : Bool) (i : Nat) : Int :=
  if i = s.n then
    if w = u.z then u.d else 8 - (u.d:Int) - pop s.n u.q
  else if w = u.z ∧ u.q.testBit i then s.c w i - 1 else s.c w i

def State.nextAd (s : State) (u : Row) (i : Nat) : Nat :=
  if i = s.n then u.q &&& full s.n else
    (s.ad i &&& full s.n) ||| (if u.q.testBit i then 2^s.n else 0)

def State.step (s : State) (u : Row) : State :=
  ⟨s.n+1,s.eps,s.nextA u false,s.nextA u true,s.nextF u false,s.nextF u true,
    Array.ofFn (fun i : Fin (s.n+1) => s.nextAd u i),
    Array.ofFn (fun i : Fin (s.n+1) => s.nextC u false i),
    Array.ofFn (fun i : Fin (s.n+1) => s.nextC u true i)⟩

/-- A single lower bound suffices. The dual cut inequality is the same
    after subtracting the two degree sums from eight times the orders. -/
def lower (p : Limits) (s : State) (k : Int) (z : Bool) (b : Nat) :=
  3 + s.ex z b - cap s.eps p.extra k (s.shift z b - 1)

def lowTest (p : Limits) (s : State) (k : Int) (z : Bool) (b : Nat) (strong : Bool) :=
  if strong && s.usable p k z b then max (lower p s k z b) (s.priceLow p z b)
  else lower p s k z b

def upper (s : State) (k : Int) (b : Nat) : Int :=
  let t := pop s.n b
  if t < 2 then 10 else 3*(t:Int)-3-s.edges b+p10Small k s.eps (t+1)

def clip (n w d lo hi : Nat) :=
  if d+pop n lo = 8 then lo
  else if d+pop n (lo &&& w) = 3 then diff n hi w ||| lo else hi

/-- An untrusted stream encodes unsigned integers in base 32. The limit
    bounds the parser even for corrupt encodings. -/
def digits (data : ByteArray) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel+1, i =>
    if h : i < data.size then
      let x := data[i].toNat
      if x < 48 || x > 111 then none else
      if x < 80 then some (x-48,i+1) else
        match digits data fuel (i+1) with
        | none => none
        | some (u,j) => some (x-80+32*u,j)
    else none

def readNum (data : ByteArray) (i : Nat) := digits data 7 i

abbrev Output := Option (List Row × Nat)

def chain (first : Output) (second : Nat → Output) : Output :=
  match first with
  | none => none
  | some (xs,i) =>
    match second i with
    | none => none
    | some (ys,j) => some (xs ++ ys,j)

/-- Each recursive step either splits the interval or saturates one
    inequality. Any cut mask in a certificate is just a suggested test. -/
def maskCover (data : ByteArray) (p : Limits) (s : State) (k : Int)
    (z : Bool) (w d need : Nat) : Nat → Nat → Nat → Nat → Output
  | 0, _, _, _ => none
  | fuel+1, lo, a, i =>
    if (d+pop s.n lo ≤ 8 ∧ d+pop s.n (lo &&& w) ≤ 3) ∧
        (need = 0 ∨ 5 ≤ pop s.n (clip s.n w d lo a &&& need)) then
      let hi := clip s.n w d lo a
      match readNum data i with
      | none => none
      | some (op,j) =>
        if op = 0 then
          if lo = hi then some ([⟨z,d,lo &&& full s.n⟩],j) else none
        else
          let b := (op-1)/4
          if op%4 = 1 then
            if b < s.n then
              chain (maskCover data p s k z w d need fuel lo (diff s.n hi (2^b)) j)
                (maskCover data p s k z w d need fuel (lo ||| (2^b)) hi)
            else none
          else if op%2 = 0 then
            let hit := (d:Int)+pop s.n (hi &&& b)
            let target := lowTest p s k z b (op%4 == 0)
            if hit < target then some ([],j) else if hit = target then
              maskCover data p s k z w d need fuel (lo ||| (hi &&& b)) hi j
            else none
          else if op%4 = 3 then
            let hit := (pop s.n (lo &&& b) : Int)
            let bound := upper s k b
            if bound < hit then some ([],j) else if bound = hit then
              maskCover data p s k z w d need fuel lo (diff s.n hi b ||| lo) j
            else none
          else none
    else some ([],i)

def lanes : List (Bool × Nat) :=
  [(false,0),(false,1),(false,2),(false,3),(true,0),(true,1),(true,2),(true,3)]

def cover (data : ByteArray) (p : Limits) (s : State) (k : Int)
    (req : Request) : List (Bool × Nat) → Nat → Output
  | [], i => some ([],i)
  | (z,d)::ds, i =>
    match req.side z with
    | none => cover data p s k req ds i
    | some w =>
      if lowTest p s k z 0 (p.rank == 1) ≤ d then
        chain (maskCover data p s k z w d req.need (s.n+1) 0 (s.positive z) i)
          (cover data p s k req ds)
      else cover data p s k req ds i

def children (data : ByteArray) (p : Limits) (s : State) (hint : Hint) (i : Nat) : Output :=
  let k := s.floorAt p
  match inspect p s k hint with
  | none => none
  | some req => cover data p s k req lanes i

/-- Entries of perm map target indices to source indices.
The first entry of each removed list is the last one added to that source side. -/
structure Projection where
  flip : Bool
  perm : Array Nat
  left : List Nat
  right : List Nat
  deriving DecidableEq, Inhabited, Repr

namespace Projection

def source (w : Projection) (i : Nat) : Nat := w.perm[i]?.getD 0

def side (w : Projection) (z : Bool) : Bool := if w.flip then !z else z

def bits : List Nat → Nat
  | [] => 0
  | i :: is => 2^i ||| bits is

def away (w : Projection) (z : Bool) : Nat := bits (if z then w.right else w.left)

def kept (w : Projection) (n : Nat) := bits ((List.range n).map w.source)

def peel (s : State) (z : Bool) : List Nat → Bool
  | [] => true
  | i :: is => decide (i < s.n) &&
    decide (s.c z i + (pop s.n (s.ad i &&& bits is) : Int) ≤ 3) && peel s z is

def each (n : Nat) (f : Nat → Bool) := (List.range n).all f

def sideOK (s t : State) (w : Projection) (z : Bool) : Bool :=
  let u := w.side z
  let b := w.away u
  decide (t.a z = s.a u - pop s.n b) &&
    decide (t.f z = -s.ex u b) &&
    each t.n (fun i => decide (t.c z i =
      s.c u (w.source i) + pop s.n (s.ad (w.source i) &&& b)))

def tableOK (s t : State) (w : Projection) : Bool :=
  each t.n (fun i => decide (w.source i < s.n) &&
    each t.n (fun j => decide ((t.ad i).testBit j =
      (s.ad (w.source i)).testBit (w.source j))))

end Projection

def projectionOK (s t : State) (w : Projection) : Bool :=
  decide (t.eps = s.eps) &&
  decide (w.away false &&& w.away true = 0) &&
  decide (w.kept t.n = diff s.n (full s.n) (w.away false ||| w.away true)) &&
  decide (pop s.n (w.kept t.n) = t.n) &&
  w.tableOK s t &&
  Projection.peel s false w.left && Projection.peel s true w.right &&
  w.sideOK s t false && w.sideOK s t true

abbrev Book := Array State

abbrev Result := Option (Book × Nat)

abbrev Run := Book → Nat → Result

def readHint (data : ByteArray) (tag pos : Nat) : Option (Hint × Nat) := do
  match tag with
  | 0 | 1 =>
    let (b,i) ← readNum data pos
    return (.cap (tag == 1) b,i)
  | 2 =>
    let (b,i) ← readNum data pos
    return (.small b,i)
  | 3 =>
    let (b,i) ← readNum data pos
    return (.dense b,i)
  | 4 | 5 => return (.rest (tag == 5),pos)
  | 6 | 7 =>
    let (b,i) ← readNum data pos
    let (w,j) ← readNum data i
    return (.one (tag == 7) b w,j)
  | 8 =>
    let (b,i) ← readNum data pos
    return (.both b,i)
  | 10 | 11 =>
    let (b,i) ← readNum data pos
    return (.price (tag == 11) b,i)
  | 12 =>
    let (b,i) ← readNum data pos
    let (w,j) ← readNum data i
    return (.join b w,j)
  | _ => none

def readIndices (data : ByteArray) (n : Nat) : Nat → Nat → Option (List Nat × Nat)
  | 0, pos => some ([],pos)
  | cnt+1, pos => do
    let (x,i) ← readNum data pos
    if x ≥ n then none else
    let (xs,j) ← readIndices data n cnt i
    return (x::xs,j)

def readProjection (data : ByteArray) (n m pos : Nat) : Option (Projection × Nat) := do
  let (f,i) ← readNum data pos
  let (l,j) ← readNum data i
  let (r,k) ← readNum data j
  if f > 1 || l+r+m != n then none else
  let (left,a) ← readIndices data n l k
  let (right,b) ← readIndices data n r a
  let (perm,c) ← readIndices data n m b
  return (⟨f == 1,perm.toArray,left,right⟩,c)

def reuse (data : ByteArray) (s : State) (book : Book) (pos : Nat) : Result :=
  match readNum data pos with
  | none => none
  | some (idx,i) =>
    match book[idx]? with
    | none => none
    | some t =>
      match readProjection data s.n t.n i with
      | none => none
      | some (w,j) => if projectionOK s t w then some (book,j) else none

def visitRows (visit : State → Run) (s : State) : List Row → Run
  | [], book, pos => some (book,pos)
  | u::us, book, pos =>
    match visit (s.step u) book pos with
    | none => none
    | some (next,i) => visitRows visit s us next i

def remember (flag : Bool) (s : State) (out : Result) : Result :=
  match out with
  | none => none
  | some (a,i) => if flag then some (a.push s,i) else some (a,i)

/-- Only previously completed subtrees enter the lookup table. A branch without
    children can succeed only when the interval cover has actually closed. -/
def visit (data : ByteArray) (p : Limits) : Nat → State → Run
  | 0, _, _, _ => none
  | depth+1, s, book, pos =>
    match readNum data pos with
    | none => none
    | some (op,j) =>
      if op = 18 then reuse data s book j else
      match readHint data (op/2) j with
      | none => none
      | some (hint,k) =>
        match children data p s hint k with
        | none => none
        | some (rows,i) =>
          remember (op%2 == 1) s (visitRows (visit data p depth) s rows book i)

def accept (p : Limits) (s : State) (str : String) : Bool :=
  let data := str.toUTF8
  match visit data p 24 s #[] 0 with
  | none => false
  | some (_,j) => j == data.size

def root (e k : Nat) : State :=
  ⟨3,e,1-(k:Int),2-(e:Int)+k,e,1+2*(k:Int),#[6,5,3],#[3,3,3],#[3,3,3]⟩

end BL.Mask
