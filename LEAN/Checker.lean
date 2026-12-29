import Screen
open Finset BanLinial.Reflection BanLinial.Reflection.H97
namespace BL.Graph
variable {V : Type} [DecidableEq V]

/-- Instructions are untrusted hints. No instruction asserts exhaustion. -/
inductive Hint (V : Type) where
  | stop
  | cap (z : Bool) (S : Finset V)
  | smallSet (S : Finset V)
  | dense (S : Finset V)
  | rest (z : Bool)
  | one (z : Bool) (S W : Finset V)
  | both (S : Finset V)

inductive Verdict (V : Type) where
  | unknown
  | reject
  | branch (req : Demand V)

def single (z : Bool) (W : Finset V) : Demand V :=
  ⟨fun b => decide (b = z), fun _ => W⟩

def double (S T : Finset V) : Demand V :=
  ⟨fun _ => true, fun b => if b then T else S⟩

instance (g : Tables V) (z : Bool) (S : Finset V) : Decidable (pinned g z S) := by
  unfold pinned
  infer_instance

instance (g : Tables V) (z : Bool) (S : Finset V) : Decidable (forceTest g z S) := by
  unfold forceTest
  dsimp only
  infer_instance

def inspectHint (g : Tables V) : Hint V → Verdict V
  | .stop => .unknown
  | .cap z S =>
      if S ⊆ g.xs.toFinset ∧ surplus g.ε (sizeShift g z S) < g.ex z S
      then .reject else .unknown
  | .smallSet S =>
      if S ⊆ g.xs.toFinset ∧ 3 ≤ S.card ∧
        3*(S.card : ℤ)-6+small g.ε S.card < g.edges S then .reject else .unknown
  | .dense S =>
      if S ⊆ g.xs.toFinset ∧ S.Nonempty ∧ (S.card : ℤ) ≤ 11-g.ε ∧
        ∀ x ∈ S, 4 ≤ g.edges S - g.edges (S.erase x)
      then .reject else .unknown
  | .rest z => .branch (single z ∅)
  | .one z S W =>
      if S ⊆ g.xs.toFinset ∧ W ⊆ S ∧ pinned g z W ∧ forceTest g z S
      then .branch (single z W) else .unknown
  | .both S =>
      if S ⊆ g.xs.toFinset ∧ pinned g false S ∧ pinned g true (g.xs.toFinset \ S)
      then .branch (double S (g.xs.toFinset \ S)) else .unknown

def safeSize (g : Tables V) : Bool :=
  decide (g.a false ≤ 10 - g.ε ∧ g.a true ≤ 10 - g.ε)

def successors (vertices : List V) (supply : Tables V → Hint V) (g : Tables V) :
    Option (List (Tables V)) :=
  if safeSize g then
    match inspectHint g (supply g) with
    | .unknown => none
    | .reject => some []
    | .branch req => some (vertices.flatMap fun x => (options g req).map (takeAt x g))
  else none

variable [Fintype V] (G : BL.Graph V)
variable {g : Tables V} {L : Bool → Finset V} {m D e : ℕ}

def Answer (g : Tables V) (L : Bool → Finset V) (req : Demand V) :=
  ∃ z, req.enabled z = true ∧ req.blocked z ⊆ g.xs.toFinset ∧
    ∃ x ∈ L z, G.deg (L z ∪ req.blocked z) x ≤ 3

def justified (g : Tables V) (L : Bool → Finset V) : Verdict V → Prop
  | .unknown => True
  | .reject => False
  | .branch req => G.Answer g L req

theorem inspectSound (r : G.RangeData m D e) (t : G.Encodes g L m D e)
    (large : ∀ z, 4 ≤ (L z).card)
    {M : Finset V} (mx : G.Maximal M) (mc : M.card = m)
    (deficit : G.total M + 12 + 2*D = 6*M.card)
    (d : ∀ z, G.degenerate 3 (L z)) (hint : Hint V) :
    G.justified g L (inspectHint g hint) := by
  cases hint with
  | stop => trivial
  | cap z S =>
    simp only [inspectHint]
    split
    next h => exact (not_le_of_gt h.2 (G.rowsBound r t large z h.1)).elim
    trivial
  | smallSet S =>
    simp only [inspectHint]
    split
    next h => exact (not_le_of_gt h.2.2 (G.marksBound r t large h.1 h.2.1)).elim
    trivial
  | dense S =>
    simp only [inspectHint]
    split
    next h => exact (G.markedCoreImpossible r t h.1 h.2.1 h.2.2.1 h.2.2.2).elim
    trivial
  | rest z =>
    have l := large z
    refine ⟨z,by simp [single],empty_subset _,?_⟩
    simpa [single] using d z _ Subset.rfl (card_pos.mp (by omega))
  | one z S W =>
    simp only [inspectHint]
    split
    next h =>
      have a := G.forceSound r t large mx mc deficit z h.1 h.2.2.2
      exact ⟨z,by simp [single],h.2.1.trans h.1,
        G.singleDemand t large z h.1 h.2.1 h.2.2.1 a⟩
    trivial
  | both S =>
    simp only [inspectHint]
    split
    next h =>
      rcases G.doubleDemand r t large false h.1 h.2.1 h.2.2 with a | b
      · exact ⟨false,rfl,h.1,a⟩
      exact ⟨true,rfl,sdiff_subset,b⟩
    trivial

def Live (m D e : ℕ) (g : Tables V) :=
  Normalized g ∧ ∃ L, G.Encodes g L m D e ∧ ∀ z, G.degenerate 3 (L z)

theorem checkerSound (r : G.RangeData m D e)
    {M : Finset V} (mx : G.Maximal M) (mc : M.card = m)
    (deficit : G.total M + 12 + 2*D = 6*M.card)
    (vs : List V) (allV : ∀ x, x ∈ vs)
    (supply : Tables V → Hint V) (fuel : ℕ)
    (pass : closed (successors vs supply) fuel g = true) :
    ¬ G.Live m D e g := by
  refine closed_sound (successors vs supply) (G.Live m D e) ?_ fuel g pass
  rintro s cs hs ⟨hg,L,t,d⟩
  have large : ∀ z, 4 ≤ (L z).card := by
    apply G.sizeGuard r t
    have ok : safeSize s = true := by
      by_contra v
      simp [successors,v] at hs
    simp only [safeSize,decide_eq_true_eq] at ok
    intro z
    cases z
    · exact ok.1
    exact ok.2
  have h := G.inspectSound r t large mx mc deficit d (supply s)
  unfold successors at hs
  split at hs
  next =>
    cases a : inspectHint s (supply s) with
    | unknown => simp [a] at hs
    | reject =>
      rw [a] at h
      exact False.elim h
    | branch req =>
      rw [a] at h
      obtain ⟨z,hz,i,l⟩ := h
      obtain ⟨x,hx,row,b,u,v⟩ := G.covered r t large hg req z hz i l
      simp only [a,Option.some.injEq] at hs
      rw [← hs]
      refine ⟨_,List.mem_flatMap.mpr ⟨x,allV x,List.mem_map.mpr ⟨row,b,rfl⟩⟩,
        u, moved L z x, v, ?_⟩
      intro w T j
      apply d w T
      apply j.trans
      unfold moved
      split
      next eq => subst w; exact erase_subset _ _
      exact Subset.rfl
  simp at hs

theorem rootExcluded (r : G.RangeData m D e)
    {M : Finset V} (mx : G.Maximal M) (mc : M.card = m)
    (deficit : G.total M + 12 + 2*D = 6*M.card)
    {S : Finset V} (o : G.LeastCore S) (k : S.card = m+e) (q : G.cut S = 2*(m+6+D))
    (vs : List V) (allV : ∀ x, x ∈ vs)
    (supply : Tables V → Hint V) (fuel : ℕ)
    (pass : ∀ x u y : V, x ≠ u → x ≠ y → u ≠ y →
      closed (successors vs supply) fuel (rootTable x u y e) = true) : False := by
  obtain ⟨x,u,y,A,B,t,b,c⟩ := G.rootFromCut r o k q
  apply G.checkerSound r mx mc deficit vs allV supply fuel (pass x u y t.xu t.xy t.uy)
  refine ⟨b,wings A B,c,?_⟩
  intro z
  cases z
  · exact t.da
  exact t.db
end BL.Graph
