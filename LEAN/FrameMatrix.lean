import OrderRows
import Mathlib.Order.Interval.Finset.Fin
open Finset BanLinial.Reflection
namespace BL.OrderRows
variable {n : ℕ}
abbrev Rows (n : ℕ) := Fin n → Finset (Fin n)

set_option synthInstance.maxSize 512 in
def testRow (typ : Fin n → ℕ) (r : Fin n) (B : Rows n) (Q : Finset (Fin n)) : Bool :=
  decide (r ∉ Q ∧ Q.card = (if typ r < 2 then 5 else typ r - 2) ∧
    (∀ a ∈ (univ : Finset (Fin n)), a < r → (a ∈ Q ↔ r ∈ B a)) ∧
    (∀ i ∈ (univ : Finset (Fin n)), ∀ j ∈ (univ : Finset (Fin n)), r < i → i < j → typ i = typ j →
      (∀ a ∈ (univ : Finset (Fin n)), a < r → (i ∈ B a ↔ j ∈ B a)) → j ∈ Q → i ∈ Q) ∧
    (typ r < 2 → ∀ i ∈ Q, typ i ≠ 7))

def generate (typ : Fin n → ℕ) : ℕ → List (Rows n)
  | 0 => [fun _ => ∅]
  | k+1 => if h : k < n then
      let r : Fin n := ⟨k,h⟩
      (generate typ k).flatMap (fun B =>
        ((H97.masks (List.finRange n)).filter (testRow typ r B)).map
          (fun Q => Function.update B r Q))
    else []

variable {V : Type} [DecidableEq V] (G : BL.Graph V)
variable {H L : Finset V} {y : V} (p : Fin H.card ≃ H)
def bits (i : Fin H.card) : Finset (Fin H.card) :=
  univ.filter fun j => G.adj (p i) (p j) = 1

omit [DecidableEq V] in
@[simp] theorem bitMem (i j : Fin H.card) :
    j ∈ bits G p i ↔ G.adj (p i) (p j) = 1 := by simp [bits]

theorem bitCount (i : Fin H.card) :
    (bits G p i).card = G.deg H (p i) := by
  rw [← G.maskCard]
  refine card_bij (fun j _ => (p j : V)) ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨(p j).property,(bitMem G p i j).mp hj⟩
  · intro j _ k _ e
    exact p.injective (Subtype.ext e)
  intro x hx
  obtain ⟨u,v⟩ := mem_filter.mp hx
  refine ⟨p.symm ⟨x,u⟩,?_,?_⟩
  · simpa only [bitMem,Equiv.apply_symm_apply] using v
  simp

def types (L : Finset V) (y : V) := fun i => kindOf G H L y (p i)

set_option synthInstance.maxSize 512 in
theorem rowOK [Fintype V] (t : G.Component H y L)
    (o : InOrder G H L y p) (r : Fin H.card) (B : Rows H.card)
    (prior : ∀ a < r, B a = bits G p a) :
    testRow (types G p L y) r B (bits G p r) = true := by
  unfold testRow
  apply decide_eq_true
  have inside : types G p L y r < 2 → (p r : V) ∈ L := by
    unfold types kindOf
    split
    next e => intro;rw [e];exact t.start
    split
    · exact fun _ => ‹_›
    omega
  refine ⟨by simp [G.loop],?_,?_,?_,?_⟩
  · rw [bitCount]
    split
    next h => exact (t.active _ (inside h)).2.1
    next h =>
      unfold types kindOf at h ⊢
      split_ifs at h ⊢ <;> omega
  · intro a _ ha
    rw [prior a ha,bitMem,bitMem,G.sym]
  · intro i _ j _ u v e prefixEq jbit
    have d := block G H L y o u v e (by
      intro a ha
      have z := prefixEq a (mem_univ _) ha
      rw [prior a ha,bitMem,bitMem] at z
      have := G.simple (p a) (p i)
      have := G.simple (p a) (p j)
      omega)
    rw [bitMem] at jbit ⊢
    have := G.simple (p r) (p i)
    omega
  intro small i hi e
  have ne : (p i : V) ∉ L := by
    intro inL
    simp [types,kindOf,inL] at e
    split at e <;> omega
  have deg : G.deg H (p i) = 5 := by
    unfold types kindOf at e
    split_ifs at e; omega
  rw [bitMem,G.sym] at hi
  exact ne (t.closed _ (inside small) _ (p i).property deg hi)

theorem generatePrefix [Fintype V] (t : G.Component H y L) (o : InOrder G H L y p)
    (k : ℕ) (size : k ≤ H.card) :
    ∃ B ∈ generate (types G p L y) k, ∀ a : Fin H.card, a.val < k → B a = bits G p a := by
  induction k with
  | zero => exact ⟨_,List.mem_singleton_self _,fun _ h => by omega⟩
  | succ k ih =>
    obtain ⟨B,hB,e⟩ := ih (by omega)
    let r : Fin H.card := ⟨k,size⟩
    have mem : bits G p r ∈ H97.masks (List.finRange H.card) := by
      apply (H97.masks_spec _ _).mpr
      intro i _
      simp
    rw [generate,dif_pos (show k < H.card from size)]
    refine ⟨Function.update B r (bits G p r),List.mem_flatMap.mpr ⟨B,hB,?_⟩,?_⟩
    · exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem,rowOK G p t o r B e⟩,rfl⟩
    intro a ha
    by_cases ar : a = r
    · subst a; rw [Function.update_self]
    rw [Function.update_of_ne ar,e]
    have : r.val = k := rfl
    omega

theorem frameGenerated [Fintype V] (t : G.Component H y L) :
    ∃ p : Fin H.card ≃ H, InOrder G H L y p ∧
      bits G p ∈ generate (types G p L y) H.card := by
  obtain ⟨p,o⟩ := frameOrder G H L y
  obtain ⟨B,b,e⟩ := generatePrefix G p t o H.card le_rfl
  have eq : B = bits G p := funext (fun a => e a a.isLt)
  exact ⟨p,o,eq ▸ b⟩

theorem threshold (o : InOrder G H L y p) (i : Fin H.card) (k : ℕ) :
    types G p L y i < k ↔ i.val < (H.filter (fun v => kindOf G H L y v < k)).card := by
  let T := univ.filter (fun a => types G p L y a < k)
  have size : T.card = (H.filter (fun v => kindOf G H L y v < k)).card := by
    refine card_bij (fun j _ => (p j : V)) ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨(p j).property,(mem_filter.mp hj).2⟩
    · intro j _ b _ e
      exact p.injective (Subtype.ext e)
    intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    exact ⟨p.symm ⟨x,u⟩,mem_filter.mpr ⟨mem_univ _,by simp [types,v]⟩,by simp⟩
  rw [← size]
  constructor
  · intro l
    have d : Iic i ⊆ T := fun a ha =>
      mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (o.1 (mem_Iic.mp ha)) l⟩
    have := card_le_card d
    rwa [Fin.card_Iic] at this
  intro u
  by_contra e
  have d : T ⊆ Iio i := by
    intro a ha
    apply mem_Iio.mpr
    by_contra! h
    exact e (lt_of_le_of_lt (o.1 h) (mem_filter.mp ha).2)
  have := card_le_card d
  rw [Fin.card_Iio] at this
  omega

def byKey (key : Graph.RowKey) (i : Fin n) : ℕ :=
  let (m,a,b,_,l,_) := key
  if i.val < 1 then 0 else if i.val < l then 1 else if i.val < m then 7
  else if i.val < m+a then 8 else if i.val < m+a+b then 9 else 10

def frameKey (H L : Finset V) (y : V) : Graph.RowKey :=
  ((G.level H 5).card,(G.level H 6).card,(G.level H 7).card,
    (G.level H 8).card,L.card,G.deg L y)

theorem typeVector [Fintype V] (reg : G.regular8) (t : G.Component H y L)
    (lo : ∀ v ∈ H, 5 ≤ G.deg H v) (o : InOrder G H L y p) :
    types G p L y = byKey (frameKey G H L y) := by
  have root := (t.active _ t.start).1
  have sub : L ⊆ H := fun _ h => (t.active _ h).1
  have a : H.filter (fun v => kindOf G H L y v < 1) = {y} := by
    ext x
    by_cases h : x = y
    · simp [kindOf,h,root]
    simp [kindOf,h]
    split <;> omega
  have b : H.filter (fun v => kindOf G H L y v < 2) = L := by
    ext x
    by_cases h : x ∈ L
    · simp [kindOf,h,sub h];split <;> decide
    have ne : x ≠ y := by rintro rfl;exact h t.start
    simp [kindOf,h,ne]
  have count (k : ℕ) (u : 8 ≤ k) :
      (H.filter (fun v => kindOf G H L y v < k)).card =
        ∑ v ∈ H, if G.deg H v + 2 < k then 1 else 0 := by
    rw [card_filter]
    refine sum_congr rfl ?_
    intro x hx
    by_cases e : x ∈ L
    · have d := (t.active x e).2.1
      simp only [kindOf,if_pos e,d]
      split_ifs <;> omega
    have ne : x ≠ y := by rintro rfl;exact e t.start
    simp [kindOf,e,ne]
  have c : (H.filter (fun v => kindOf G H L y v < 8)).card = (G.level H 5).card := by
    rw [count 8 (by decide),← G.levelSum]
    refine sum_congr rfl ?_
    intro x hx
    have := lo x hx
    split_ifs <;> omega
  have d : (H.filter (fun v => kindOf G H L y v < 9)).card =
      (G.level H 5).card + (G.level H 6).card := by
    rw [count 9 (by decide),← G.levelSum,← G.levelSum,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro x hx
    have := lo x hx
    split_ifs <;> omega
  have e : (H.filter (fun v => kindOf G H L y v < 10)).card =
      (G.level H 5).card + (G.level H 6).card + (G.level H 7).card := by
    rw [count 10 (by decide),← G.levelSum,← G.levelSum,← G.levelSum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro x hx
    have := lo x hx
    split_ifs <;> omega
  funext i
  have h1 := threshold G p o i 1
  have h2 := threshold G p o i 2
  have h8 := threshold G p o i 8
  have h9 := threshold G p o i 9
  have h10 := threshold G p o i 10
  rw [a,card_singleton] at h1
  rw [b] at h2
  rw [c] at h8
  rw [d] at h9
  rw [e] at h10
  have range : types G p L y i < 2 ∨ (7 ≤ types G p L y i ∧ types G p L y i ≤ 10) := by
    have := lo _ (p i).property
    have := (G.monoDeg (subset_univ H) (p i)).trans_eq (reg (p i))
    unfold types kindOf
    split_ifs <;> omega
  simp only [byKey, frameKey]
  split_ifs <;> omega

def matrices (n s : ℕ) :=
  (Graph.profiles n s).flatMap (fun key =>
    (generate (byKey (n := n) key) n).map (fun B => (key,B)))

theorem reachesMatrix [Fintype V] (reg : G.regular8)
    (n : 16 ≤ Fintype.card V) (u : Fintype.card V ≤ 26) (hn : ¬G.packing) :
    ∃ (H L : Finset V) (y : V) (s : ℕ) (p : Fin H.card ≃ H),
      G.Fewest (H.erase y) ∧ G.Component H y L ∧
      G.cut (H.erase y) = 2*(H.card+4+s) ∧
      ((Fintype.card V,H.card,s) ∈ Graph.classes 16 24 ∨
       (Fintype.card V,H.card,s) ∈ Graph.classes 25 26) ∧
      InOrder G H L y p ∧ (frameKey G H L y,bits G p) ∈ matrices H.card s := by
  obtain ⟨H,L,y,s,f,t,lo,c,v,k⟩ := G.reachesP10 reg n u hn
  obtain ⟨p,o,b⟩ := frameGenerated G t
  rw [typeVector G p reg t lo o] at b
  exact ⟨H,L,y,s,p,f,t,c,v,o,List.mem_flatMap.mpr
    ⟨frameKey G H L y,k,List.mem_map.mpr ⟨bits G p,b,rfl⟩⟩⟩

end BL.OrderRows
