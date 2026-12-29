import Demands
open Finset BanLinial.Reflection.H97
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)

structure RangeData (m D e : ℕ) : Prop where
  reg : G.regular8
  bad : ¬G.packing
  ord : Fintype.card V = 2*m+e
  parity : e ≤ 1
  lb : 14 ≤ m+e
  de : D ≤ e
  flat : ∃ J, G.Maximal J ∧ J.card + 2 = m ∧ G.total J + 12 + 2*D = 6*J.card

structure Encodes (g : Tables V) (L : Bool → Finset V) (m D e : ℕ) : Prop where
  parts : ∀ z, (L z ∪ g.xs.toFinset)ᶜ = L (!z)
  sep : ∀ z, Disjoint (L z) g.xs.toFinset
  eps : g.ε = e
  sizes : ∀ z, g.a z = (m : ℤ) - (L z).card
  contact : ∀ z i, i ∈ g.xs.toFinset → g.contact z i = G.deg (L z) i
  edges : ∀ S ⊆ g.xs.toFinset, 2*g.edges S = G.total S
  ex : ∀ z S, S ⊆ g.xs.toFinset → 2*g.ex z S = G.excess D e (L z ∪ S)

omit [Fintype V] in
theorem degUnion {A B : Finset V} (d : Disjoint A B) (x : V) :
    G.deg (A ∪ B) x = G.deg A x + G.deg B x := sum_union d

def mask (x : V) (C : Finset V) := C.filter fun y => G.adj x y = 1

omit [Fintype V] in
theorem countMask (x : V) {S C : Finset V} (i : S ⊆ C) :
    G.deg S x = (S ∩ G.mask x C).card := by
  have eq : S ∩ G.mask x C = G.mask x S := by
    ext y
    simp only [mask,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,i h.1,h.2⟩⟩
  rw [eq, mask, show ∀ T : Finset V, T.card = ∑ _x ∈ T, (1 : ℕ) from fun T => by simp, sum_filter]
  unfold deg
  apply sum_congr rfl
  intro y _
  have := G.simple x y
  split <;> omega

variable {g : Tables V} {L : Bool → Finset V} {m D e : ℕ}
theorem complementLarge (t : G.Encodes g L m D e) (z : Bool)
    {A : Finset V} (i : A ⊆ L z ∪ g.xs.toFinset) :
    (L (!z)).card ≤ Aᶜ.card := by
  rw [← t.parts]
  exact card_le_card (fun y hy => mem_compl.mpr (fun k => mem_compl.mp hy (i k)))

theorem splitRow (r : G.RangeData m D e) (t : G.Encodes g L m D e) (z : Bool) (x : V) :
    G.deg (L z) x + (G.mask x g.xs.toFinset).card + G.deg (L (!z)) x = 8 := by
  have a := G.splitDeg r.reg (L z ∪ g.xs.toFinset) x
  rw [t.parts z,G.degUnion (t.sep z),G.countMask x (Subset.refl g.xs.toFinset),
    inter_eq_right.mpr (show G.mask x g.xs.toFinset ⊆ g.xs.toFinset from filter_subset _ _)] at a
  exact a

theorem rowSmall (r : G.RangeData m D e) (t : G.Encodes g L m D e)
    (large : ∀ z, 4 ≤ (L z).card) {z : Bool} {x : V} (hx : x ∈ L z)
    {S : Finset V} (i : S ⊆ g.xs.toFinset) (k : 2 ≤ S.card) :
    g.edges S + (S ∩ G.mask x g.xs.toFinset).card ≤
      3*(S.card : ℤ)-3+small g.ε (S.card+1) := by
  have n : x ∉ S := fun u => disjoint_left.mp (t.sep z) hx (i u)
  have a := G.complementLarge t z (A := insert x S)
    (insert_subset (mem_union_left _ hx) (i.trans subset_union_right))
  have b := large (!z)
  have j := card_insert_of_not_mem n
  have c := G.smallBound r.reg r.bad r.ord r.lb (insert x S) (by omega) (by omega)
  rw [G.insertTotal S x n,G.countMask x i,j] at c
  rw [show ((S.card + 1 : ℕ) : ℤ) = S.card + 1 by omega] at c
  rw [t.eps]
  have := t.edges S i
  omega

theorem rowDelete (r : G.RangeData m D e) (t : G.Encodes g L m D e)
    (large : ∀ z, 4 ≤ (L z).card) {z : Bool} {x : V} (hx : x ∈ L z)
    {S : Finset V} (i : S ⊆ g.xs.toFinset) :
    g.ex z S + 3 - G.deg (L z) x - (S ∩ G.mask x g.xs.toFinset).card ≤
      surplus g.ε ((S.card : ℤ)-1-g.a z) := by
  have u := mem_union_left S hx
  have a := G.complementLarge t z (A := (L z ∪ S).erase x)
    ((erase_subset _ _).trans (union_subset_union (Subset.refl _) i))
  have b := large (!z)
  have f := large z
  have d := Disjoint.mono_right i (t.sep z)
  have j := card_erase_of_mem u
  have l := card_union_of_disjoint d
  obtain ⟨J,mx,jc,flat⟩ := r.flat
  have v := G.capBound r.reg r.bad r.ord r.parity r.de mx jc flat ((L z ∪ S).erase x)
    (by omega) (by omega)
  have eq : (((L z ∪ S).erase x).card : ℤ)-m = (S.card : ℤ)-1-g.a z := by
    rw [t.sizes]; omega
  rw [eq] at v
  have y := G.eraseTotal _ x u
  rw [G.degUnion d, G.countMask x i] at y
  have q := t.ex z S i
  rw [t.eps]
  unfold excess at q v
  omega

theorem rowAdd (r : G.RangeData m D e) (t : G.Encodes g L m D e)
    (large : ∀ z, 4 ≤ (L z).card) {z : Bool} {x : V} (hx : x ∈ L z)
    {S : Finset V} (i : S ⊆ g.xs.toFinset) :
    g.ex (!z) S + (8-(G.deg (L z) x : ℤ)-(G.mask x g.xs.toFinset).card) +
      (S ∩ G.mask x g.xs.toFinset).card - 3 ≤
      surplus g.ε ((S.card : ℤ)+1-g.a (!z)) := by
  have a := G.complementLarge t (!z) (A := L (!z) ∪ S) (union_subset_union (Subset.refl _) i)
  rw [Bool.not_not] at a
  have b := large z
  have f := large (!z)
  have d := Disjoint.mono_right i (t.sep (!z))
  have nx : x ∉ L (!z) ∪ S := by
    have hc := t.parts (!z)
    rw [Bool.not_not] at hc
    exact fun hx' => mem_compl.mp (hc.symm ▸ hx : x ∈ (L (!z) ∪ g.xs.toFinset)ᶜ)
      (union_subset_union (Subset.refl _) i hx')
  have j := card_insert_of_not_mem nx
  have l := card_union_of_disjoint d
  have v₁ := card_add_card_compl (L (!z) ∪ S)
  have v₂ := card_add_card_compl (insert x (L (!z) ∪ S))
  obtain ⟨J,mx,jc,flat⟩ := r.flat
  have v := G.capBound r.reg r.bad r.ord r.parity r.de mx jc flat (insert x (L (!z) ∪ S))
    (by omega) (by omega)
  have eq : ((insert x (L (!z) ∪ S)).card : ℤ)-m = (S.card : ℤ)+1-g.a (!z) := by
    rw [t.sizes]; omega
  rw [eq] at v
  have y := G.insertTotal _ x nx
  rw [G.degUnion d, G.countMask x i] at y
  have q := t.ex (!z) S i
  have p := G.splitRow r t z x
  rw [t.eps]
  unfold excess at q v
  omega

theorem realWitness (r : G.RangeData m D e) (t : G.Encodes g L m D e)
    (large : ∀ z, 4 ≤ (L z).card) {z : Bool} {x : V} (hx : x ∈ L z)
    (req : Demand V) (onSide : req.enabled z = true)
    (inside : req.blocked z ⊆ g.xs.toFinset)
    (low : G.deg (L z ∪ req.blocked z) x ≤ 3) :
    Witness g req z (G.deg (L z) x) (G.mask x g.xs.toFinset) := by
  refine ⟨onSide,filter_subset _ _,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,a⟩ := mem_filter.mp hy
    rw [t.contact z y i]
    have v := sum_erase_add (L z) (G.adj y) hx
    rw [G.sym y x,a] at v
    unfold deg
    omega
  · rw [G.degUnion (Disjoint.mono_right inside (t.sep z)),G.countMask x inside] at low
    rw [inter_comm]
    omega
  · have := G.splitRow r t z x
    omega
  intro S i
  exact ⟨G.rowSmall r t large hx i,G.rowAdd r t large hx i,G.rowDelete r t large hx i⟩
end BL.Graph
