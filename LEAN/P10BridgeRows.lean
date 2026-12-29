import P10Bridge
open Finset BanLinial.Reflection.H97
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)
variable {g : Tables V} {L : Bool → Finset V} {m D e : ℕ}

theorem p10SplitRow (r : G.P10RangeData m D e) (t : G.Encodes g L m D e) (z : Bool) (x : V) :
    G.deg (L z) x + (G.mask x g.xs.toFinset).card + G.deg (L (!z)) x = 8 := by
  have a := G.splitDeg r.reg (L z ∪ g.xs.toFinset) x
  rw [t.parts z,G.degUnion (t.sep z),G.countMask x (Subset.refl g.xs.toFinset),
    inter_eq_right.mpr (show G.mask x g.xs.toFinset ⊆ g.xs.toFinset from filter_subset _ _)] at a
  exact a

theorem p10RowSmall (r : G.P10RangeData m D e) (t : G.Encodes g L m D e)
    {k : ℤ} (bound : k ≤ m) {z : Bool} {x : V} (hx : x ∈ L z)
    {S : Finset V} (i : S ⊆ g.xs.toFinset) (h : 2 ≤ S.card) :
    g.edges S + (S ∩ G.mask x g.xs.toFinset).card ≤
      3*(S.card : ℤ)-3+p10Small k g.ε (S.card+1) := by
  have n : x ∉ S := fun u => disjoint_left.mp (t.sep z) hx (i u)
  have j := card_insert_of_not_mem n
  have c := G.p10SmallBound r bound (S:=insert x S) (by omega)
  rw [G.insertTotal S x n,G.countMask x i,j] at c
  rw [show ((S.card + 1 : ℕ) : ℤ) = S.card + 1 by omega] at c
  rw [t.eps]
  have := t.edges S i
  omega

theorem p10RowDelete (r : G.P10RangeData m D e) (t : G.Encodes g L m D e)
    {k : ℤ} (bound : k ≤ m) {z : Bool} {x : V} (hx : x ∈ L z)
    {S : Finset V} (i : S ⊆ g.xs.toFinset) :
    g.ex z S + 3 - G.deg (L z) x - (S ∩ G.mask x g.xs.toFinset).card ≤
      p10Surplus k g.ε ((S.card : ℤ)-1-g.a z) := by
  have u := mem_union_left S hx
  have d := Disjoint.mono_right i (t.sep z)
  have j := card_erase_add_one u
  have l := card_union_of_disjoint d
  have v := G.p10CapBound r bound ((L z ∪ S).erase x)
  have eq : (((L z ∪ S).erase x).card : ℤ)-m = (S.card : ℤ)-1-g.a z := by
    rw [t.sizes]; omega
  rw [eq] at v
  have y := G.eraseTotal _ x u
  rw [G.degUnion d, G.countMask x i] at y
  have q := t.ex z S i
  rw [t.eps]
  unfold excess at q v
  omega

theorem p10RowAdd (r : G.P10RangeData m D e) (t : G.Encodes g L m D e)
    {k : ℤ} (bound : k ≤ m) {z : Bool} {x : V} (hx : x ∈ L z)
    {S : Finset V} (i : S ⊆ g.xs.toFinset) :
    g.ex (!z) S + (8-(G.deg (L z) x : ℤ)-(G.mask x g.xs.toFinset).card) +
      (S ∩ G.mask x g.xs.toFinset).card - 3 ≤
      p10Surplus k g.ε ((S.card : ℤ)+1-g.a (!z)) := by
  have d := Disjoint.mono_right i (t.sep (!z))
  have nx : x ∉ L (!z) ∪ S := by
    have hc := t.parts (!z)
    rw [Bool.not_not] at hc
    exact fun hx' => mem_compl.mp (hc.symm ▸ hx : x ∈ (L (!z) ∪ g.xs.toFinset)ᶜ)
      (union_subset_union (Subset.refl _) i hx')
  have j := card_insert_of_not_mem nx
  have l := card_union_of_disjoint d
  have v := G.p10CapBound r bound (insert x (L (!z) ∪ S))
  have eq : ((insert x (L (!z) ∪ S)).card : ℤ)-m = (S.card : ℤ)+1-g.a (!z) := by
    rw [t.sizes]; omega
  rw [eq] at v
  have y := G.insertTotal _ x nx
  rw [G.degUnion d, G.countMask x i] at y
  have q := t.ex (!z) S i
  have p := G.p10SplitRow r t z x
  rw [t.eps]
  unfold excess at q v
  omega

theorem p10ContactBound (t : G.Encodes g L m D e) (z : Bool)
    {i : V} (hi : i ∈ g.xs.toFinset) :
    g.contact z i + g.a z ≤ m := by
  rw [t.contact z i hi,t.sizes]
  have a := G.maskCard (L z) i
  have b := card_le_card (show G.mask i (L z) ⊆ L z from filter_subset _ _)
  omega

theorem p10ContactFull (t : G.Encodes g L m D e)
    {z : Bool} {x i : V} (hx : x ∈ L z) (hi : i ∈ g.xs.toFinset)
    (full : (m : ℤ) ≤ g.contact z i + g.a z) :
    i ∈ G.mask x g.xs.toFinset := by
  rw [t.contact z i hi,t.sizes] at full
  have a := G.maskCard (L z) i
  have b : G.mask i (L z) ⊆ L z := filter_subset _ _
  have c := eq_of_subset_of_card_le b (by omega)
  have f : x ∈ G.mask i (L z) := by rwa [c]
  exact mem_filter.mpr ⟨hi,(G.sym x i).trans (mem_filter.mp f).2⟩

theorem p10OutsideDegree (r : G.P10RangeData m D e) (t : G.Encodes g L m D e)
    (hg : Normalized g) {x : V} {z : Bool} (hx : x ∉ L z) :
    (G.deg (L z) x : ℤ) ≤ max 1 (3+g.f z) := by
  have a := G.maskCard (L z) x
  have b := card_le_card (show G.mask x (L z) ⊆ L z from filter_subset _ _)
  by_cases small : (L z).card ≤ 1
  · omega
  have j := card_insert_of_not_mem hx
  have c := card_add_card_compl (insert x (L z))
  have s := hg.side z
  rw [t.sizes] at s
  have o := r.ord
  have h := G.basicSmall r.reg r.bad (insert x (L z)) (by omega) (by omega)
  rw [G.insertTotal _ _ hx] at h
  have l := t.ex z ∅ (empty_subset _)
  rw [union_empty,hg.empty] at l
  have := r.de
  unfold excess at l
  omega

structure P10Witness (k : ℤ) (g : Tables V) (req : Demand V) (z : Bool) (d : ℤ) (Q : Finset V) : Prop where
  enabled : req.enabled z = true
  marked : Q ⊆ g.xs.toFinset
  degree : 0 ≤ d
  upper : 8-d-Q.card ≤ max 1 (3+g.f (!z))
  capacity : ∀ i ∈ Q, 0 < g.contact z i
  low : d + (Q ∩ req.blocked z).card ≤ 3
  other : 0 ≤ 8-d-Q.card
  raw : ∀ S ⊆ g.xs.toFinset,
    (2 ≤ S.card → g.edges S + (S ∩ Q).card ≤ 3*(S.card : ℤ)-3+p10Small k g.ε (S.card+1)) ∧
    g.ex (!z) S + (8-d-Q.card) + (S ∩ Q).card - 3 ≤
      p10Surplus k g.ε ((S.card : ℤ)+1-g.a (!z)) ∧
    g.ex z S + 3 - d - (S ∩ Q).card ≤ p10Surplus k g.ε ((S.card : ℤ)-1-g.a z)

theorem p10RealWitness (r : G.P10RangeData m D e) (t : G.Encodes g L m D e)
    (hg : Normalized g) {k : ℤ} (bound : k ≤ m) {z : Bool} {x : V} (hx : x ∈ L z)
    (req : Demand V) (onSide : req.enabled z = true)
    (inside : req.blocked z ⊆ g.xs.toFinset)
    (low : G.deg (L z ∪ req.blocked z) x ≤ 3) :
    P10Witness k g req z (G.deg (L z) x) (G.mask x g.xs.toFinset) := by
  refine ⟨onSide,filter_subset _ _,by omega,?_,?_,?_,?_,?_⟩
  · have a := G.p10SplitRow r t z x
    have nx : x ∉ L (!z) := by rw [← t.parts];simp [hx]
    have := G.p10OutsideDegree r t hg nx
    omega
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
  · have := G.p10SplitRow r t z x
    omega
  intro S i
  exact ⟨G.p10RowSmall r t bound hx i,G.p10RowAdd r t bound hx i,G.p10RowDelete r t bound hx i⟩
end BL.Graph


