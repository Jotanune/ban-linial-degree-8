import Root
open Finset BanLinial.Reflection.H97
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)
variable {g : Tables V} {L : Bool → Finset V} {m D e : ℕ}

def sizeShift (g : Tables V) (z : Bool) (S : Finset V) : ℤ := (S.card : ℤ) - g.a z
def pinned (g : Tables V) (z : Bool) (W : Finset V) : Prop :=
  ∀ x ∈ W, 4 ≤ g.contact z x + g.edges W - g.edges (W.erase x)

def forceTest (g : Tables V) (z : Bool) (S : Finset V) : Prop :=
  let t := sizeShift g z S
  let T := g.xs.toFinset \ S
  (t < g.ε ∧ -g.ε ≤ g.ex z S) ∨ (t ≤ g.ε ∧ -g.ε < g.ex (!z) T) ∨
    0 < g.ex (!z) T

theorem markedDeg (t : G.Encodes g L m D e)
    {W : Finset V} (i : W ⊆ g.xs.toFinset) {x : V} (hx : x ∈ W) :
    g.edges W - g.edges (W.erase x) = G.deg W x := by
  have a := t.edges W i
  have b := t.edges _ ((erase_subset x W).trans i)
  have := G.eraseTotal W x hx
  omega

theorem pinSound (t : G.Encodes g L m D e) (z : Bool)
    {W : Finset V} (i : W ⊆ g.xs.toFinset) (p : pinned g z W) :
    ∀ x ∈ W, 4 ≤ G.deg (L z ∪ W) x := by
  intro x hx
  rw [G.degUnion (Disjoint.mono_right i (t.sep z))]
  have a := p x hx
  rw [t.contact z x (i hx)] at a
  have := G.markedDeg t i hx
  omega

theorem sideCard (t : G.Encodes g L m D e) (z : Bool)
    {S : Finset V} (i : S ⊆ g.xs.toFinset) :
    sizeShift g z S = ((L z ∪ S).card : ℤ) - m := by
  rw [sizeShift,t.sizes,card_union_of_disjoint (Disjoint.mono_right i (t.sep z))]
  omega

theorem sideCompl (t : G.Encodes g L m D e) (z : Bool)
    {S : Finset V} (i : S ⊆ g.xs.toFinset) :
    (L z ∪ S)ᶜ = L (!z) ∪ (g.xs.toFinset \ S) := by
  rw [← t.parts]
  ext x
  have a : x ∈ L z → x ∉ g.xs.toFinset := fun k => disjoint_left.mp (t.sep z) k
  have b : x ∈ S → x ∈ g.xs.toFinset := fun k => i k
  simp only [mem_compl,mem_union,mem_sdiff]
  constructor
  · intro l
    by_cases c : x ∈ g.xs.toFinset
    · exact .inr ⟨c,fun s => l (.inr s)⟩
    exact .inl fun k => l (.inl (k.resolve_right c))
  rintro (l|⟨c,v⟩) (k|k)
  · exact l (.inl k)
  · exact l (.inr (b k))
  · exact a k c
  exact v k

theorem forceSound (r : G.RangeData m D e) (t : G.Encodes g L m D e)
    (large : ∀ z, 4 ≤ (L z).card)
    {M : Finset V} (mx : G.Maximal M) (mc : M.card = m)
    (deficit : G.total M + 12 + 2*D = 6*M.card)
    (z : Bool) {S : Finset V} (i : S ⊆ g.xs.toFinset)
    (test : forceTest g z S) : G.degenerate 3 (L z ∪ S) := by
  have a := G.sideCard t z i
  have b := t.ex z S i
  have c := t.ex (!z) (g.xs.toFinset \ S) sdiff_subset
  rw [← G.sideCompl t z i] at c
  have l := large (!z)
  have f := G.complementLarge t z (union_subset_union (Subset.refl _) i)
  have q := card_add_card_compl (L z ∪ S)
  have n := r.ord
  have p := r.parity
  unfold forceTest at test
  rw [t.eps] at test
  apply G.forced r.reg r.bad mx deficit r.de _ (by omega)
  omega

theorem singleDemand (t : G.Encodes g L m D e) (large : ∀ z, 4 ≤ (L z).card)
    (z : Bool) {S W : Finset V} (i : S ⊆ g.xs.toFinset)
    (j : W ⊆ S) (pin : pinned g z W)
    (d : G.degenerate 3 (L z ∪ S)) : ∃ x ∈ L z, G.deg (L z ∪ W) x ≤ 3 := by
  have l := large z
  exact G.blocked (card_pos.mp (by omega))
    (fun U k => d U (k.trans (union_subset_union (Subset.refl _) j)))
    (G.pinSound t z (j.trans i) pin)

theorem doubleDemand (r : G.RangeData m D e) (t : G.Encodes g L m D e)
    (large : ∀ z, 4 ≤ (L z).card) (z : Bool) {S : Finset V} (i : S ⊆ g.xs.toFinset)
    (pin : pinned g z S) (other : pinned g (!z) (g.xs.toFinset \ S)) :
    (∃ x ∈ L z, G.deg (L z ∪ S) x ≤ 3) ∨
    (∃ x ∈ L (!z), G.deg (L (!z) ∪ (g.xs.toFinset \ S)) x ≤ 3) := by
  have l := large z
  have k := large (!z)
  exact G.twoBlocked r.bad (card_pos.mp (by omega)) (card_pos.mp (by omega))
    (G.sideCompl t z i) (G.pinSound t z i pin) (G.pinSound t (!z) sdiff_subset other)

theorem rowsBound (r : G.RangeData m D e) (t : G.Encodes g L m D e)
    (large : ∀ z, 4 ≤ (L z).card)
    (z : Bool) {S : Finset V} (i : S ⊆ g.xs.toFinset) :
    g.ex z S ≤ surplus g.ε (sizeShift g z S) := by
  obtain ⟨J,mx,jc,flat⟩ := r.flat
  have l := large z
  have k := large (!z)
  have f := G.complementLarge t z (union_subset_union (Subset.refl _) i)
  have c := card_le_card (show L z ⊆ L z ∪ S from subset_union_left)
  have v := G.capBound r.reg r.bad r.ord r.parity r.de mx jc flat (L z ∪ S)
    (by omega) (by omega)
  rw [t.eps,G.sideCard t z i]
  have := t.ex z S i
  omega

theorem marksBound (r : G.RangeData m D e) (t : G.Encodes g L m D e)
    (large : ∀ z, 4 ≤ (L z).card) {S : Finset V} (i : S ⊆ g.xs.toFinset)
    (k : 3 ≤ S.card) :
    g.edges S ≤ 3*(S.card : ℤ)-6+small g.ε S.card := by
  have a := G.complementLarge t true (i.trans subset_union_right)
  have b := large (!true)
  have c := G.smallBound r.reg r.bad r.ord r.lb S k (by omega)
  rw [t.eps]
  have := t.edges S i
  omega

theorem markedCoreImpossible (r : G.RangeData m D e) (t : G.Encodes g L m D e)
    {S : Finset V} (i : S ⊆ g.xs.toFinset) (ne : S.Nonempty)
    (k : (S.card : ℤ) ≤ 11 - g.ε)
    (d : ∀ x ∈ S, 4 ≤ g.edges S - g.edges (S.erase x)) : False := by
  have a : G.core S := by
    refine ⟨ne,fun x hx => ?_⟩
    have := d x hx
    rw [G.markedDeg t i hx] at this
    omega
  have n := r.ord
  have b := r.lb
  have p := r.parity
  rw [t.eps] at k
  have := G.mass r.reg (by omega) r.bad a
  omega

theorem sizeGuard (r : G.RangeData m D e) (t : G.Encodes g L m D e)
    (guard : ∀ z, g.a z ≤ 10 - g.ε) (z : Bool) : 4 ≤ (L z).card := by
  have a := guard z
  rw [t.eps,t.sizes] at a
  have := r.lb
  omega
end BL.Graph
