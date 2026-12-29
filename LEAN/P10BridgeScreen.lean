import P10BridgeStep
open Finset BanLinial.Reflection.H97
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)
variable {g : Tables V} {L : Bool → Finset V} {m D e : ℕ} {k : ℤ}

def p10Present (k : ℤ) (g : Tables V) (z : Bool) (W : Finset V) : Prop :=
  W.Nonempty ∨ g.a z < k ∨ -4 ≤ g.f z

instance (k : ℤ) (g : Tables V) (z : Bool) (W : Finset V) :
    Decidable (p10Present k g z W) := by
  unfold p10Present
  infer_instance

def p10ForceTest (k : ℤ) (g : Tables V) (z : Bool) (S : Finset V) : Prop :=
  let t := sizeShift g z S
  let T := g.xs.toFinset \ S
  (t < g.ε ∧ -g.ε ≤ g.ex z S) ∨ (t ≤ g.ε ∧ -g.ε < g.ex (!z) T) ∨
    p10Fix (k+g.ε-t) < g.ex (!z) T

instance (k : ℤ) (g : Tables V) (z : Bool) (S : Finset V) :
    Decidable (p10ForceTest k g z S) := by
  unfold p10ForceTest
  dsimp only
  infer_instance

theorem p10PresentSound (r : G.P10RangeData m D e) (t : G.Encodes g L m D e)
    (hg : Normalized g) (bound : k ≤ m)
    {z : Bool} {W : Finset V} (h : p10Present k g z W) :
    (L z ∪ W).Nonempty := by
  rcases h with w | a | f
  · exact w.mono subset_union_right
  · rw [t.sizes] at a
    exact (card_pos.mp (show 0 < (L z).card by omega)).mono subset_union_left
  by_contra v
  have a : L z = ∅ := not_nonempty_iff_eq_empty.mp (fun h => v (h.mono subset_union_left))
  have b := t.ex z ∅ (empty_subset _)
  rw [hg.empty,a,union_empty] at b
  simp only [excess,total,sum_empty,card_empty] at b
  have := r.parity
  omega

theorem p10ForceSound (r : G.P10RangeData m D e) (t : G.Encodes g L m D e)
    (bound : k ≤ m) (z : Bool) {S : Finset V} (i : S ⊆ g.xs.toFinset)
    (test : p10ForceTest k g z S) : G.degenerate 3 (L z ∪ S) := by
  obtain ⟨M,mx,mc,df⟩ := r.mid
  have a := G.sideCard t z i
  have b := t.ex z S i
  have c := t.ex (!z) (g.xs.toFinset \ S) sdiff_subset
  rw [← G.sideCompl t z i] at c
  have q := card_add_card_compl (L z ∪ S)
  have n := r.ord
  have p := r.parity
  have l := r.lb
  unfold p10ForceTest at test
  rw [t.eps] at test
  have u := p10FixNonneg (k+e-sizeShift g z S)
  by_cases out : 3 ≤ (L z ∪ S)ᶜ.card
  · apply G.forced r.reg r.bad mx df r.de _ out
    omega
  have y := G.p10Tiny (S:=(L z ∪ S)ᶜ) (k:=k+e-sizeShift g z S) (by omega) (by omega)
  have := r.de
  unfold excess at c
  omega

omit [Fintype V] in
theorem p10Block {A W : Finset V} (ne : (A ∪ W).Nonempty)
    (d : G.degenerate 3 (A ∪ W)) (stop : ∀ x ∈ W, 4 ≤ G.deg (A ∪ W) x) :
    ∃ x ∈ A, G.deg (A ∪ W) x ≤ 3 := by
  obtain ⟨x,hx,l⟩ := d _ Subset.rfl ne
  exact ⟨x,(mem_union.mp hx).resolve_right (fun w => by have := stop x w; omega),l⟩

theorem p10SingleDemand (r : G.P10RangeData m D e) (t : G.Encodes g L m D e)
    (hg : Normalized g) (bound : k ≤ m)
    (z : Bool) {S W : Finset V} (i : S ⊆ g.xs.toFinset)
    (j : W ⊆ S) (pin : pinned g z W) (present : p10Present k g z W)
    (d : G.degenerate 3 (L z ∪ S)) : ∃ x ∈ L z, G.deg (L z ∪ W) x ≤ 3 :=
  G.p10Block (G.p10PresentSound r t hg bound present)
    (fun U h => d U (h.trans (union_subset_union (Subset.refl _) j)))
    (G.pinSound t z (j.trans i) pin)

theorem p10DoubleDemand (r : G.P10RangeData m D e) (t : G.Encodes g L m D e)
    (hg : Normalized g) (bound : k ≤ m)
    (z : Bool) {S : Finset V} (i : S ⊆ g.xs.toFinset)
    (pin : pinned g z S) (other : pinned g (!z) (g.xs.toFinset \ S))
    (l : p10Present k g z S) (u : p10Present k g (!z) (g.xs.toFinset \ S)) :
    (∃ x ∈ L z, G.deg (L z ∪ S) x ≤ 3) ∨
    (∃ x ∈ L (!z), G.deg (L (!z) ∪ (g.xs.toFinset \ S)) x ≤ 3) := by
  rcases G.degenerateOr r.bad (L z ∪ S) with d | d
  · exact .inl (G.p10Block (G.p10PresentSound r t hg bound l) d (G.pinSound t z i pin))
  rw [G.sideCompl t z i] at d
  exact .inr (G.p10Block (G.p10PresentSound r t hg bound u) d
    (G.pinSound t (!z) sdiff_subset other))

theorem p10RowsBound (r : G.P10RangeData m D e) (t : G.Encodes g L m D e)
    (bound : k ≤ m)
    (z : Bool) {S : Finset V} (i : S ⊆ g.xs.toFinset) :
    g.ex z S ≤ p10Surplus k g.ε (sizeShift g z S) := by
  have v := G.p10CapBound r bound (L z ∪ S)
  rw [t.eps,G.sideCard t z i]
  have := t.ex z S i
  omega

theorem p10MarksBound (r : G.P10RangeData m D e) (t : G.Encodes g L m D e)
    (bound : k ≤ m) {S : Finset V} (i : S ⊆ g.xs.toFinset)
    (l : 3 ≤ S.card) :
    g.edges S ≤ 3*(S.card : ℤ)-6+p10Small k g.ε S.card := by
  have c := G.p10SmallBound r bound l
  rw [t.eps]
  have := t.edges S i
  omega

theorem p10DenseImpossible (r : G.P10RangeData m D e) (t : G.Encodes g L m D e)
    (bound : k ≤ m) {S : Finset V} (i : S ⊆ g.xs.toFinset) (ne : S.Nonempty)
    (out : (S.card : ℤ)+3 ≤ 2*k+g.ε)
    (mass : 5*(S.card : ℤ) < g.edges S + 2*k + g.ε + 6)
    (d : ∀ x ∈ S, 4 ≤ g.edges S - g.edges (S.erase x)) : False := by
  have a : G.core S := by
    refine ⟨ne,fun x hx => ?_⟩
    have := d x hx
    rw [G.markedDeg t i hx] at this
    omega
  have n := r.ord
  rw [t.eps] at out mass
  have := t.edges S i
  have := G.coreMassEdges r.reg r.bad a (by omega)
  omega

end BL.Graph

