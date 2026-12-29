import P10BridgeScreen
open Finset BanLinial.Reflection.H97
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)
variable {g : Tables V} {L : Bool → Finset V} {m D e : ℕ} {k : ℤ}

def p10Lower (k : ℤ) (g : Tables V) : Prop :=
  k ≤ 9-g.ε ∨ ∃ z, k ≤ g.a z ∨ 3*(k-g.a z) ≤ 8-g.ε+g.f z ∨
    2*(k-g.a z) ≤ (∑ i ∈ g.xs.toFinset, g.contact z i) - 11 - 2*g.f z ∨
    ∃ i ∈ g.xs.toFinset, k ≤ g.a z + g.contact z i

instance (k : ℤ) (g : Tables V) : Decidable (p10Lower k g) := by
  unfold p10Lower
  infer_instance

theorem p10ContactSum (t : G.Encodes g L m D e) (z : Bool) :
    (∑ i ∈ g.xs.toFinset, g.contact z i) ≤ (G.cut (L z) : ℤ) := by
  have a : g.xs.toFinset ⊆ (L z)ᶜ := fun x hx =>
    mem_compl.mpr (fun h => disjoint_left.mp (t.sep z) h hx)
  have b : (∑ i ∈ g.xs.toFinset, G.deg (L z) i) ≤ G.cut (L z) := by
    rw [G.cutSymm,cut,compl_compl]
    exact sum_le_sum_of_subset_of_nonneg a (by intros;omega)
  rw [sum_congr rfl (fun i hi => t.contact z i hi),← Nat.cast_sum]
  omega

theorem p10LowerSound (r : G.P10RangeData m D e) (t : G.Encodes g L m D e)
    (hg : Normalized g) (h : p10Lower k g) : k ≤ m := by
  rcases h with p | ⟨z,a⟩
  · rw [t.eps] at p
    have := r.lb
    omega
  rw [t.eps,t.sizes] at a
  have b := t.ex z ∅ (empty_subset _)
  rw [hg.empty,union_empty] at b
  unfold excess at b
  have u := G.balance r.reg (L z)
  have v := G.p10ContactSum t z
  have := r.de
  rcases a with a | a | a | ⟨i,hi,j⟩
  · omega
  · omega
  · omega
  have c := G.p10ContactBound t z hi
  rw [t.sizes] at c
  omega

def p10Inspect (k : ℤ) (g : Tables V) : Hint V → Verdict V
  | .stop => .unknown
  | .cap z S =>
      if S ⊆ g.xs.toFinset ∧ p10Surplus k g.ε (sizeShift g z S) < g.ex z S
      then .reject else .unknown
  | .smallSet S =>
      if S ⊆ g.xs.toFinset ∧ 3 ≤ S.card ∧
        3*(S.card : ℤ)-6+p10Small k g.ε S.card < g.edges S then .reject else .unknown
  | .dense S =>
      if S ⊆ g.xs.toFinset ∧ S.Nonempty ∧ (S.card : ℤ)+3 ≤ 2*k+g.ε ∧
        5*(S.card : ℤ) < g.edges S + 2*k + g.ε + 6 ∧
        ∀ x ∈ S, 4 ≤ g.edges S - g.edges (S.erase x)
      then .reject else .unknown
  | .rest z =>
      if p10Present k g z ∅ then .branch (single z ∅) else .unknown
  | .one z S W =>
      if S ⊆ g.xs.toFinset ∧ W ⊆ S ∧ pinned g z W ∧ p10Present k g z W ∧
        p10ForceTest k g z S
      then .branch (single z W) else .unknown
  | .both S =>
      if S ⊆ g.xs.toFinset ∧ pinned g false S ∧ pinned g true (g.xs.toFinset \ S) ∧
        p10Present k g false S ∧ p10Present k g true (g.xs.toFinset \ S)
      then .branch (double S (g.xs.toFinset \ S)) else .unknown

theorem p10InspectSound (r : G.P10RangeData m D e) (t : G.Encodes g L m D e)
    (hg : Normalized g) (bound : k ≤ m)
    (d : ∀ z, G.degenerate 3 (L z)) (hint : Hint V) :
    G.justified g L (p10Inspect k g hint) := by
  cases hint with
  | stop => trivial
  | cap z S =>
    simp only [p10Inspect]
    split
    next h => exact (not_le_of_gt h.2 (G.p10RowsBound r t bound z h.1)).elim
    trivial
  | smallSet S =>
    simp only [p10Inspect]
    split
    next h => exact (not_le_of_gt h.2.2 (G.p10MarksBound r t bound h.1 h.2.1)).elim
    trivial
  | dense S =>
    simp only [p10Inspect]
    split
    next h => exact (G.p10DenseImpossible r t bound h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).elim
    trivial
  | rest z =>
    simp only [p10Inspect]
    split
    next h =>
      have l := G.p10PresentSound r t hg bound h
      rw [union_empty] at l
      refine ⟨z,by simp [single],empty_subset _,?_⟩
      simpa [single] using d z _ Subset.rfl l
    trivial
  | one z S W =>
    simp only [p10Inspect]
    split
    next h =>
      have a := G.p10ForceSound r t bound z h.1 h.2.2.2.2
      exact ⟨z,by simp [single],h.2.1.trans h.1,
        G.p10SingleDemand r t hg bound z h.1 h.2.1 h.2.2.1 h.2.2.2.1 a⟩
    trivial
  | both S =>
    simp only [p10Inspect]
    split
    next h =>
      rcases G.p10DoubleDemand r t hg bound false h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 with a | b
      · exact ⟨false,rfl,h.1,a⟩
      exact ⟨true,rfl,sdiff_subset,b⟩
    trivial

def P10Outcome (k : ℤ) (g : Tables V) : Verdict V → Prop
  | .unknown => True
  | .reject => False
  | .branch req => ∃ z d Q, P10Witness k g req z d Q ∧
      ∃ x ∉ g.xs.toFinset, P10Possible (takeAt x g ⟨z,d,Q⟩)

theorem p10InspectPossible (h : P10Possible g) (lo : p10Lower k g) (hint : Hint V) :
    P10Outcome k g (p10Inspect k g hint) := by
  obtain ⟨H,m,D,e,r,hg,L,t,d⟩ := h
  have bound := H.p10LowerSound r t hg lo
  have a := H.p10InspectSound r t hg bound d hint
  cases v : p10Inspect k g hint with
  | unknown => trivial
  | reject => rw [v] at a; exact a
  | branch req =>
    rw [v] at a
    obtain ⟨z,u,Q,w,_,_,_,x,hx,c⟩ := H.p10Covered r t hg d bound (req:=req) a
    exact ⟨z,u,Q,w,x,hx,H,m,D,e,r,c⟩

end BL.Graph

