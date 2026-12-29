import TwoFree
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)
variable {M X H S T C F L : Finset V} {D : ℕ} {u v w x y : V}

/- Directed incidences in L can be charged to ordered distinct neighbours
of vertices in W, with no choice of a unique common neighbour. -/
omit [Fintype V] in
theorem directedPairs {W : Finset V}
    (witness : ∀ u ∈ L, ∀ v ∈ L, G.adj u v = 1 →
      ∃ w ∈ W, G.adj w u = 1 ∧ G.adj w v = 1) :
    G.total L ≤ ∑ w ∈ W, G.deg L w * (G.deg L w - 1) := by
  have one (u : V) (hu : u ∈ L) :
      G.deg L u ≤ ∑ w ∈ W, G.adj w u * (G.deg L w - 1) := by
    have e : G.deg L u = G.deg (L.erase u) u := by
      have := G.eraseDegree hu u
      rw [G.loop] at this;omega
    rw [e]
    calc
      _ ≤ ∑ v ∈ L.erase u, ∑ w ∈ W, G.adj w u * G.adj w v := by
        apply sum_le_sum
        intro v hv
        by_cases p : G.adj u v = 1
        · obtain ⟨w,hw,a,b⟩ := witness _ hu _ (mem_of_mem_erase hv) p
          rw [p,← show G.adj w u * G.adj w v = 1 by rw [a,b]]
          exact single_le_sum (f:=fun y => G.adj y u * G.adj y v)
            (fun _ _ => Nat.zero_le _) hw
        have := G.simple u v;omega
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro w _
        rw [← mul_sum]
        have := G.eraseDegree hu w
        have := G.simple w u
        change G.adj w u * G.deg (L.erase u) w = _
        by_cases a : G.adj w u = 0
        · rw [a,zero_mul,zero_mul]
        rw [show G.adj w u = 1 by omega,one_mul,one_mul]
        omega
  apply (sum_le_sum one).trans
  rw [sum_comm]
  apply le_of_eq
  exact sum_congr rfl fun w _ => by rw [← sum_mul];rfl

theorem nearBudget (reg : G.regular8) (bad : ¬G.packing)
    (mx : G.Maximal M) (df : G.total M + 12 + 2*D = 6*M.card)
    (ex : G.ExactSide D X) (k : M.card ≤ X.card+4) (l : 5 ≤ Xᶜ.card)
    (f : G.TwoFree X) :
    G.total (G.nearFive Xᶜ) ≤
      ∑ w ∈ G.level Xᶜ 7, 10 * (6 - G.deg (G.level Xᶜ 5) w) := by
  let L := G.nearFive Xᶜ
  let F := G.level Xᶜ 5
  let W := G.level Xᶜ 7
  have h : ∀ u ∈ L, ∀ v ∈ L, G.adj u v = 1 → ∃ w ∈ W, G.adj w u = 1 ∧ G.adj w v = 1 := by
    intro u hu v hv a
    obtain ⟨w,hw,d,b,c⟩ := G.nearWitness reg bad mx df ex k l f hu hv a
    exact ⟨w,mem_filter.mpr ⟨hw,d⟩,b,c⟩
  have sub : F ∪ L ⊆ Xᶜ :=
    union_subset (filter_subset _ _) ((filter_subset _ _).trans (filter_subset _ _))
  have dis : Disjoint F L := disjoint_left.mpr fun w hw j => by
    have b : G.deg Xᶜ w = 5 := (mem_filter.mp hw).2
    have := (G.parentData f j).2.1
    omega
  apply (G.directedPairs h).trans
  apply sum_le_sum
  intro w hw
  have q : G.deg Xᶜ w = 7 := (mem_filter.mp hw).2
  have a := G.monoDeg sub w
  rw [G.degUnion dis] at a
  change _ ≤ 10*(6-G.deg F w)
  exact Nat.mul_le_mul (by omega) (by omega)

theorem incidence61 (reg : G.regular8) (bad : ¬G.packing)
    (mx : G.Maximal M) (df : G.total M + 12 + 2*D = 6*M.card)
    (ex : G.ExactSide D X) (k : M.card ≤ X.card+4) (l : 5 ≤ Xᶜ.card)
    (f : G.TwoFree X) :
    360*Xᶜ.card ≤ 61*G.total Xᶜ := by
  let H := Xᶜ
  let L := G.nearFive H
  let F := G.level H 5
  let W := G.level H 7
  have lf : F ⊆ H := filter_subset _ _
  have ll : L ⊆ H := (filter_subset _ _).trans (filter_subset _ _)
  have sw : W ⊆ H := filter_subset _ _
  have dis : Disjoint F L := disjoint_left.mpr fun w hw j => by
    have b : G.deg H w = 5 := (mem_filter.mp hw).2
    have c : G.deg H w = 6 := (G.parentData f j).2.1
    omega
  have point (v : V) (hv : v ∈ H) :
      360 + 11*G.deg F v + G.deg L v + (if v ∈ W then 10*(6-G.deg F v) else 0) ≤
      61*G.deg H v + (if v ∈ F then 55+G.deg L v else 0) +
        (if v ∈ L then 5+G.deg L v else 0) := by
    have a := G.monoDeg (union_subset lf ll) v
    rw [G.degUnion dis] at a
    have b : 5 ≤ G.deg H v := ex.high v hv
    have c : G.deg H v ≤ 8 := (G.monoDeg (subset_univ H) v).trans_eq (reg v)
    by_cases w : v ∈ W
    · have h : G.deg H v = 7 := (mem_filter.mp w).2
      have j : G.deg F v ≤ 6 := G.sevenBound reg bad mx df ex k l f hv h
      rw [if_pos w]
      omega
    rw [if_neg w]
    have d : G.deg H v ≠ 7 := fun h => w (mem_filter.mpr ⟨hv,h⟩)
    by_cases y : v ∈ F
    · have d5 : G.deg H v = 5 := (mem_filter.mp y).2
      have no : G.deg F v = 0 := sum_eq_zero fun u hu =>
        f.iso v hv u (lf hu) d5 (mem_filter.mp hu).2
      rw [if_pos y]
      omega
    have d5 : G.deg H v ≠ 5 := fun h => y (mem_filter.mpr ⟨hv,h⟩)
    by_cases j : v ∈ L
    · have p : G.deg F v = 1 := (G.parentData f j).2.2.1
      rw [if_pos j]
      omega
    have no : G.deg H v = 6 → G.deg F v = 0 := fun p => by
      by_contra ng
      exact j (mem_filter.mpr ⟨mem_filter.mpr ⟨hv,p⟩,by change 0 < G.deg F v;omega⟩)
    omega
  have fh : G.arcs H F = 5*F.card := by
    rw [G.arcsSwap]
    unfold arcs
    rw [sum_congr rfl (show ∀ x ∈ F, G.deg H x = 5 from fun _ h => (mem_filter.mp h).2)]
    simp [mul_comm]
  have lh : G.arcs H L = 6*L.card := by
    rw [G.arcsSwap]
    unfold arcs
    rw [sum_congr rfl (show ∀ x ∈ L, G.deg H x = 6 from fun _ h => (G.parentData f h).2.1)]
    simp [mul_comm]
  have fl : G.arcs F L = L.card := by
    rw [G.arcsSwap]
    unfold arcs
    rw [sum_congr rfl (show ∀ x ∈ L, G.deg F x = 1 from fun _ h => (G.parentData f h).2.2.1)]
    simp
  have s := sum_le_sum point
  simp only [sum_add_distrib,← sum_filter,← mul_sum, sum_const,nsmul_eq_mul,Nat.cast_id,
    filter_mem_eq_inter,inter_eq_right.mpr sw,inter_eq_right.mpr lf,inter_eq_right.mpr ll] at s
  have ch : G.total L ≤ ∑ v ∈ W, 10*(6-G.deg F v) := G.nearBudget reg bad mx df ex k l f
  change 360*H.card ≤ 61*G.total H
  rw [← mul_sum] at ch
  unfold total at ch ⊢
  unfold arcs at fh lh fl
  rw [mul_comm H.card,mul_comm F.card,mul_comm L.card] at s
  omega

end BL.Graph
