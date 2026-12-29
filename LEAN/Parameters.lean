import Incidence
import P10Jump
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)
variable {M X H S T C F L : Finset V} {D : ℕ} {u v w x y : V}

variable {m e : ℕ}

theorem exactMax (reg : G.regular8) (bad : ¬G.packing)
    (ma : G.Maximal X) (half : X.card + 2 ≤ Xᶜ.card)
    (r : G.total X + 12 + 2*D = 6*X.card) : G.ExactSide D X := by
  have high := G.largeMinFive reg bad ma half
  have c : G.core Xᶜ :=
    ⟨card_pos.mp (by omega),fun x hx => le_trans (by decide : 4 ≤ 5) (high x hx)⟩
  have d := G.outside bad c
  rw [compl_compl] at d
  exact ⟨d,r,high⟩

theorem maximalAddFive (reg : G.regular8) (bad : ¬G.packing)
    (ma : G.Maximal X) (half : X.card+2 ≤ Xᶜ.card)
    (i : x ∈ Xᶜ) (d : G.deg Xᶜ x = 5) : G.Maximal (insert x X) := by
  have h := mem_compl.mp i
  have a := G.splitDeg reg X x
  have b := card_insert_of_not_mem h
  have := card_add_card_compl X
  intro T t
  have := card_add_card_compl T
  have := G.stepBound reg bad ma (T:=T) (by omega) (by omega)
  rw [G.insertTotal X x h]
  omega

theorem isoMax (reg : G.regular8) (bad : ¬G.packing)
    (ma : G.Maximal X) (half : X.card+4 ≤ Xᶜ.card) : G.isolatedFive X := by
  intro x hx y hy dx dy
  by_cases ne : x = y
  · rw [ne,G.loop]
  have p := G.maximalAddFive reg bad ma (by omega) hx dx
  have a := G.largeMinFive reg bad p (by
    rw [compl_insert,card_insert_of_not_mem (mem_compl.mp hx),card_erase_of_mem hx]
    omega)
  rw [compl_insert] at a
  have := a _ (mem_erase.mpr ⟨Ne.symm ne,hy⟩)
  have := G.eraseDegree hx y
  rw [G.sym x y];omega

theorem twoMax (reg : G.regular8) (bad : ¬G.packing)
    (ma : G.Maximal X) (half : X.card+6 ≤ Xᶜ.card) : G.TwoFree X := by
  refine ⟨G.isoMax reg bad ma (by omega),?_⟩
  intro x hx d
  apply G.isoMax reg bad (G.maximalAddFive reg bad ma (by omega) hx d)
  rw [compl_insert,card_insert_of_not_mem (mem_compl.mp hx),card_erase_of_mem hx];omega

theorem adjacentOrIsolated (reg : G.regular8) (bad : ¬G.packing)
    (mx : G.Maximal M) (df : G.total M + 12 + 2*D = 6*M.card)
    (o : G.LeastCore S) (ex : G.ExactSide D X) (k : M.card ≤ X.card+1)
    (no : ¬G.isolatedFive X) : G.cut S ≤ 2*(X.card+7+D) ∧
    (G.cut S = 2*(X.card+7+D) → S.card ≤ Xᶜ.card-1) := by
  unfold isolatedFive at no
  push_neg at no
  obtain ⟨u,i,v,j,du,dv,a⟩ := no
  have := G.simple u v
  exact G.adjacentCost reg bad mx df o ex k i j du dv (by omega)

theorem earlyCost (reg : G.regular8) (bad : ¬G.packing)
    (mx : G.Maximal M) (df : G.total M + 12 + 2*D = 6*M.card)
    (o : G.LeastCore S) (ex : G.ExactSide D X) (k : M.card ≤ X.card+2)
    (l : 5 ≤ Xᶜ.card) (many : 61*G.total Xᶜ < 360*Xᶜ.card)
    (init : X.card+1 < M.card → G.isolatedFive X) :
    G.cut S ≤ 2*(X.card+8+D) ∧
    (G.cut S = 2*(X.card+8+D) → S.card+2 ≤ Xᶜ.card) := by
  by_cases a : G.isolatedFive X
  · have no : ¬∀ x ∈ Xᶜ, G.deg Xᶜ x = 5 → G.isolatedFive (insert x X) :=
      fun b => (not_le_of_gt many) (G.incidence61 reg bad mx df ex (by omega) l ⟨a,b⟩)
    push_neg at no
    obtain ⟨x,hx,d,m⟩ := no
    have c := card_insert_of_not_mem (mem_compl.mp hx)
    have j := G.adjacentOrIsolated reg bad mx df o (G.deleteFive reg ex a hx d) (by omega) m
    rw [compl_insert,card_erase_of_mem hx] at j
    constructor <;> omega
  have := G.adjacentOrIsolated reg bad mx df o ex (by by_contra v;exact a (init (by omega))) a
  constructor <;> omega

/-- End of the first part of P16, including the exact least-side order. -/
theorem firstLow (reg : G.regular8) (bad : ¬G.packing)
    (ord : Fintype.card V = 2*m+e) (parity : e ≤ 1) (lb : 17 ≤ Fintype.card V)
    (ub : Fintype.card V ≤ 105)
    (mx : G.Maximal M) (mc : M.card = m)
    (df : G.total M + 12 + 2*D = 6*M.card) (o : G.LeastCore S) :
    G.cut S = 2*(Sᶜ.card+6+D) ∧ m ≤ Sᶜ.card ∧ Sᶜ.card ≤ m+1 := by
  obtain ⟨q,hq⟩ := G.halfCut reg S
  have n : 16 ≤ Fintype.card V := by omega
  have hi := (G.frameBounds reg n bad o hq).1
  have lo := G.leastBound reg n bad ord mx mc df o
  have c := card_add_card_compl S
  have p := card_add_card_compl M
  obtain ⟨X,x,r⟩ := G.firstExact reg bad mx df (by omega) (by omega) (by omega)
  have k := card_add_card_compl X
  have a := G.balance reg X
  have b := G.balance reg Xᶜ
  rw [← G.cutSymm] at b
  have := r.eq
  have h := G.earlyCost reg bad mx df o r (by omega) (by omega) (by omega)
    (fun h => False.elim (by omega))
  omega

/-- Starting the incidence argument at m−2. -/
theorem nextLow (reg : G.regular8) (bad : ¬G.packing)
    (ord : Fintype.card V = 2*m+e) (parity : e ≤ 1) (lb : 17 ≤ Fintype.card V)
    (mx : G.Maximal M) (mc : M.card = m)
    (df : G.total M + 12 + 2*D = 6*M.card) (o : G.LeastCore S) :
    G.cut S ≤ 2*(m+6+D) ∨ 61*(4+2*D) ≤ 6*(m+e+2)+122*e := by
  obtain ⟨X,ma,size,z⟩ := G.flatTwo reg bad ord parity (by omega) mx mc df
  have p := card_add_card_compl X
  have a := G.balance reg X
  have b := G.balance reg Xᶜ
  rw [← G.cutSymm] at b
  by_cases many : 61*G.total Xᶜ < 360*Xᶜ.card
  · have ex := G.exactMax reg bad ma (by omega) z
    have q := G.earlyCost reg bad mx df o ex (by omega) (by omega) many
      (fun _ => G.isoMax reg bad ma (by omega))
    left;omega
  right;omega

theorem jumpThree (reg : G.regular8) (bad : ¬G.packing)
    (ord : Fintype.card V = 2*m+e) (parity : e ≤ 1) (lb : 17 ≤ Fintype.card V)
    (mx : G.Maximal M) (mc : M.card = m) (df : G.total M + 12 + 2*D = 6*M.card)
    (ma : G.Maximal X) (size : X.card+3 = m) :
    (G.total X + 12 + 2*D = 6*X.card ∧ 61*(2*D) ≤ 6*Xᶜ.card+122*e) ∨
    (G.total X + 12 + 2*D = 6*X.card+2 ∧ 1 ≤ D ∧ D ≤ e+1 ∧
      (∀ w ∈ Xᶜ, 6 ≤ G.deg Xᶜ w) ∧ (e < D → 37 ≤ Xᶜ.card)) := by
  obtain ⟨Y,my,sy,dy⟩ := G.flatTwo reg bad ord parity (by omega) mx mc df
  have a := card_add_card_compl X
  have b := card_add_card_compl Y
  have p := G.balance reg X
  have q := G.balance reg Xᶜ
  rw [← G.cutSymm] at q
  have h5 := G.largeMinFive reg bad ma (by omega)
  have low := G.basicSmall reg bad X (by omega) (by omega)
  have no := G.stepBound reg bad ma (T:=Y) (by omega) (by omega)
  have up (v : V) (hv : v ∈ Xᶜ) : G.total X + 2 * G.deg X v ≤ G.total Y := by
    have u := mem_compl.mp hv
    have t := my (insert v X) (by rw [card_insert_of_not_mem u];omega)
    rwa [G.insertTotal X v u] at t
  by_cases f : G.total X + 12 + 2*D = 6*X.card
  · refine Or.inl ⟨f,?_⟩
    have ex := G.exactMax reg bad ma (by omega) f
    have := G.incidence61 reg bad mx df ex (by omega) (by omega) (G.twoMax reg bad ma (by omega))
    omega
  have high (v : V) (hv : v ∈ Xᶜ) : 6 ≤ G.deg Xᶜ v := by
    have := h5 v hv
    have := up v hv
    have := G.splitDeg reg X v
    omega
  have sum : 6*Xᶜ.card ≤ G.total Xᶜ := by
    simpa [mul_comm] using sum_le_sum high
  have near : ∃ v ∈ Xᶜ, G.deg Xᶜ v ≤ 6 := by
    by_contra ng
    push_neg at ng
    have cost : 7*Xᶜ.card ≤ G.total Xᶜ := by
      simpa [mul_comm] using sum_le_sum (show ∀ x ∈ Xᶜ, 7 ≤ G.deg Xᶜ x from ng)
    omega
  obtain ⟨v,hv,d⟩ := near
  have := G.splitDeg reg X v
  have := up v hv
  obtain ⟨i,u⟩ := G.twiceEdges X
  have step : G.total X + 12 + 2*D = 6*X.card+2 := by omega
  refine Or.inr ⟨step,by omega,by omega,high,?_⟩
  intro large
  refine G.sixJump reg bad mx df (by omega) step ?_ (by omega)
  intro w hw
  have u := sum_erase_add Xᶜ (G.deg Xᶜ) hw
  have z : 6*(Xᶜ.erase w).card ≤ ∑ y ∈ Xᶜ.erase w, G.deg Xᶜ y := by
    simpa [mul_comm] using sum_le_sum (s:=Xᶜ.erase w)
      (fun y hy => high _ (mem_of_mem_erase hy))
  have g : (∑ y ∈ Xᶜ, G.deg Xᶜ y) = G.total Xᶜ := rfl
  have := card_erase_add_one hw
  have := high w hw
  omega

theorem smallParameters (reg : G.regular8) (bad : ¬G.packing)
    (ord : Fintype.card V = 2*m+e) (parity : e ≤ 1) (lb : 17 ≤ Fintype.card V)
    (ub : Fintype.card V ≤ 26)
    (mx : G.Maximal M) (mc : M.card = m)
    (df : G.total M + 12 + 2*D = 6*M.card) (o : G.LeastCore S) :
    D ≤ e ∧ G.cut S = 2*(m+6+D) := by
  have k := G.nextLow reg bad ord parity lb mx mc df o
  have b := G.firstLow reg bad ord parity lb (by omega) mx mc df o
  obtain ⟨X,size,ma⟩ := G.maximaAt (m-3) (by omega)
  have := card_add_card_compl X
  have := G.jumpThree reg bad ord parity lb mx mc df ma (by omega)
  omega

end BL.Graph
