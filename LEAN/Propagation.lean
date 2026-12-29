import Pruning
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)

omit [Fintype V] in
theorem peelOne {S : Finset V} {x : V} {d : ℕ} (a : G.degenerate d S)
    (l : G.deg S x ≤ d) : G.degenerate d (insert x S) := by
  intro T i nt
  by_cases b : x ∈ T
  · have v := G.monoDeg i x
    have e : G.deg (insert x S) x = G.deg S x := by
      by_cases hx : x ∈ S
      · rw [insert_eq_of_mem hx]
      rw [deg,sum_insert hx,G.loop,zero_add]; rfl
    exact ⟨x,b,v.trans (e.trans_le l)⟩
  apply a T _ nt
  intro y j
  exact (mem_insert.mp (i j)).resolve_left fun eq => b (eq ▸ j)

omit [DecidableEq V] [Fintype V] in
theorem weakenDeg {S : Finset V} (a : G.degenerate 3 S) : G.degenerate 4 S := by
  intro T i nt
  obtain ⟨x,hx,l⟩ := a T i nt
  exact ⟨x,hx,l.trans (by decide)⟩

structure ExactSide (D : ℕ) (X : Finset V) : Prop where
  sparse : G.degenerate 3 X
  eq : G.total X + 12 + 2*D = 6*X.card
  high : ∀ x ∈ Xᶜ, 5 ≤ G.deg Xᶜ x

variable {M X S : Finset V} {D : ℕ}

theorem firstExact (h : G.regular8) (hn : ¬G.packing)
    (mx : G.Maximal M) (df : G.total M + 12 + 2*D = 6*M.card)
    (mm : 4 ≤ M.card) (a : M.card ≤ Mᶜ.card) (b : Mᶜ.card ≤ M.card+1) :
    ∃ X, X.card + 1 = M.card ∧ G.ExactSide D X := by
  have k := card_add_card_compl M
  obtain ⟨Y,c,my⟩ := G.maximaAt (M.card-1) (by omega)
  have w := card_add_card_compl Y
  have high := G.largeMinFive h hn my (by omega)
  have core : G.core Yᶜ :=
    ⟨card_pos.mp (by omega),fun x hx => le_trans (by decide : 4 ≤ 5) (high x hx)⟩
  have deg := G.outside hn core
  rw [compl_compl] at deg
  have g := G.fullStep h hn my mx (by omega) (by omega) (by omega) (by omega)
  exact ⟨Y,by omega,deg,by omega,high⟩

theorem fiveExists (h : G.regular8) (ex : G.ExactSide D X)
    (b : Xᶜ.card ≤ X.card+5) : ∃ v ∈ Xᶜ, G.deg Xᶜ v = 5 := by
  by_contra v
  have t : (∑ _x ∈ Xᶜ, 6) ≤ G.total Xᶜ := by
    apply sum_le_sum
    intro x hx
    have := ex.high x hx
    have ne : G.deg Xᶜ x ≠ 5 := fun d => v ⟨x,hx,d⟩
    omega
  have j := G.balance h X
  have k := G.balance h Xᶜ
  rw [← G.cutSymm] at k
  have a := ex.eq
  simp at t
  omega

theorem adjacentCost (h : G.regular8) (hn : ¬G.packing)
    (mx : G.Maximal M) (df : G.total M + 12 + 2*D = 6*M.card)
    (o : G.LeastCore S) (ex : G.ExactSide D X) (k : M.card ≤ X.card+1)
    {u v : V} (hu : u ∈ Xᶜ) (hv : v ∈ Xᶜ)
    (du : G.deg Xᶜ u = 5) (dv : G.deg Xᶜ v = 5) (uv : G.adj u v = 1) :
    G.cut S ≤ 2*(X.card+7+D) ∧
    (G.cut S = 2*(X.card+7+D) → S.card ≤ Xᶜ.card-1) := by
  have ne : v ≠ u := by rintro rfl;rw [G.loop] at uv;contradiction
  have a := G.splitDeg h X u
  have b := G.splitDeg h X v
  have iu := mem_compl.mp hu
  have iv := mem_compl.mp hv
  have nv : v ∉ insert u X := by simp [ne,iv]
  have uu : G.deg (insert u X) v = 4 := by
    rw [deg,sum_insert iu,G.sym v u,uv]
    unfold deg at b dv
    omega
  let T := insert v (insert u X)
  have size : T.card = X.card + 2 := by
    unfold T
    rw [card_insert_of_not_mem nv,card_insert_of_not_mem iu]
  have total : G.total T = G.total X + 14 := by
    unfold T
    rw [G.insertTotal _ _ nv,G.insertTotal _ _ iu]
    omega
  have eq := ex.eq
  have y := G.balance h T
  have tc : G.cut T = 2*(X.card+7+D) := by omega
  have d : G.degenerate 3 (insert u X) := G.peelOne ex.sparse (by omega)
  have out := (G.degenerateOr hn T).resolve_left (by
    intro low
    have := G.propagate mx low (by omega)
    omega)
  have f : G.feasible T := ⟨G.insertSparse d v,G.weakenDeg out⟩
  have score := o.best T f
  have c := G.scoreCut h T
  have s := G.scoreCut h S
  refine ⟨by omega,?_⟩
  intro cut
  let Y := Xᶜ.erase u
  have vy : v ∈ Y := mem_erase.mpr ⟨ne,hv⟩
  have comp : Tᶜ = Y.erase v := by simp [T,Y]
  rw [comp] at out
  have dy : G.degenerate 4 Y := by
    simpa [insert_erase vy] using G.insertSparse out v
  have ey : Yᶜ = insert u X := by simp [Y]
  have fy : G.feasible Y := ⟨dy,by rw [ey]; exact G.weakenDeg d⟩
  have ty := G.balance h (insert u X)
  rw [G.insertTotal _ _ iu,card_insert_of_not_mem iu] at ty

  have ec := G.cutSymm Y
  rw [ey] at ec
  have p := G.scoreCut h Y
  have opt : G.Optimal Y := ⟨fy,fun W w => (o.best W w).trans (by omega)⟩
  have cy := G.optimalCore h fy opt.best (by rw [ey];exact d) ⟨v,vy⟩
  have bound := o.least Y opt cy
  rwa [show Y.card = Xᶜ.card-1 from card_erase_of_mem hu] at bound

theorem canExtend (h : G.regular8) (hn : ¬G.packing)
    (mx : G.Maximal M) (df : G.total M + 12 + 2*D = 6*M.card)
    (o : G.LeastCore S) (ex : G.ExactSide D X) (k : M.card ≤ X.card+1)
    (before : 2*(X.card+7+D) < G.cut S ∨
      (2*(X.card+7+D) = G.cut S ∧ Xᶜ.card ≤ S.card))
    {u : V} (hu : u ∈ Xᶜ) (du : G.deg Xᶜ u = 5) : G.ExactSide D (insert u X) := by
  have a := G.splitDeg h X u
  have eq := ex.eq
  refine ⟨G.peelOne ex.sparse (by omega),?_,?_⟩
  · rw [card_insert_of_not_mem (mem_compl.mp hu),G.insertTotal _ _ (mem_compl.mp hu)]
    omega
  rw [compl_insert]
  intro v hv
  have i := (mem_erase.mp hv).2
  have j := ex.high _ i
  have q := sum_erase_add Xᶜ (G.adj v) hu
  have l := G.simple v u
  by_contra e
  have pair : G.deg Xᶜ v = 5 ∧ G.adj u v = 1 := by
    rw [G.sym u v]
    unfold deg at j e ⊢
    omega
  have b := G.adjacentCost h hn mx df o ex k hu i du pair.1 pair.2
  have r := card_pos.mpr (show Xᶜ.Nonempty from ⟨u,hu⟩)
  omega

theorem reachLevel (h : G.regular8) (hn : ¬G.packing)
    (mx : G.Maximal M) (df : G.total M + 12 + 2*D = 6*M.card)
    (mm : 4 ≤ M.card) (a : M.card ≤ Mᶜ.card) (b : Mᶜ.card ≤ M.card+1)
    (o : G.LeastCore S) (i : ℕ) (k : 2*(M.card+i+6+D) ≤ G.cut S) :
    ∃ X, X.card + 1 = M.card+i ∧ G.ExactSide D X := by
  induction i with
  | zero => exact G.firstExact h hn mx df mm a b
  | succ i ih =>
    obtain ⟨X,c,ex⟩ := ih (by omega)
    have j := card_add_card_compl M
    have q := card_add_card_compl X
    obtain ⟨u,hu,d⟩ := G.fiveExists h ex (by omega)
    exact ⟨insert u X,by rw [card_insert_of_not_mem (mem_compl.mp hu)];omega,
      G.canExtend h hn mx df o ex (by omega) (.inl (by omega)) hu d⟩
end BL.Graph
