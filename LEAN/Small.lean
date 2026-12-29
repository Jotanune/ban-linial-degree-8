import Triangle
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)

omit [Fintype V] in
theorem twiceEdges (S : Finset V) : ∃ k, G.total S = 2*k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [total]⟩
  | @insert x T hx ih =>
    obtain ⟨k,b⟩ := ih
    exact ⟨k+G.deg T x,by rw [G.insertTotal T x hx]; omega⟩

theorem halfCut (h : G.regular8) (S : Finset V) : ∃ q, G.cut S = 2*q := by
  obtain ⟨k,b⟩ := G.twiceEdges S
  have := G.balance h S
  exact ⟨4*S.card-k,by omega⟩

theorem frameBounds (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing)
    {S : Finset V} (o : G.LeastCore S) {q : ℕ} (cq : G.cut S = 2*q) :
    2*S.card ≤ Fintype.card V + 1 ∧ Sᶜ.card + 6 ≤ q ∧ 2*q ≤ 3*S.card + 5 := by
  obtain ⟨x,hx,_,_,_,_,dx,_⟩ := G.tightPair h n hn o
  have c := (G.shiftFour h hn o hx dx).2.2.2
  have k := card_add_card_compl S
  have b := G.balance h Sᶜ
  rw [← G.cutSymm] at b
  have l := G.sparse (G.outside hn o.core) (by omega)
  obtain ⟨y,hy,dy⟩ := G.lowOutside h n hn o
  have e := (G.lowJoin h hn o hx dx hy dy).1
  have a := G.balance h S
  have v := G.splitDeg h S y
  have z : ∑ _w ∈ insert y S, 5 ≤ G.total (insert y S) :=
    sum_le_sum (G.frameMin h hn o hy dy)
  rw [G.insertTotal _ _ (mem_compl.mp hy),sum_const,card_insert_of_not_mem
    (mem_compl.mp hy)] at z
  simp at z
  omega

abbrev ClassKey := ℕ × ℕ × ℕ

def classes (lo hi : ℕ) : List ClassKey :=
  ((List.range (hi + 1)).filter (fun n => decide (lo ≤ n))).flatMap fun n =>
    (List.range 15).flatMap fun N =>
      ((List.range 5).filter (fun s => decide
        (2*(N-1) ≤ n+1 ∧ 2*n+7 ≤ 5*(N-1) ∧ n+1 ≤ s+2*(N-1) ∧ 2*s+6 ≤ N))).map
          (fun s => (n,N,s))

theorem inClasses (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing)
    {S : Finset V} (o : G.LeastCore S) {q : ℕ} (cq : G.cut S = 2*q)
    {lo hi : ℕ} (a : lo ≤ Fintype.card V) (b : Fintype.card V ≤ hi) (u : hi ≤ 26) :
    (Fintype.card V,S.card+1,q-S.card-5) ∈ classes lo hi := by
  obtain ⟨i,j,k⟩ := G.frameBounds h n hn o cq
  have v := card_add_card_compl S
  refine List.mem_flatMap.mpr ⟨Fintype.card V,List.mem_filter.mpr
    ⟨List.mem_range.mpr (by omega),decide_eq_true a⟩,?_⟩
  refine List.mem_flatMap.mpr ⟨S.card+1,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨q-S.card-5,List.mem_filter.mpr
    ⟨List.mem_range.mpr (by omega),decide_eq_true (by omega)⟩,rfl⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem sizesP10 : (classes 16 24).length = 30 ∧ (classes 25 26).length = 12 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem transcript16 : classes 16 24 =
    [(16,9,1), (17,10,0), (17,10,1), (17,10,2), (18,10,1), (18,10,2), (19,10,2), (19,11,0), (19,11,1), (19,11,2), (20,11,1), (20,11,2), (21,11,2), (21,12,0), (21,12,1), (21,12,2), (21,12,3), (22,12,1), (22,12,2), (22,12,3), (23,12,2), (23,12,3), (23,13,0), (23,13,1), (23,13,2), (23,13,3), (24,12,3), (24,13,1), (24,13,2), (24,13,3)] := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem transcript25 : classes 25 26 =
    [(25,13,2), (25,13,3), (25,14,0), (25,14,1), (25,14,2), (25,14,3), (25,14,4), (26,13,3), (26,14,1), (26,14,2), (26,14,3), (26,14,4)] := by
  decide +kernel
end BL.Graph
