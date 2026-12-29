import Small
namespace BL.Graph
abbrev RowKey := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def profiles (N s : ℕ) : List RowKey :=
  let U := N-6-2*s
  (List.range (U/3+1)).flatMap fun d =>
    (List.range ((U-3*d)/2+1)).flatMap fun b =>
      let a := U-3*d-2*b
      let M := N-d-b-a
      (List.range (min M 14 + 1)).flatMap fun l =>
        if 3 ≤ l ∧ (l = M ∨ 6 ≤ N-l) then
          ((List.range (min 5 (l-1)+1)).filter fun r => decide
            (max 2 (max (5-(N-M)) (2*(N+4+s)-3*(N-1))) ≤ r ∧ (l-5)*r < 20)).map
              fun r => (M,a,b,d,l,r)
        else []

def compatible (N s M a b d l r : ℕ) : Prop :=
  M+a+b+d=N ∧ 5*M+6*a+7*b+8*d+2*s+6=6*N ∧
  3 ≤ l ∧ l ≤ M ∧ l ≤ 14 ∧ (l=M ∨ 6 ≤ N-l) ∧
  2 ≤ r ∧ r ≤ 5 ∧ r < l ∧ 5 ≤ r+(N-M) ∧
  2*(N+4+s) ≤ 3*(N-1)+r ∧ (l-5)*r < 20

theorem profileCover {N s M a b d l r : ℕ} (h : compatible N s M a b d l r) :
    (M,a,b,d,l,r) ∈ profiles N s := by
  unfold compatible at h
  have t := h.2.2.2.2.2.2.2.2.2.2.2
  unfold profiles
  dsimp only
  refine List.mem_flatMap.mpr ⟨d,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),?_⟩
  have e : N-6-2*s-3*d-2*b = a := by omega
  have f : N-d-b-a = M := by omega
  rw [e,f]
  refine List.mem_flatMap.mpr ⟨l,List.mem_range.mpr (by omega),?_⟩
  rw [if_pos (by omega)]
  exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
    decide_eq_true ⟨by omega,t⟩⟩,rfl⟩

def rootCount (lo hi : ℕ) :=
  ((classes lo hi).map fun key => (profiles key.2.1 key.2.2).length).sum

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem innerCounts : rootCount 16 24 = 667 ∧ rootCount 25 26 = 657 := by
  decide +kernel
end BL.Graph
