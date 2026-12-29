import BanLinial
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] (G : BL.Graph V)

def peel (d : ℕ) : ℕ → Finset V → Finset V
  | 0, A => A
  | k+1, A => peel d k (A.filter fun x => d ≤ G.deg A x)

def kernel (d : ℕ) (A : Finset V) := G.peel d A.card A

omit [DecidableEq V] in
theorem peelSub (d k : ℕ) (A : Finset V) : G.peel d k A ⊆ A := by
  induction k generalizing A with
  | zero => exact Subset.rfl
  | succ k ih => exact (ih _).trans (filter_subset _ _)

omit [DecidableEq V] in
theorem peelKeep {d : ℕ} {S A : Finset V} (i : S ⊆ A)
    (high : ∀ x ∈ S, d ≤ G.deg S x) (k : ℕ) :
    S ⊆ G.peel d k A := by
  induction k generalizing A with
  | zero => exact i
  | succ k ih =>
    exact ih fun x hx => mem_filter.mpr ⟨i hx,(high x hx).trans (G.monoDeg i x)⟩

omit [DecidableEq V] in
theorem peelFixed {d : ℕ} {A : Finset V} (f : A.filter (fun x => d ≤ G.deg A x) = A)
    (k : ℕ) : G.peel d k A = A := by
  induction k with
  | zero => rfl
  | succ k ih => rw [peel,f,ih]

omit [DecidableEq V] in
theorem peelHigh (d k : ℕ) {A : Finset V} (enough : A.card ≤ k) :
    ∀ x ∈ G.peel d k A, d ≤ G.deg (G.peel d k A) x := by
  induction k generalizing A with
  | zero =>
    have : A = ∅ := card_eq_zero.mp (by omega)
    simp [this,peel]
  | succ k ih =>
    let B := A.filter fun x => d ≤ G.deg A x
    by_cases b : B = A
    · rw [G.peelFixed b]
      intro x hx
      have u : x ∈ B := b.symm ▸ hx
      exact (mem_filter.mp u).2
    have l := card_lt_card (show B ⊂ A from
      ⟨filter_subset _ _,fun h => b (Subset.antisymm (filter_subset _ _) h)⟩)
    exact ih (A := B) (by omega)

omit [DecidableEq V] in
theorem kernel_empty {d : ℕ} {A : Finset V} :
    G.kernel (d+1) A = ∅ ↔ G.degenerate d A := by
  constructor
  · intro empty T i nt
    by_contra v
    have a : ∀ x ∈ T, d+1 ≤ G.deg T x := by
      intro x hx
      have : ¬G.deg T x ≤ d := fun k => v ⟨x,hx,k⟩
      omega
    obtain ⟨x,hx⟩ := nt
    have e : x ∈ G.kernel (d+1) A := G.peelKeep i a A.card hx
    rw [empty] at e
    contradiction
  intro low
  apply Classical.byContradiction
  intro e
  have ne := nonempty_iff_ne_empty.mpr e
  obtain ⟨x,hx,l⟩ := low _ (G.peelSub (d+1) A.card A) ne
  exact Nat.not_succ_le_self _ ((G.peelHigh (d+1) A.card (le_refl _) x hx).trans l)

/-- The order list matters only in deciding which missing vertex is first. -/
def branches (A : Finset V) : List V → Finset V → List (Finset V × Finset V)
  | [], _ => []
  | x :: xs, must =>
      (G.kernel 4 (A.erase x),must) :: branches A xs (insert x must)

theorem branchesCover (A S : Finset V) (c : G.core S) (i : S ⊆ A)
    (diff : S ≠ A) (xs : List V) (must : Finset V) (m : must ⊆ S)
    (inside : ∀ x ∈ xs, x ∈ A)
    (full : ∀ x ∈ A, x ∈ must ∨ x ∈ xs) :
    ∃ B R, (B,R) ∈ G.branches A xs must ∧ R ⊆ S ∧ S ⊆ B ∧ B.card < A.card := by
  induction xs generalizing must with
  | nil =>
    apply False.elim
    apply diff
    exact Subset.antisymm i fun x hx => m ((full x hx).resolve_right (by simp))
  | cons x xs ih =>
    by_cases inS : x ∈ S
    · have h : ∀ v ∈ A, v ∈ insert x must ∨ v ∈ xs := by
        intro v hv
        rcases full v hv with u|u
        · exact .inl (mem_insert_of_mem u)
        rcases List.mem_cons.mp u with rfl|u
        · exact .inl (mem_insert_self _ _)
        exact .inr u
      obtain ⟨B,R,l,r,s,k⟩ := ih _ (insert_subset inS m)
        (fun v j => inside v (List.mem_cons_of_mem _ j)) h
      exact ⟨B,R,List.mem_cons_of_mem _ l,r,s,k⟩
    have j : S ⊆ A.erase x := fun v hv =>
      mem_erase.mpr ⟨fun e => inS (e ▸ hv),i hv⟩
    have a := inside x (List.mem_cons_self ..)
    exact ⟨_,_,List.mem_cons_self ..,m,G.peelKeep j c.2 _,
      (card_le_card (G.peelSub 4 _ _)).trans_lt (card_lt_card (erase_ssubset a))⟩

def scan (test : Finset V → Bool) (order : Finset V → List V) (lo : ℕ) :
    ℕ → Finset V → Finset V → Bool
  | 0, _, _ => false
  | k+1, A, must =>
    test A && (decide (A.card ≤ lo) ||
      (G.branches A (order (A \ must)) must).all fun p =>
        decide (p.1.card < lo ∨ ¬p.2 ⊆ p.1) ||
          scan test order lo k p.1 p.2)

theorem scanSound (test : Finset V → Bool) (order : Finset V → List V)
    (enumerates : ∀ A x, x ∈ order A ↔ x ∈ A)
    {lo k : ℕ} {A S must : Finset V} (pass : G.scan test order lo k A must = true)
    (c : G.core S) (i : S ⊆ A) (m : must ⊆ S) (l : lo ≤ S.card) : test S = true := by
  induction k generalizing A must with
  | zero => simp [scan] at pass
  | succ k ih =>
    rw [scan,Bool.and_eq_true] at pass
    by_cases eq : S = A
    · exact eq.symm ▸ pass.1
    have q : ¬A ⊆ S := fun v => eq (Subset.antisymm i v)
    have small := card_lt_card (show S ⊂ A from ⟨i,q⟩)
    have a : ∀ x ∈ order (A \ must), x ∈ A :=
      fun x j => (mem_sdiff.mp ((enumerates _ x).mp j)).1
    have b : ∀ x ∈ A, x ∈ must ∨ x ∈ order (A \ must) :=
      fun x j => or_iff_not_imp_left.mpr fun h => (enumerates _ _).mpr (mem_sdiff.mpr ⟨j,h⟩)
    obtain ⟨B,R,w,r,s,_⟩ := G.branchesCover A S c i eq _ must m a b
    have sub := pass.2
    simp only [Bool.or_eq_true,decide_eq_true_eq] at sub
    have sub := sub.resolve_left (by omega)
    have ok := List.all_eq_true.mp sub (B,R) w
    have v := l.trans (card_le_card s)
    have t := r.trans s
    refine ih ?_ s r
    simpa [not_lt.mpr v,t] using ok
end BL.Graph
