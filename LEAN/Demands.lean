import Triangle
open Finset
namespace BL.Graph
universe u
variable {V : Type u} [DecidableEq V] [Fintype V] (G : BL.Graph V)

theorem degenerateOr (hn : ¬G.packing) (S : Finset V) :
    G.degenerate 3 S ∨ G.degenerate 3 Sᶜ := by
  by_cases a : G.degenerate 3 S
  · exact .inl a
  right
  intro T i nt
  by_contra l
  apply a
  have c : G.core T := by
    refine ⟨nt,fun y hy => ?_⟩
    have : ¬G.deg T y ≤ 3 := fun m => l ⟨y,hy,m⟩
    omega
  exact fun W k => G.outside hn c W fun y hy =>
    mem_compl.mpr fun yt => mem_compl.mp (i yt) (k hy)

omit [Fintype V] in
theorem propagate {M T : Finset V} (mx : G.Maximal M) (d : G.degenerate 3 T)
    (k : M.card ≤ T.card) :
    G.total T + 6*M.card ≤ G.total M + 6*T.card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases b : M.card = T.card
    · have := mx T b.symm
      omega
    obtain ⟨x,hx,low⟩ := d T Subset.rfl (card_pos.mp (by omega))
    have c := card_erase_of_mem hx
    have r := ih (T.erase x) (erase_ssubset hx)
      (fun W i => d W (i.trans (erase_subset _ _))) (by omega)
    rw [G.eraseTotal T x hx]
    omega

def excess (D e : ℕ) (S : Finset V) : ℤ :=
  (G.total S : ℤ) - 6*S.card + 12 + 2*D - 2*e

theorem forced (h : G.regular8) (hn : ¬G.packing) {M : Finset V}
    (mx : G.Maximal M) {D e : ℕ} (deficit : G.total M + 12 + 2*D = 6*M.card)
    (de : D ≤ e) (S : Finset V) (size : 3 ≤ Sᶜ.card)
    (cond : (S.card < Sᶜ.card ∧ M.card ≤ Sᶜ.card ∧ -(2*(e : ℤ)) ≤ G.excess D e S) ∨
      (M.card ≤ Sᶜ.card ∧ -(2*(e : ℤ)) < G.excess D e Sᶜ) ∨
      0 < G.excess D e Sᶜ) : G.degenerate 3 S := by
  rcases G.degenerateOr hn S with d | d
  · exact d
  exfalso
  have a := G.balance h S
  have b := G.balance h Sᶜ
  rw [← G.cutSymm] at b
  unfold excess at cond
  rcases cond with ⟨_,l,_⟩ | ⟨l,_⟩ | _
  · have := G.propagate mx d l
    omega
  · have := G.propagate mx d l
    omega
  have := G.sparse d size
  omega

omit [Fintype V] in
theorem blocked {L W : Finset V} (ne : L.Nonempty) (d : G.degenerate 3 (L ∪ W))
    (stop : ∀ x ∈ W, 4 ≤ G.deg (L ∪ W) x) :
    ∃ x ∈ L, G.deg (L ∪ W) x ≤ 3 := by
  obtain ⟨x,hx,l⟩ := d _ Subset.rfl (ne.mono subset_union_left)
  exact ⟨x,(mem_union.mp hx).resolve_right (fun w => by have := stop x w; omega),l⟩

theorem twoBlocked (hn : ¬G.packing) {L R U W : Finset V}
    (l : L.Nonempty) (r : R.Nonempty) (partition : (L ∪ U)ᶜ = R ∪ W)
    (a : ∀ x ∈ U, 4 ≤ G.deg (L ∪ U) x) (b : ∀ x ∈ W, 4 ≤ G.deg (R ∪ W) x) :
    (∃ x ∈ L, G.deg (L ∪ U) x ≤ 3) ∨ (∃ x ∈ R, G.deg (R ∪ W) x ≤ 3) := by
  rcases G.degenerateOr hn (L ∪ U) with d | d
  · exact .inl (G.blocked l d a)
  rw [partition] at d
  exact .inr (G.blocked r d b)

open BanLinial.Reflection.H97
theorem basicSmall (h : G.regular8) (hn : ¬G.packing)
    (S : Finset V) (size : 3 ≤ S.card) (half : S.card ≤ Sᶜ.card) :
    G.total S + 12 ≤ 6*S.card := by
  obtain ⟨A,_,k⟩ := exists_subset_card_eq size
  obtain ⟨B,b,mx⟩ := G.maxExists A
  have t : G.total B ≤ ∑ _x ∈ B, 2 := by
    apply sum_le_sum
    intro x hx
    have := G.degreeBound B x hx
    omega
  simp [b,k] at t
  have := G.intervalBound h hn mx (S.card-3) (T := S) (by omega) half
  omega

theorem smallBound (h : G.regular8) (hn : ¬G.packing) {m e : ℕ}
    (ord : Fintype.card V = 2*m+e) (lb : 14 ≤ m+e)
    (S : Finset V) (size : 3 ≤ S.card) (out : 3 ≤ Sᶜ.card) :
    (G.total S : ℤ) - 6*S.card + 12 ≤ 2 * small e S.card := by
  unfold small
  have k := card_add_card_compl S
  by_cases a : S.card ≤ Sᶜ.card
  · have := G.basicSmall h hn S size a
    omega
  have b := G.basicSmall h hn Sᶜ out (by rw [compl_compl];omega)
  have f := G.balance h S
  have g := G.balance h Sᶜ
  rw [← G.cutSymm] at g
  omega

theorem capLeft (h : G.regular8) (hn : ¬G.packing) {m D e : ℕ}
    (ord : Fintype.card V = 2*m+e) (de : D ≤ e)
    {J : Finset V} (mx : G.Maximal J) (j : J.card + 2 = m)
    (flat : G.total J + 12 + 2*D = 6*J.card)
    (S : Finset V) (size : 3 ≤ S.card) (left : S.card ≤ m) :
    G.excess D e S ≤ -(if m ≤ S.card + 2 then 2*(e : ℤ) else 0) := by
  have k := card_add_card_compl S
  have a : S.card ≤ Sᶜ.card := by omega
  unfold excess
  split
  · have := G.intervalBound h hn mx (S.card-J.card) (T := S) (by omega) a
    omega
  have := G.basicSmall h hn S size a
  omega

theorem capBound (h : G.regular8) (hn : ¬G.packing) {m D e : ℕ}
    (ord : Fintype.card V = 2*m+e) (parity : e ≤ 1) (de : D ≤ e)
    {J : Finset V} (mx : G.Maximal J) (j : J.card + 2 = m)
    (flat : G.total J + 12 + 2*D = 6*J.card)
    (S : Finset V) (size : 3 ≤ S.card) (out : 3 ≤ Sᶜ.card) :
    G.excess D e S ≤ 2 * surplus e ((S.card : ℤ)-m) := by
  have k := card_add_card_compl S
  unfold surplus
  by_cases a : S.card ≤ m
  · have := G.capLeft h hn ord de mx j flat S size a
    split_ifs at * <;> omega
  have b := G.capLeft h hn ord de mx j flat Sᶜ out (by omega)
  have f := G.balance h S
  have g := G.balance h Sᶜ
  rw [← G.cutSymm] at g
  unfold excess at b ⊢
  split_ifs at * <;> omega
end BL.Graph
