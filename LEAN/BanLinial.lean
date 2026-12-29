import Reflection
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset

namespace BL
universe u
structure Graph (V : Type u) where
  adj : V → V → ℕ
  simple : ∀ x y, adj x y ≤ 1
  sym : ∀ x y, adj x y = adj y x
  loop : ∀ x, adj x x = 0

namespace Graph
variable {V : Type u} [DecidableEq V] (G : Graph V)

def deg (S : Finset V) (x : V) := ∑ y ∈ S, G.adj x y
def total (S : Finset V) := ∑ x ∈ S, G.deg S x
def core (S : Finset V) := S.Nonempty ∧ ∀ x ∈ S, 4 ≤ G.deg S x
def packing := ∃ A B, G.core A ∧ G.core B ∧ Disjoint A B
def degenerate (d : ℕ) (S : Finset V) :=
  ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, G.deg T x ≤ d

omit [DecidableEq V] in
theorem monoDeg {S T : Finset V} (h : S ⊆ T) (x : V) : G.deg S x ≤ G.deg T x :=
  sum_le_sum_of_subset_of_nonneg h (by intros; exact Nat.zero_le _)

theorem insertTotal (S : Finset V) (x : V) (hx : x ∉ S) :
    G.total (insert x S) = G.total S + 2 * G.deg S x := by
  unfold total deg
  rw [sum_insert hx]
  simp_rw [sum_insert hx, G.loop, zero_add]
  rw [sum_add_distrib, show (∑ y ∈ S, G.adj y x) = ∑ y ∈ S, G.adj x y from
    sum_congr rfl fun y _ => G.sym y x]
  omega

theorem eraseTotal (S : Finset V) (x : V) (hx : x ∈ S) :
    G.total S = G.total (S.erase x) + 2 * G.deg S x := by
  have t := G.insertTotal (S.erase x) x (by simp)
  rw [insert_erase hx] at t
  have u := sum_erase_add S (G.adj x) hx
  rw [G.loop, add_zero] at u
  unfold deg at t ⊢
  rwa [u] at t

variable [Fintype V]
def regular8 := ∀ x, G.deg univ x = 8
def internal := ∃ A, G.core A ∧ G.core Aᶜ
def score (S : Finset V) := G.total S + G.total Sᶜ
def cut (S : Finset V) := ∑ x ∈ S, G.deg Sᶜ x

theorem splitDeg (h : G.regular8) (S : Finset V) (x : V) :
    G.deg S x + G.deg Sᶜ x = 8 :=
  (sum_add_sum_compl S (G.adj x)).trans (h x)

theorem improve (h : G.regular8) (S : Finset V) (x : V) (hx : x ∈ S)
    (low : G.deg S x ≤ 3) : G.score S < G.score (S.erase x) := by
  unfold score
  rw [compl_erase, G.insertTotal _ x (by simpa using hx), G.eraseTotal S x hx]
  have := G.splitDeg h S x
  omega

theorem anchored (h : G.regular8) {S A B : Finset V} (a : G.core A)
    (i : A ⊆ S) (j : B ⊆ Sᶜ)
    (best : ∀ T, A ⊆ T → B ⊆ Tᶜ → G.score T ≤ G.score S) : G.core S := by
  refine ⟨a.1.mono i, ?_⟩
  intro x hx
  by_cases ha : x ∈ A
  · exact (a.2 x ha).trans (G.monoDeg i x)
  by_contra hl
  have ia : A ⊆ S.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨by rintro rfl; contradiction, i hy⟩
  have jb : B ⊆ (S.erase x)ᶜ := by
    rw [compl_erase]
    exact j.trans (subset_insert _ _)
  exact not_le_of_gt (G.improve h S x hx (by omega)) (best _ ia jb)

theorem equivalence (h : G.regular8) : G.internal ↔ G.packing := by
  constructor
  · rintro ⟨S, a, b⟩
    exact ⟨S, Sᶜ, a, b, disjoint_compl_right⟩
  rintro ⟨A, B, a, b, d⟩
  classical
  let L := univ.filter (fun S : Finset V => A ⊆ S ∧ B ⊆ Sᶜ)
  have init : A ∈ L := mem_filter.mpr ⟨mem_univ _, Subset.rfl,
    fun _ hb => mem_compl.mpr (disjoint_left.mp d.symm hb)⟩
  obtain ⟨S, hs, opt⟩ := exists_max_image L G.score ⟨A, init⟩
  obtain ⟨i, j⟩ := (mem_filter.mp hs).2
  have best : ∀ T, A ⊆ T → B ⊆ Tᶜ → G.score T ≤ G.score S :=
    fun T ai bj => opt _ (mem_filter.mpr ⟨mem_univ _, ai, bj⟩)
  refine ⟨S, G.anchored h a i j best, G.anchored h b j (by simpa) ?_⟩
  intro T bt atc
  have r := best Tᶜ atc (by simpa)
  simpa [score, add_comm] using r

theorem outside (hn : ¬G.packing) {S : Finset V} (a : G.core S) :
    G.degenerate 3 Sᶜ := by
  intro T i nt
  by_contra h
  apply hn
  refine ⟨S,T,a,⟨nt,?_⟩,disjoint_left.mpr fun _ hs ht => mem_compl.mp (i ht) hs⟩
  intro x hx
  have : ¬G.deg T x ≤ 3 := fun l => h ⟨x,hx,l⟩
  omega

theorem cutSymm (S : Finset V) : G.cut S = G.cut Sᶜ := by
  unfold cut deg
  rw [compl_compl, sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => G.sym y x

theorem balance (h : G.regular8) (S : Finset V) :
    G.total S + G.cut S = S.card * 8 := by
  unfold total cut
  rw [← sum_add_distrib]
  simp [G.splitDeg h]

omit [Fintype V] in
theorem degreeBound (S : Finset V) (x : V) (hx : x ∈ S) :
    G.deg S x + 1 ≤ S.card := by
  have t := sum_erase_add S (G.adj x) hx
  rw [G.loop, add_zero] at t
  have a : ∑ y ∈ S.erase x, G.adj x y ≤ ∑ _y ∈ S.erase x, 1 :=
    sum_le_sum fun y _ => G.simple x y
  rw [t] at a
  simp [card_erase_of_mem hx] at a
  have := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  unfold deg
  omega

omit [Fintype V] in
theorem sparse {S : Finset V} (d : G.degenerate 3 S) (h : 3 ≤ S.card) :
    G.total S + 12 ≤ 6 * S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases b : S.card = 3
    · have r : G.total S ≤ ∑ _x ∈ S, 2 := by
        apply sum_le_sum
        intro x hx
        have := G.degreeBound S x hx
        omega
      simp [b] at r
      omega
    obtain ⟨x,hx,low⟩ := d S Subset.rfl (card_pos.mp (by omega))
    have c := card_erase_of_mem hx
    have r := ih (S.erase x) (erase_ssubset hx)
      (fun T i => d T (i.trans (erase_subset _ _))) (by omega)
    rw [G.eraseTotal S x hx]
    omega

theorem mass (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing)
    {S : Finset V} (a : G.core S) : Fintype.card V + 6 ≤ 3 * S.card := by
  have cs := card_add_card_compl S
  by_cases b : 3 ≤ Sᶜ.card
  · have r := G.sparse (G.outside hn a) b
    have u := G.balance h S
    have v := G.balance h Sᶜ
    rw [← G.cutSymm] at v
    have l : ∑ _x ∈ S, 4 ≤ G.total S := sum_le_sum a.2
    simp at l
    omega
  omega

omit [Fintype V] in
theorem insertSparse {S : Finset V} (d : G.degenerate 3 S) (x : V) :
    G.degenerate 4 (insert x S) := by
  intro T i nt
  by_cases a : (T.erase x).Nonempty
  · have j : T.erase x ⊆ S := by
      intro y hy
      obtain ⟨ne, m⟩ := mem_erase.mp hy
      exact (mem_insert.mp (i m)).resolve_left ne
    obtain ⟨y,hy,l⟩ := d _ j a
    refine ⟨y, (mem_erase.mp hy).2, ?_⟩
    by_cases b : x ∈ T
    · have r := sum_erase_add T (G.adj y) b
      have := G.simple y x
      unfold deg at l ⊢
      omega
    rw [erase_eq_of_not_mem b] at l
    exact l.trans (by decide)
  obtain ⟨y,hy⟩ := nt
  have t : T = {y} := by
    have e : ∀ z ∈ T, z = x := fun z hz => by
      exact Classical.byContradiction fun diff => a ⟨z, mem_erase.mpr ⟨diff,hz⟩⟩
    ext z
    rw [mem_singleton]
    exact ⟨fun hz => (e z hz).trans (e y hy).symm, fun h => h.symm ▸ hy⟩
  exact ⟨y,hy,by simp [t, deg, G.loop]⟩

def feasible (S : Finset V) := G.degenerate 4 S ∧ G.degenerate 4 Sᶜ

theorem feasibleExists (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing) :
    ∃ S, G.feasible S := by
  classical
  have u : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  have c : G.core univ := ⟨u, fun x _ => by rw [h x]; decide⟩
  let L := (univ : Finset (Finset V)).filter G.core
  obtain ⟨S,hs,small⟩ := exists_min_image L card
    ⟨univ, mem_filter.mpr ⟨mem_univ _, c⟩⟩
  have a := (mem_filter.mp hs).2
  obtain ⟨x,hx⟩ := a.1
  have d : G.degenerate 3 (S.erase x) := by
    intro T i nt
    by_contra e
    have b : G.core T := by
      refine ⟨nt,fun y hy => ?_⟩
      have : ¬G.deg T y ≤ 3 := fun l => e ⟨y,hy,l⟩
      omega
    exact (not_le_of_gt ((card_le_card i).trans_lt (card_lt_card (erase_ssubset hx))))
      (small T (mem_filter.mpr ⟨mem_univ _, b⟩))
  refine ⟨S, ?_, ?_⟩
  · simpa [insert_erase hx] using G.insertSparse d x
  intro T i nt
  obtain ⟨y,hy,l⟩ := G.outside hn a T i nt
  exact ⟨y,hy,l.trans (by decide)⟩

theorem optimalExists (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing) :
    ∃ S, G.feasible S ∧ ∀ T, G.feasible T → G.score T ≤ G.score S := by
  classical
  obtain ⟨S,f⟩ := G.feasibleExists h n hn
  obtain ⟨T,ht,best⟩ := exists_max_image (univ.filter G.feasible) G.score
    ⟨S,mem_filter.mpr ⟨mem_univ _,f⟩⟩
  exact ⟨T,(mem_filter.mp ht).2,fun U u => best U (mem_filter.mpr ⟨mem_univ _,u⟩)⟩

theorem optimalCore (h : G.regular8) {S : Finset V} (f : G.feasible S)
    (best : ∀ T, G.feasible T → G.score T ≤ G.score S)
    (d : G.degenerate 3 Sᶜ) (ne : S.Nonempty) : G.core S := by
  refine ⟨ne,fun x hx => ?_⟩
  by_contra l
  have g : G.feasible (S.erase x) := by
    refine ⟨fun T i => f.1 T (i.trans (erase_subset _ _)), ?_⟩
    rw [compl_erase]
    exact G.insertSparse d x
  exact not_le_of_gt (G.improve h S x hx (by omega)) (best _ g)

theorem optimalOriented (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing) :
    ∃ S, G.core S ∧ G.feasible S ∧ G.degenerate 3 Sᶜ ∧
      ∀ T, G.feasible T → G.score T ≤ G.score S := by
  obtain ⟨S,f,b⟩ := G.optimalExists h n hn
  have full : ¬G.degenerate 4 univ := by
    intro d
    obtain ⟨x,_,l⟩ := d univ Subset.rfl (card_pos.mp (by rw [card_univ]; omega))
    rw [h] at l
    omega
  have ne : ∀ R, G.feasible R → R.Nonempty := by
    intro R g
    by_contra e
    have := g.2
    rw [not_nonempty_iff_eq_empty.mp e, compl_empty] at this
    exact full this
  by_cases a : G.degenerate 3 Sᶜ
  · exact ⟨S,G.optimalCore h f b a (ne S f),f,a,b⟩
  have j : G.degenerate 3 S := by
    by_contra t
    apply a
    intro T i nt
    by_contra l
    apply t
    have c : G.core T := by
      refine ⟨nt,fun y hy => ?_⟩
      have : ¬G.deg T y ≤ 3 := fun m => l ⟨y,hy,m⟩
      omega
    exact fun W k => G.outside hn c W fun y hy =>
      mem_compl.mpr fun yt => mem_compl.mp (i yt) (k hy)
  have g : G.feasible Sᶜ := ⟨f.2,by simpa using f.1⟩
  have v : ∀ T, G.feasible T → G.score T ≤ G.score Sᶜ := by
    simpa [score,add_comm] using b
  rw [← compl_compl S] at j
  exact ⟨Sᶜ,G.optimalCore h g v j (ne _ g),g,j,v⟩
end Graph

def Target : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : Graph V),
  G.regular8 → 16 ≤ Fintype.card V → G.internal
end BL
