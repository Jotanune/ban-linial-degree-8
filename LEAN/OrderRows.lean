import Population
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset
namespace BL.OrderRows
variable {n : ℕ}
abbrev Matrix (n : ℕ) := Fin n → Fin n → ℤ

def rest (i j : Fin n) := (univ.erase i).erase j

theorem splitTwo (f : Fin n → ℤ) {i j : Fin n} (h : i < j) :
    ∑ a, f a = (∑ a ∈ rest i j, f a) + f j + f i := by
  unfold rest
  rw [sum_erase_add _ f (mem_erase.mpr ⟨h.ne',mem_univ j⟩),
    sum_erase_add _ f (mem_univ i)]

def score (w : Fin n → ℤ) (A : Matrix n) :=
  ∑ a, ∑ b, w a * w b * A a b

def exchange (A : Matrix n) (i j : Fin n) : Matrix n :=
  fun a b => A (Equiv.swap i j a) (Equiv.swap i j b)

theorem splitScore (w : Fin n → ℤ) (A : Matrix n)
    (sym : ∀ a b, A a b = A b a) (diag : ∀ a, A a a = 0)
    {i j : Fin n} (h : i < j) :
    score w A = (∑ a ∈ rest i j, ∑ b ∈ rest i j, w a*w b*A a b) +
      (∑ a ∈ rest i j, 2*w a*(w j*A j a+w i*A i a)) + 2*w i*w j*A i j := by
  unfold score
  rw [splitTwo _ h,splitTwo (fun b => w j*w b*A j b) h,
    splitTwo (fun b => w i*w b*A i b) h,diag,diag,sym j i]
  have e : (∑ a ∈ rest i j, ∑ b, w a*w b*A a b) +
        (∑ a ∈ rest i j, w j*w a*A j a) + (∑ a ∈ rest i j, w i*w a*A i a) =
      (∑ a ∈ rest i j, ∑ b ∈ rest i j, w a*w b*A a b) +
      (∑ a ∈ rest i j, 2*w a*(w j*A j a+w i*A i a)) := by
    rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    rw [splitTwo _ h,sym a j,sym a i]
    ring
  rw [← e]
  ring

theorem gain (w : Fin n → ℤ) (A : Matrix n)
    (sym : ∀ a b, A a b = A b a) (diag : ∀ a, A a a = 0)
    {i j : Fin n} (h : i < j) :
    score w (exchange A i j) - score w A =
      2*(w i-w j) * ∑ a ∈ rest i j, w a*(A j a-A i a) := by
  have f (a : Fin n) (ha : a ∈ rest i j) : Equiv.swap i j a = a :=
    Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1
  rw [splitScore w A sym diag h,splitScore w (exchange A i j) (fun _ _ => sym _ _) (fun _ => diag _) h]
  have eq : (∑ a ∈ rest i j, ∑ b ∈ rest i j, w a*w b*exchange A i j a b) =
      ∑ a ∈ rest i j, ∑ b ∈ rest i j, w a*w b*A a b := by
    refine sum_congr rfl (fun a ha => sum_congr rfl (fun b hb => ?_))
    rw [exchange,f a ha,f b hb]
  rw [eq,show exchange A i j i j = A i j by simp [exchange,sym j i],
    add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro a ha
  simp only [exchange,f a ha,Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring


def unitWeight (r : Fin n) : ℤ := ((n:ℤ)+1)^(n-r.val-1)
def weight (r : Fin n) : ℤ := unitWeight r * ((n:ℤ)+1)

theorem weightBound {r a : Fin n} (lt : r < a) : weight a ≤ unitWeight r := by
  unfold weight unitWeight
  rw [← pow_succ]
  apply pow_le_pow_right₀ (by omega)
  omega

theorem unitPos (r : Fin n) : 0 < unitWeight r :=
  pow_pos (by omega) _

theorem weightStrict {i j : Fin n} (h : i < j) : weight j < weight i := by
  refine lt_of_le_of_lt (weightBound h) ?_
  have b : (1:ℤ) < (n:ℤ)+1 := by omega
  exact lt_mul_of_one_lt_right (unitPos i) b

theorem firstDiff (A : Matrix n) (bits : ∀ a b, 0 ≤ A a b ∧ A a b ≤ 1)
    {i j r : Fin n} (hr : r ∈ rest i j)
    (before : ∀ a ∈ rest i j, a < r → A i a = A j a) (bad : A i r < A j r) :
    0 < ∑ a ∈ rest i j, weight a * (A j a - A i a) := by
  let T := (rest i j).erase r
  let f (a : Fin n) := weight a * (A i a - A j a)
  have bd : ∀ a ∈ T, f a ≤ unitWeight r := by
    intro a ha
    obtain ⟨ne,mem⟩ := mem_erase.mp ha
    rcases lt_or_gt_of_ne ne with x|x
    · simp [f,before a mem x,(unitPos r).le]
    have w : 0 ≤ weight a := mul_nonneg (unitPos a).le (by omega)
    have c := bits i a
    have d := bits j a
    exact (mul_le_of_le_one_right w (by omega : A i a - A j a ≤ 1)).trans (weightBound x)
  have s := sum_le_card_nsmul T f _ bd
  rw [nsmul_eq_mul] at s
  have k := card_le_univ T
  rw [Fintype.card_fin] at k
  have p := mul_le_mul_of_nonneg_right (show (T.card : ℤ) ≤ n by omega) (unitPos r).le
  have z : (∑ a ∈ T, f a) < weight r := by
    unfold weight
    linarith [unitPos r]
  have c := bits i r
  have d := bits j r
  have er : f r = - weight r := by simp [f, show A i r - A j r = -1 by omega]
  have neg : (∑ a ∈ rest i j, f a) < 0 := by
    rw [← sum_erase_add _ _ hr,er]
    change (∑ a ∈ T, f a) + -weight r < 0
    omega
  have ee : ∀ a, weight a * (A j a - A i a) = -f a := by intro a;unfold f;ring
  simp_rw [ee,sum_neg_distrib]
  exact neg_pos.mpr neg

variable {V : Type} (G : BL.Graph V)
def matrix (p : Fin n ≃ V) : Matrix n := fun i j => G.adj (p i) (p j)

theorem ordered (p : Fin n ≃ V) (group : Fin n → ℕ) :
    ∃ σ : Equiv.Perm (Fin n), (∀ a, group (σ a) = group a) ∧
      ∀ i j : Fin n, i < j → group i = group j →
        ∀ r ∈ rest i j,
          (∀ a ∈ rest i j, a < r → G.adj (p (σ i)) (p (σ a)) = G.adj (p (σ j)) (p (σ a))) →
          G.adj (p (σ j)) (p (σ r)) ≤ G.adj (p (σ i)) (p (σ r)) := by
  classical
  let S := univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ a, group (σ a) = group a)
  have nz : S.Nonempty := ⟨Equiv.refl _, mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩⟩
  obtain ⟨σ,hs,best⟩ := exists_max_image S (fun σ => score weight (matrix G (σ.trans p))) nz
  have t := (mem_filter.mp hs).2
  refine ⟨σ,t,?_⟩
  intro i j h e r hr before
  by_contra fail
  let A := matrix G (σ.trans p)
  have bits : ∀ a b, 0 ≤ A a b ∧ A a b ≤ 1 := by
    intro a b
    unfold A matrix
    have := G.simple ((σ.trans p) a) ((σ.trans p) b)
    omega
  have sym : ∀ a b, A a b = A b a := by intro a b;unfold A matrix;rw [G.sym]
  have diag : ∀ a, A a a = 0 := by intro a; simp [A,matrix,G.loop]
  have bad : A i r < A j r := by unfold A matrix; simp only [Equiv.trans_apply];omega
  have b : ∀ a ∈ rest i j, a < r → A i a = A j a :=
    fun a ha lt => congrArg Nat.cast (before a ha lt)
  have gainPos := mul_pos (mul_pos (by decide : (0:ℤ) < 2)
    (sub_pos.mpr (weightStrict h))) (firstDiff A bits hr b bad)
  rw [← gain weight A sym diag h] at gainPos
  have mem : (Equiv.swap i j).trans σ ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro a
    rw [Equiv.trans_apply,t]
    by_cases u : a = i
    · simp [u,e]
    by_cases v : a = j
    · simp [v,e]
    rw [Equiv.swap_apply_of_ne_of_ne u v]
  exact (not_lt.mpr (best _ mem)) (lt_of_sub_pos gainPos)

theorem orderedKind [Fintype V] (size : Fintype.card V = n) (kind : V → ℕ) :
    ∃ p : Fin n ≃ V, Monotone (kind ∘ p) ∧
      ∀ i j : Fin n, i < j → kind (p i) = kind (p j) →
        ∀ r ∈ rest i j, (∀ a ∈ rest i j, a < r → G.adj (p i) (p a) = G.adj (p j) (p a)) →
          G.adj (p j) (p r) ≤ G.adj (p i) (p r) := by
  let code := fun v : V => toLex (kind v, Fintype.equivFin V v)
  have inj : Function.Injective code := by
    intro x y he
    exact (Fintype.equivFin V).injective (congrArg (fun z => (ofLex z).2) he)
  letI : LinearOrder V := LinearOrder.lift' code inj
  let f := Fintype.orderIsoFinOfCardEq V size
  have sort : Monotone (kind ∘ f) := by
    intro i j h
    have le : code (f i) ≤ code (f j) := f.monotone h
    exact (Prod.Lex.le_iff.mp le).elim le_of_lt (fun p => le_of_eq p.1)
  obtain ⟨σ,keep,b⟩ := ordered G f.toEquiv (kind ∘ f)
  refine ⟨σ.trans f.toEquiv,?_,?_⟩
  · intro i j h
    change (kind ∘ f) (σ i) ≤ (kind ∘ f) (σ j)
    rw [keep,keep]
    exact sort h
  intro i j h k
  change (kind ∘ f) (σ i) = (kind ∘ f) (σ j) at k
  rw [keep,keep] at k
  exact b i j h k

def induced (H : Finset V) : Graph H where
  adj i j := G.adj i j
  simple _ _ := G.simple _ _
  sym _ _ := G.sym _ _
  loop _ := G.loop _

variable [DecidableEq V]
def kindOf (H L : Finset V) (y x : V) :=
  if x = y then 0 else if x ∈ L then 1 else G.deg H x + 2

def InOrder (H L : Finset V) (y : V) (p : Fin H.card ≃ H) :=
  Monotone (fun i => kindOf G H L y (p i)) ∧
  ∀ i j : Fin H.card, i < j → kindOf G H L y (p i) = kindOf G H L y (p j) →
    ∀ r ∈ rest i j, (∀ a ∈ rest i j, a < r → G.adj (p i) (p a) = G.adj (p j) (p a)) →
      G.adj (p j) (p r) ≤ G.adj (p i) (p r)

theorem frameOrder (H L : Finset V) (y : V) :
    ∃ p : Fin H.card ≃ H, InOrder G H L y p :=
  orderedKind (induced G H) (Fintype.card_coe H) (fun v => kindOf G H L y v)

theorem block (H L : Finset V) (y : V) {p : Fin H.card ≃ H} (o : InOrder G H L y p)
    {r i j : Fin H.card} (u : r < i) (v : i < j)
    (k : kindOf G H L y (p i) = kindOf G H L y (p j))
    (prefixEq : ∀ a < r, G.adj (p a) (p i) = G.adj (p a) (p j)) :
    G.adj (p r) (p j) ≤ G.adj (p r) (p i) := by
  rw [G.sym,G.sym (p r) (p i)]
  apply o.2 i j v k r (by simp [rest,u.ne,(u.trans v).ne])
  intro a _ h
  rw [G.sym,G.sym (p j) (p a)]
  exact prefixEq a h

end BL.OrderRows
