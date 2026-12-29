import Sixteen
open Finset
namespace BL.Eleven
abbrev I := Fin 11
def all : List I := [0,1,2,3,4,5,6,7,8,9,10]
def base : List I := [0,1,2,3,4,5,6,7,8,9]
def select (m : ℕ) := all.filter (fun i => m.testBit i.val)
def pos (i j : I) := 11*i.val + j.val
def mark (m : ℕ) (i j : I) := m ||| 2^(pos i j) ||| 2^(pos j i)
def hit (m : ℕ) (i j : I) := m.testBit (pos i j)
def count (m : ℕ) (i : I) (S : List I) :=
  (S.map (fun j => if hit m i j then 1 else 0)).sum
def goal (l : ℕ) (i : I) := if i.val < l ∨ i.val = 10 then 5
    else if l = 5 ∧ i.val = 9 then 7 else 6

inductive Tree where
  | fork (i j : I) (no yes : Tree)
  | degree (i : I)
  | low (i j : I)
  | lex (r i j : I)
  | core (m : ℕ)
  | edges (m : ℕ)
  | halt

def earlier (r i j a : I) : Bool := decide (a < r ∧ a ≠ i ∧ a ≠ j)
def eqRow (on off : ℕ) (i j a : I) : Bool :=
  (hit on i a && hit on j a) || (hit off i a && hit off j a)

def check (l on off : ℕ) : Tree → Bool
  | .halt => false
  | .degree i => decide (goal l i < count on i base ∨ 10 < goal l i + count off i base)
  | .low i j => decide (i.val < l ∧ j.val < l) && hit on i j
  | .lex r i j => decide (i < j ∧ j.val < 10 ∧ r.val < 10 ∧ r ≠ i ∧ r ≠ j ∧
        goal l i = goal l j) && hit off i r && hit on j r &&
        base.all (fun a => !earlier r i j a || eqRow on off i j a)
  | .core m => let s := select m
               decide (s.length = 7) && s.all (fun i => decide (4 ≤ count on i s))
  | .edges m => let s := select m
                decide (s.length = 8 ∧ 36 < (s.map (fun i => count on i s)).sum)
  | .fork i j a b => check l on (mark off i j) a && check l (mark on i j) off b

def diagonal : ℕ := (base.map (fun i => 2^(pos i i))).sum


structure Valid (l : ℕ) (A : Graph I) : Prop where
  deg : ∀ i, A.deg base.toFinset i = goal l i
  low : ∀ i j : I, i.val < l → j.val < l → A.adj i j = 0
  lex : ∀ i j r : I, i < j → j.val < 10 → r.val < 10 → r ≠ i → r ≠ j →
    goal l i = goal l j → (∀ a : I, a < r → a ≠ i → a ≠ j → A.adj i a = A.adj j a) →
    A.adj j r ≤ A.adj i r
  seven : ∀ S : Finset I, S.card = 7 → ¬A.core S
  eight : ∀ S : Finset I, S.card = 8 → A.total S ≤ 36

variable {l on off : ℕ} {A : Graph I}

def agrees (A : Graph I) (m v : ℕ) :=
  ∀ i j, hit m i j = true → A.adj i j = v

theorem inject {i j a b : I} (e : pos i j = pos a b) : i = a ∧ j = b := by
  unfold pos at e
  have ha := a.isLt
  have hi := i.isLt
  have hj := j.isLt
  have hb := b.isLt
  have eq : i.val = a.val := by omega
  exact ⟨Fin.ext eq,Fin.ext (by omega)⟩

theorem agreesMark {m v : ℕ} (a : agrees A m v) (i j : I) (h : A.adj i j = v) :
    agrees A (mark m i j) v := by
  intro x y g
  simp only [hit,mark,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at g
  rcases g with (p|p)|p
  · exact a x y p
  · obtain ⟨rfl,rfl⟩ := inject p
    exact h
  obtain ⟨rfl,rfl⟩ := inject p
  rw [A.sym,h]

theorem initialOff (G : Graph I) : agrees G diagonal 0 := by
  have t : ∀ i j : I, hit diagonal i j = true → i = j := by decide +kernel
  intro i j h
  rw [t i j h,G.loop]

theorem countBound (a : agrees A on 1) (i : I) {S : List I} (d : S.Nodup) :
    count on i S ≤ A.deg S.toFinset i := by
  unfold count Graph.deg
  rw [← List.sum_toFinset _ d]
  apply sum_le_sum
  intro x _
  split
  next b => exact (a i x b).ge
  exact Nat.zero_le _

theorem degreeOff (b : agrees A off 0) (i : I) :
    A.deg base.toFinset i + count off i base ≤ 10 := by
  have d : base.Nodup := by decide
  unfold count Graph.deg
  rw [← List.sum_toFinset _ d,← sum_add_distrib]
  calc
    _ ≤ ∑ _x ∈ base.toFinset, (1:ℕ) := by
      apply sum_le_sum
      intro x _
      have := A.simple i x
      split
      next h => rw [b i x h]
      omega
    _ = 10 := by simp [List.toFinset_card_of_nodup d,base]

theorem checkSound (v : Valid l A) (t : Tree) (a : agrees A on 1)
    (b : agrees A off 0) (h : check l on off t = true) : False := by
  induction t generalizing on off with
  | halt => contradiction
  | fork i j u w ih jh =>
    rw [check,Bool.and_eq_true] at h
    by_cases z : A.adj i j = 0
    · exact ih a (agreesMark b i j z) h.1
    have := A.simple i j
    exact jh (agreesMark a i j (by omega)) b h.2
  | low i j =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    have := a i j h.2
    rw [v.low i j h.1.1 h.1.2] at this
    contradiction
  | degree i =>
    simp only [check,decide_eq_true_eq] at h
    have c := countBound a i (show base.Nodup by decide)
    have d := degreeOff b i
    rw [v.deg] at c d
    omega
  | lex r i j =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    rcases h with ⟨⟨⟨⟨lt,jb,rb,ne,ne',eq⟩,s⟩,t⟩,p⟩
    have q := v.lex i j r lt jb rb ne ne' eq (by
      intro x xlt xi xj
      have z : ∀ w : I, w.val < 10 → w ∈ base := by decide
      have e := p x (z x (lt_trans (show x.val < r.val from xlt) rb))
      simp only [earlier,decide_eq_true (And.intro xlt (And.intro xi xj)),
        Bool.not_true,Bool.false_or,eqRow,Bool.or_eq_true,Bool.and_eq_true] at e
      rcases e with ⟨f,g⟩|⟨f,g⟩
      · rw [a _ _ f,a _ _ g]
      rw [b _ _ f,b _ _ g])
    rw [b _ _ s,a _ _ t] at q
    omega
  | core m =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    have d : (select m).Nodup := List.Nodup.filter _ (show all.Nodup by decide)
    have c := (List.toFinset_card_of_nodup d).trans h.1
    refine v.seven _ c ⟨card_pos.mp (by omega),?_⟩
    exact fun i hi => (h.2 i (List.mem_toFinset.mp hi)).trans (countBound a i d)
  | edges m =>
    simp only [check,decide_eq_true_eq] at h
    have d : (select m).Nodup := List.Nodup.filter _ (show all.Nodup by decide)
    have c := (List.toFinset_card_of_nodup d).trans h.1
    have upper := v.eight _ c
    have lb := h.2
    rw [← List.sum_toFinset _ d] at lb
    exact (not_lt.mpr upper) (lb.trans_le (sum_le_sum (fun i _ => countBound a i d)))

theorem excluded (t : Tree) (pass : check l 0 diagonal t = true) : ¬ Valid l A := by
  intro v
  exact checkSound v t (by intro i j h; simp [hit] at h) (initialOff A) pass

theorem combine (l on off : ℕ) (i j : I) {t u : Tree}
    (a : check l on (mark off i j) t = true)
    (b : check l (mark on i j) off u = true) :
    check l on off (.fork i j t u) = true := by
  rw [check,a,b]; rfl

def Settled (l on off : ℕ) := ∃ t, check l on off t = true
theorem merge (l on off : ℕ) (i j : I)
    (a : Settled l on (mark off i j)) (b : Settled l (mark on i j) off) :
    Settled l on off := by
  obtain ⟨ta,ha⟩ := a
  obtain ⟨tb,hb⟩ := b
  exact ⟨_,combine l on off i j ha hb⟩

theorem impossible (pass : Settled l 0 diagonal) : ¬ Valid l A := by
  obtain ⟨t,h⟩ := pass
  exact excluded t h

end BL.Eleven
