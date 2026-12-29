import BLDemand
open Finset
namespace BL.Mask
open BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] {G : BL.Graph V}
variable {v : ℕ → V} {s : State} {L : Bool → Finset V} {m D e : ℕ} {p : Limits}

@[simp] theorem bit_collect {n i : ℕ} {f : ℕ → Bool} :
    (collect f n).testBit i = true ↔ i < n ∧ f i = true := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect,Nat.testBit_or,Bool.or_eq_true,ih]
    by_cases q : n = i
    · subst n;cases a : f i <;> simp [Nat.testBit_two_pow]
    by_cases h : f n <;> simp [h,Nat.testBit_two_pow,q] <;> omega

def neighborhood (G : BL.Graph V) (x : V) (v : ℕ → V) (n : ℕ) :=
  collect (fun i => decide (G.adj x (v i) = 1)) n

variable {x : V} {z : Bool}

theorem Model.neighbor_count (h : Model G s v L m D e) (x : V) (b : ℕ) :
    G.deg (pick v s.n b) x = pop s.n (neighborhood G x v s.n &&& b) := by
  rw [← G.maskCard,← pick_card h.inj]
  congr 1
  refine pick_ext ((filter_subset _ _).trans (pick_sub ..)) (pick_sub ..) ?_
  intro j hj
  simp only [mask,mem_filter,h.mem_pick G hj,Nat.testBit_and,Bool.and_eq_true,neighborhood,
    bit_collect,decide_eq_true_eq,hj,true_and]
  exact and_comm

theorem Model.split (h : Model G s v L m D e) (r : Range G p m D e) (z : Bool) (x : V) :
    G.deg (L z) x + pop s.n (neighborhood G x v s.n) + G.deg (L (!z)) x = 8 := by
  have a := G.splitDeg r.reg (L z ∪ marks v s.n) x
  have b := h.neighbor_count x (full s.n)
  have f : neighborhood G x v s.n &&& full s.n = neighborhood G x v s.n := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    simp [Nat.testBit_and,full,Nat.testBit_two_pow_sub_one,neighborhood]
  rw [pick_full,f] at b
  rw [h.parts,G.degUnion (h.sep z),b] at a
  exact a

theorem ofFn_read {α : Type} {n i : ℕ} (f : ℕ → α) (a : α) (hi : i < n) :
    (Array.ofFn (fun j : Fin n => f j))[i]?.getD a = f i := by
  rw [Array.getElem?_eq_getElem (by simpa using hi),Array.getElem_ofFn];rfl

theorem step_c (s : State) (u : Row) (w : Bool) {i : ℕ} (hi : i < s.n+1) :
    (s.step u).c w i = s.nextC u w i := by
  cases w <;> exact ofFn_read _ 0 hi
theorem step_ad (s : State) (u : Row) {i : ℕ} (hi : i < s.n+1) :
    (s.step u).ad i = s.nextAd u i := ofFn_read _ 0 hi
theorem step_a (s : State) (u : Row) (w : Bool) :
    (s.step u).a w = s.nextA u w := by cases w <;> rfl
theorem step_f (s : State) (u : Row) (w : Bool) :
    (s.step u).f w = s.nextF u w := by cases w <;> rfl

def extend (v : ℕ → V) (n : ℕ) (x : V) (i : ℕ) := if i=n then x else v i

omit [Fintype V] in
theorem marks_next (v : ℕ → V) (n : ℕ) (x : V) :
    marks (extend v n x) (n+1) = insert x (marks v n) := by
  rw [marks,range_add_one,image_insert,show extend v n x n = x by simp [extend]]
  congr 1
  apply image_congr
  intro i hi
  simp [extend,(mem_range.mp hi).ne]

omit [Fintype V] in
theorem inj_next {n : ℕ} (a : Set.InjOn v ↑(range n)) (b : x ∉ marks v n) :
    Set.InjOn (extend v n x) ↑(range (n+1)) := by
  intro i hi j hj
  have p := mem_range.mp hi
  have q := mem_range.mp hj
  by_cases u : i = n
  · subst i
    by_cases w : j = n
    · exact fun _ => w.symm
    rw [extend,if_pos rfl,extend,if_neg w]
    intro h
    exact (b (mem_image.mpr ⟨j,mem_range.mpr (by omega),h.symm⟩)).elim
  by_cases w : j = n
  · subst j
    rw [extend,if_neg u,extend,if_pos rfl]
    intro h
    exact (b (mem_image.mpr ⟨i,mem_range.mpr (by omega),h⟩)).elim
  rw [extend,if_neg u,extend,if_neg w]
  exact a (mem_range.mpr (by omega)) (mem_range.mpr (by omega))

theorem Model.newEdge (h : Model G s v L m D e) (x : V) (u : Row)
    (q : u.q = neighborhood G x v s.n) (i j : ℕ) (a : i < s.n+1) (b : j < s.n+1) :
    ((s.step u).ad i).testBit j = true ↔
      G.adj (extend v s.n x i) (extend v s.n x j) = 1 := by
  rw [step_ad s u a,State.nextAd,q]
  by_cases i0 : i = s.n
  · subst i
    by_cases j0 : j = s.n
    · subst j; simp [extend,G.loop,full,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
    have k : j < s.n := by omega
    simp [extend,j0,full,Nat.testBit_and,Nat.testBit_two_pow_sub_one,neighborhood,k]
  have k : i < s.n := by omega
  by_cases j0 : j = s.n
  · subst j
    rw [if_neg i0]
    simp only [extend,if_neg i0,if_true,Nat.testBit_or,Nat.testBit_and,full,
      Nat.testBit_two_pow_sub_one,lt_self_iff_false,decide_false,Bool.and_false,Bool.false_or]
    split
    next t =>
      simp only [neighborhood,bit_collect,k,decide_eq_true_eq,true_and] at t
      simp [Nat.testBit_two_pow,G.sym (v i) x,t]
    next t =>
      simp only [neighborhood,bit_collect,k,decide_eq_true_eq,true_and] at t
      simp [G.sym (v i) x,t]
  have l : j < s.n := by omega
  rw [if_neg i0]
  simp only [extend,if_neg i0,if_neg j0,Nat.testBit_or,Nat.testBit_and,full,
    Nat.testBit_two_pow_sub_one,l,decide_true,Bool.and_true]
  split <;> simp [h.edge _ _ k l,Nat.testBit_two_pow,Ne.symm j0]

theorem Model.newContact (h : Model G s v L m D e) (r : Range G p m D e)
    (hx : x ∈ L z) (w : Bool) (i : ℕ) (hi : i < s.n+1) :
    (s.step ⟨z,G.deg (L z) x,neighborhood G x v s.n⟩).c w i =
    G.deg (moved L z x w) (extend v s.n x i) := by
  rw [step_c _ _ _ hi]
  by_cases a : i = s.n
  · subst i
    by_cases eq : w = z
    · subst w
      have := G.eraseDegree hx x
      rw [G.loop] at this
      simp [State.nextC,moved,extend]
      omega
    have ne : w = !z := by cases w <;> cases z <;> simp at eq ⊢
    simp [State.nextC,eq,moved,extend,-pop_eq]
    rw [ne]
    have := h.split r z x
    omega
  have b : i < s.n := by omega
  simp only [State.nextC,extend,moved,if_neg a,h.contact _ _ b,neighborhood,
    bit_collect,b,decide_eq_true_eq,true_and]
  by_cases eq : w = z
  · subst w
    have l := G.eraseDegree hx (v i)
    rw [G.sym] at l
    have := G.simple x (v i)
    simp only [if_true,true_and]
    split <;> omega
  simp [eq]

def actual (G : BL.Graph V) (s : State) (v : ℕ → V) (L : Bool → Finset V) (z : Bool) (x : V) :
    Row := ⟨z,G.deg (L z) x,neighborhood G x v s.n⟩

theorem Model.step (h : Model G s v L m D e) (r : Range G p m D e) (hx : x ∈ L z) :
    Live G m D e (s.step (actual G s v L z x)) := by
  have notin : x ∉ L (!z) := by rw [← h.parts];simp [hx]
  have noMark := disjoint_left.mp (h.sep z) hx
  let row := actual G s v L z x
  have tok : (s.step row).n = s.n+1 := rfl
  change Live _ _ _ _ (s.step row)
  refine ⟨extend v s.n x,moved L z x,inj_next h.inj noMark,?_,?_,h.eps,
    ?_,?_,h.newContact r hx,h.newEdge x row rfl,?_⟩
  · intro w
    rw [tok,marks_next]
    simp only [moved]
    by_cases wz : w = z
    · subst w
      have eq : (L z).erase x ∪ insert x (marks v s.n) = L z ∪ marks v s.n := by
        ext u
        by_cases e : u = x
        · subst u; simp [hx]
        simp [e]
      simp [eq,h.parts]
    have o : (!w) = z := by cases w <;> cases z <;> simp at wz ⊢
    rw [if_neg wz,if_pos o]
    have eq : L w ∪ insert x (marks v s.n) = insert x (L w ∪ marks v s.n) := by
      ext; simp [or_comm,or_left_comm]
    rw [eq,compl_insert,h.parts,o]
  · intro w
    rw [tok,marks_next]
    simp only [moved]
    apply disjoint_left.mpr
    intro y hy k
    rcases mem_insert.mp k with a | a
    · subst y
      split at hy
      · exact not_mem_erase _ _ hy
      next a =>
        have o : w = !z := by cases w <;> cases z <;> simp at a ⊢
        exact notin (o ▸ hy)
    split at hy
    · exact disjoint_left.mp (h.sep _) (mem_erase.mp hy).2 a
    exact disjoint_left.mp (h.sep _) hy a
  · intro w
    simp only [step_a,row,actual,State.nextA,moved,h.sizes]
    by_cases q : w=z
    · subst w;rw [if_pos rfl,if_pos rfl]
      have := card_erase_add_one hx
      omega
    simp [q]
  · intro w
    simp only [step_f,row,actual,State.nextF,moved]
    by_cases eq : w=z
    · subst w;rw [if_pos rfl,if_pos rfl]
      have := G.eraseTotal _ x hx
      have := card_erase_add_one hx
      have f := h.deficit z
      unfold excess at f ⊢
      omega
    rw [if_neg eq,if_neg eq]
    exact h.deficit w
  intro w
  unfold moved
  split
  · exact G.sparseMono (h.sparse _) (erase_subset _ _)
  exact h.sparse _

end BL.Mask
