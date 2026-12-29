import BLStep
open Finset
namespace BL.Mask
open BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] {G : BL.Graph V}
variable {v : ℕ → V} {s : State} {L : Bool → Finset V} {m D e : ℕ} {p : Limits}

theorem Model.lowTest (h : Model G s v L m D e) (r : Range G p m D e)
    {k : ℤ} (lim : k ≤ m) {z : Bool} {x : V} (hx : x ∈ L z) (b : ℕ) (strong : Bool)
    (base : lower p s k z b ≤ (G.deg (L z) x : ℤ) + pop s.n (neighborhood G x v s.n &&& b)) :
    BL.Mask.lowTest p s k z b strong ≤ (G.deg (L z) x : ℤ) + pop s.n (neighborhood G x v s.n &&& b) := by
  unfold BL.Mask.lowTest
  split
  next ok =>
    refine max_le base ?_
    simp only [Bool.and_eq_true] at ok
    have a := h.pricedErase r lim ok.2 hx
    have i := mem_union_left (pick v s.n b) hx
    have b1 := G.balance r.reg ((L z ∪ pick v s.n b).erase x)
    have b2 := G.eraseTotal _ x i
    have j := card_erase_add_one i
    rw [G.degUnion (Disjoint.mono_right (pick_sub ..) (h.sep z)),h.neighbor_count] at b2
    have f := h.excess_pick z b
    rw [State.priceLow,h.eps,h.shift]
    unfold excess at f
    omega
  exact base

structure Valid (p : Limits) (s : State) (k : ℤ) (z : Bool) (w d q : ℕ) : Prop where
  pos : ∀ i, q.testBit i = true → (s.positive z).testBit i = true
  low : d+pop s.n (q &&& w) ≤ 3
  total : d+pop s.n q ≤ 8
  bot : ∀ b strong, lowTest p s k z b strong ≤ (d:ℤ) + pop s.n (q &&& b)
  top : ∀ b, (pop s.n (q &&& b) : ℤ) ≤ upper s k b

theorem Model.valid (h : Model G s v L m D e) (r : Range G p m D e)
    {k : ℤ} (lim : k ≤ m) {z : Bool} {w : ℕ} {x : V} (hx : x ∈ L z)
    (low : G.deg (L z ∪ pick v s.n w) x ≤ 3) :
    Valid p s k z w (G.deg (L z) x) (neighborhood G x v s.n) := by
  have split := h.split r z x
  refine ⟨?_,?_,by omega,?_,?_⟩
  · intro i hi
    simp only [neighborhood,bit_collect,decide_eq_true_eq] at hi
    have := G.eraseDegree hx (v i)
    rw [G.sym (v i) x,hi.2] at this
    simp only [State.positive,bit_collect,decide_eq_true_eq,h.contact _ _ hi.1]
    exact ⟨hi.1,by omega⟩
  · rwa [G.degUnion (Disjoint.mono_right (pick_sub ..) (h.sep z)),h.neighbor_count] at low
  · intro b strong
    apply h.lowTest r lim hx
    have c := r.capBound lim ((L z ∪ pick v s.n b).erase x)
    have i := mem_union_left (pick v s.n b) hx
    have a := G.eraseTotal _ x i
    have j := card_erase_add_one i
    rw [G.degUnion (Disjoint.mono_right (pick_sub ..) (h.sep z)),h.neighbor_count] at a
    have l := h.excess_pick z b
    have e1 : (((L z ∪ pick v s.n b).erase x).card:ℤ) - m = s.shift z b - 1 := by
      rw [h.shift];omega
    rw [e1] at c
    rw [lower,h.eps]
    unfold excess at l c
    omega
  intro b
  have a : x ∉ pick v s.n b := fun u => disjoint_left.mp (h.sep z) hx (pick_sub v s.n b u)
  have f := card_insert_of_not_mem a
  rw [upper]
  split
  next v0 =>
    have u : pop s.n (neighborhood G x v s.n &&& b) ≤ pop s.n b := by
      simp only [pop_eq]
      apply card_le_card
      intro i hi
      simp only [mem_ix,Nat.testBit_and,Bool.and_eq_true] at hi ⊢
      exact ⟨hi.1,hi.2.2⟩
    omega
  next v0 =>
    have eq := pick_card h.inj b
    have c := r.smallBound lim (S:=insert x (pick v s.n b)) (by omega)
    rw [G.insertTotal _ _ a,h.neighbor_count,f,eq,show ((pop s.n b + 1:ℕ):ℤ) = (pop s.n b:ℤ)+1 by omega] at c
    rw [h.eps]
    have := h.total_pick b
    omega

theorem Live.cover {req : Request} {hint : Hint} (r : Range G p m D e)
    (h : Live G m D e s) (a : inspect p s (s.floorAt p) hint = some req) :
    ∃ z w d q, req.side z = some w ∧ Valid p s (s.floorAt p) z w d q ∧
      (req.need = 0 ∨ 5 ≤ pop s.n (q &&& req.need)) ∧ Live G m D e (s.step ⟨z,d,q⟩) := by
  obtain ⟨v,L,H⟩ := h
  obtain ⟨z,w,u,x,hx,low,joint⟩ := H.demand r (H.floor r) a
  rw [H.neighbor_count] at joint
  exact ⟨z,w,_,_,u,H.valid r (H.floor r) hx low,joint,H.step r hx⟩

variable {n w d q b lo hi : ℕ} {k : ℤ} {z : Bool}

theorem ix_inter (n a b : ℕ) : ix n (a &&& b) = ix n a ∩ ix n b := by
  ext i
  simp only [mem_ix,Nat.testBit_and,Bool.and_eq_true,mem_inter];tauto
theorem ix_union (n a b : ℕ) : ix n (a ||| b) = ix n a ∪ ix n b := by
  ext i
  simp only [mem_ix,Nat.testBit_or,Bool.or_eq_true,mem_union];tauto
theorem ix_diff (n a b : ℕ) : ix n (diff n a b) = ix n a \ ix n b := by
  ext i
  by_cases u : i < n <;>
    simp [diff,mem_ix,full,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,u]

theorem sub_count {a b : ℕ} (h : ix n a ⊆ ix n b) : pop n a ≤ pop n b := by
  simp only [pop_eq];exact card_le_card h

theorem sub_slice {a b : ℕ} (h : ix n a ⊆ ix n b) (t : ℕ) :
    ix n (a &&& t) ⊆ ix n (b &&& t) := by
  rw [ix_inter,ix_inter]
  exact inter_subset_inter h (Subset.refl _)

def Fits (n q lo hi : ℕ) := ix n lo ⊆ ix n q ∧ ix n q ⊆ ix n hi

theorem Valid.start (u : Valid p s k z w d q) :
    Fits s.n q 0 (s.positive z) := by
  constructor
  · simp [ix]
  exact fun i hi => mem_ix.mpr ⟨(mem_ix.mp hi).1,u.pos i (mem_ix.mp hi).2⟩

theorem Valid.only (u : Valid p s k z w d q) (f : Fits s.n q lo lo) :
    q = lo &&& full s.n := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_and,full,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro j
    have t := u.pos i j
    have a : i < s.n := (bit_collect.mp t).1
    exact ⟨(mem_ix.mp (f.2 (mem_ix.mpr ⟨a,j⟩))).2,a⟩
  exact fun j => (mem_ix.mp (f.1 (mem_ix.mpr ⟨j.2,j.1⟩))).2

theorem Fits.shrink (u : Fits n q lo hi)
    (bound : pop n (q &&& b) ≤ pop n (lo &&& b)) :
    Fits n q lo (diff n hi b ||| lo) := by
  have eq := eq_of_subset_of_card_le (sub_slice u.1 b) (by simpa only [pop_eq] using bound)
  rw [ix_inter,ix_inter] at eq
  refine ⟨u.1,?_⟩
  rw [ix_union,ix_diff]
  intro i hi
  by_cases a : i ∈ ix n b
  · exact mem_union_right _ (mem_inter.mp (eq.symm ▸ (mem_inter.mpr ⟨hi,a⟩) :
      i ∈ ix n lo ∩ ix n b)).1
  exact mem_union_left _ (mem_sdiff.mpr ⟨u.2 hi,a⟩)

theorem Fits.grow (u : Fits n q lo hi)
    (bound : pop n (hi &&& b) ≤ pop n (q &&& b)) :
    Fits n q (lo ||| (hi &&& b)) hi := by
  have eq := eq_of_subset_of_card_le (sub_slice u.2 b) (by simpa only [pop_eq] using bound)
  refine ⟨?_,u.2⟩
  rw [ix_union,← eq,ix_inter]
  exact union_subset u.1 inter_subset_left

theorem Fits.split (u : Fits n q lo hi) (i : ℕ) :
    Fits n q lo (diff n hi (2^i)) ∨ Fits n q (lo ||| 2^i) hi := by
  by_cases a : i ∈ ix n q
  · right
    refine ⟨?_,u.2⟩
    rw [ix_union]
    apply union_subset u.1
    intro j hj
    simp only [mem_ix,Nat.testBit_two_pow,decide_eq_true_eq] at hj
    rwa [← hj.2]
  left
  refine ⟨u.1,?_⟩
  rw [ix_diff]
  intro j hj
  refine mem_sdiff.mpr ⟨u.2 hj,?_⟩
  intro j0
  simp only [mem_ix,Nat.testBit_two_pow,decide_eq_true_eq] at j0
  exact a (j0.2 ▸ hj)

theorem Valid.clip (u : Valid p s k z w d q) (f : Fits s.n q lo hi) :
    Fits s.n q lo (clip s.n w d lo hi) := by
  unfold BL.Mask.clip
  split
  next v =>
    have eq := eq_of_subset_of_card_le f.1 (show (ix s.n q).card ≤ (ix s.n lo).card by
      have := u.total
      rw [← pop_eq,← pop_eq];omega)
    exact ⟨f.1,by rw [eq]⟩
  split
  · have := u.low
    exact f.shrink (by omega)
  exact f

theorem Valid.limits (u : Valid p s k z w d q) (f : Fits s.n q lo hi) :
    d+pop s.n lo ≤ 8 ∧ d+pop s.n (lo &&& w) ≤ 3 := by
  exact ⟨le_trans (Nat.add_le_add_left (sub_count f.1) _) u.total,
    le_trans (Nat.add_le_add_left (sub_count (sub_slice f.1 w)) _) u.low⟩

theorem Valid.range (u : Valid p s k z w d q) :
    d ≤ 3 ∧ lowTest p s k z 0 (p.rank == 1) ≤ d := by
  have t := u.bot 0 (p.rank == 1)
  simp [ix] at t
  have := u.low
  omega

theorem Valid.lift {strong : Bool} (u : Valid p s k z w d q) (f : Fits s.n q lo hi)
    (a : (d:ℤ)+pop s.n (hi &&& b) ≤ lowTest p s k z b strong) :
    (d:ℤ)+pop s.n (hi &&& b) = lowTest p s k z b strong ∧ Fits s.n q (lo ||| (hi &&& b)) hi := by
  have := u.bot b strong
  have := sub_count (sub_slice f.2 b)
  exact ⟨by omega,f.grow (by omega)⟩

theorem Valid.drop (u : Valid p s k z w d q) (f : Fits s.n q lo hi)
    (a : upper s k b ≤ pop s.n (lo &&& b)) :
    upper s k b = pop s.n (lo &&& b) ∧ Fits s.n q lo (diff s.n hi b ||| lo) := by
  have := u.top b
  have := sub_count (sub_slice f.1 b)
  exact ⟨by omega,f.shrink (by omega)⟩

end BL.Mask
