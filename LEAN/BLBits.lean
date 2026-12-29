import BLMask
open Finset
namespace BL.Mask
open BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] {G : BL.Graph V}
variable {v : ℕ → V} {s : State} {L : Bool → Finset V} {m D e : ℕ} {p : Limits}

theorem sumIx_eq (b : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    sumIx b f n = ∑ i ∈ ix n b, f i := by
  simp only [ix,sum_filter]
  induction n with
  | zero => simp [sumIx]
  | succ n ih => rw [sumIx,ih,sum_range_succ]

theorem slowCount_eq (n b : ℕ) : slowCount n b = (ix n b).card := by
  simp [slowCount,sumIx_eq]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem bytePop_small : ∀ i : Fin 256, bytePop i = slowCount 8 i := by
  decide +kernel

theorem bytePop_eq (x : ℕ) : bytePop x = (ix 8 x).card := by
  have a := bytePop_small ⟨x%256,Nat.mod_lt _ (by decide)⟩
  have h : ix 8 (x%256) = ix 8 x := by
    change ix 8 (x%2^8) = _
    ext i
    simp only [mem_ix,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩
  simp only [slowCount_eq,h,bytePop,Nat.mod_mod] at a
  exact a

theorem ix_add (b m n : ℕ) :
    (ix (m+n) b).card = (ix m b).card + (ix n (b >>> m)).card := by
  have a (k x : ℕ) : (ix k x).card = ∑ i ∈ range k, if x.testBit i then 1 else 0 := by
    rw [← sum_filter]
    simp [ix]
  rw [a,a,a,sum_range_add]
  simp only [Nat.testBit_shiftRight]

theorem ix_clip (w n b : ℕ) (le : n ≤ w) :
    (ix w (b &&& full n)).card = (ix n b).card := by
  congr 1
  ext i
  simp only [mem_ix,full,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.2.2,h.2.1⟩, fun h => ⟨h.1.trans_le le,h.2,h.1⟩⟩

@[simp] theorem pop_eq (n b : ℕ) : pop n b = (ix n b).card := by
  unfold pop
  dsimp only
  split
  next h => rw [bytePop_eq,ix_clip _ _ _ h]
  split
  next h => rw [bytePop_eq,bytePop_eq,← ix_add];exact ix_clip _ _ _ h
  split
  next h =>
    rw [bytePop_eq,bytePop_eq,bytePop_eq,← ix_add]
    change (ix 16 _).card + (ix 8 _).card = _
    rw [← ix_add]
    exact ix_clip _ _ _ h
  exact slowCount_eq _ _

@[simp] theorem ix_full (n : ℕ) : ix n (full n) = range n := by
  ext i
  simp [full,Nat.testBit_two_pow_sub_one]

omit [Fintype V] in
@[simp] theorem pick_full (v : ℕ → V) (n : ℕ) : pick v n (full n) = marks v n := by
  simp [pick,marks]

omit [Fintype V] in
theorem pick_card {n : ℕ} (h : Set.InjOn v ↑(range n)) (b : ℕ) :
    (pick v n b).card = pop n b := by
  rw [pop_eq]
  exact card_image_of_injOn (h.mono (show (↑(ix n b) : Set ℕ) ⊆ ↑(range n) from
    fun _ hi => mem_range.mpr (mem_ix.mp hi).1))

omit [Fintype V] in
theorem pick_ext {n : ℕ} {S T : Finset V} (a : S ⊆ marks v n) (b : T ⊆ marks v n)
    (h : ∀ i < n, v i ∈ S ↔ v i ∈ T) : S = T := by
  ext x
  by_cases k : x ∈ marks v n
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp k
    exact h i (mem_range.mp hi)
  simp [show x ∉ S from fun u => k (a u),show x ∉ T from fun u => k (b u)]

theorem Model.pick_inter (h : Model G s v L m D e) (a b : ℕ) :
    pick v s.n (a &&& b) = pick v s.n a ∩ pick v s.n b := by
  refine pick_ext (pick_sub ..) (inter_subset_left.trans (pick_sub ..)) ?_
  intro i hi
  simp only [mem_inter,h.mem_pick G hi,Nat.testBit_and,Bool.and_eq_true]

theorem Model.pick_diff (h : Model G s v L m D e) (a b : ℕ) :
    pick v s.n (diff s.n a b) = pick v s.n a \ pick v s.n b := by
  refine pick_ext (pick_sub ..) (sdiff_subset.trans (pick_sub ..)) ?_
  intro i hi
  simp [h.mem_pick G hi,diff,full,Nat.testBit_and,Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one,hi]

theorem Model.deg_pick (h : Model G s v L m D e) (i : ℕ) (hi : i < s.n) (b : ℕ) :
    G.deg (pick v s.n b) (v i) = pop s.n (s.ad i &&& b) := by
  rw [← G.maskCard,← pick_card h.inj]
  congr 1
  refine pick_ext ((filter_subset _ _).trans (pick_sub ..)) (pick_sub ..) ?_
  intro j hj
  simp only [mask,mem_filter,h.mem_pick G hj,Nat.testBit_and,Bool.and_eq_true,h.edge _ _ hi hj]
  exact and_comm

theorem Model.sum_pick (h : Model G s v L m D e) (b : ℕ) (f : V → ℕ) :
    ((∑ x ∈ pick v s.n b, f x : ℕ) : ℤ) =
    sumIx b (fun i => (f (v i) : ℤ)) s.n := by
  rw [sumIx_eq,pick,sum_image, Nat.cast_sum]
  exact h.inj.mono (show (↑(ix s.n b) : Set ℕ) ⊆ ↑(range s.n) from
    fun _ hi => mem_range.mpr (mem_ix.mp hi).1)

theorem Model.total_pick (h : Model G s v L m D e) (b : ℕ) :
    (G.total (pick v s.n b) : ℤ) = 2*s.edges b := by
  have eq : (G.total (pick v s.n b) : ℤ) =
      sumIx b (fun i => (pop s.n (s.ad i &&& b) : ℤ)) s.n := by
    rw [total,h.sum_pick,sumIx_eq,sumIx_eq]
    exact sum_congr rfl fun i hi => by rw [h.deg_pick _ (mem_ix.mp hi).1]
  obtain ⟨a,t⟩ := G.twiceEdges (pick v s.n b)
  rw [State.edges,← eq]
  omega

theorem Model.cross_pick (h : Model G s v L m D e) (z : Bool) (b : ℕ) :
    ((∑ x ∈ pick v s.n b, G.deg (L z) x : ℕ) : ℤ) = s.cross z b := by
  rw [h.sum_pick,State.cross,sumIx_eq,sumIx_eq]
  exact sum_congr rfl fun i hi => (h.contact z i (mem_ix.mp hi).1).symm

theorem Model.excess_pick (h : Model G s v L m D e) (z : Bool) (b : ℕ) :
    2*s.ex z b = G.excess D e (L z ∪ pick v s.n b) := by
  have d := Disjoint.mono_right (pick_sub v s.n b) (h.sep z)
  have f := h.deficit z
  have ec := h.total_pick b
  have c := h.cross_pick z b
  rw [State.ex,excess,G.unionTotal d,card_union_of_disjoint d,pick_card h.inj]
  unfold excess at f
  omega

end BL.Mask
