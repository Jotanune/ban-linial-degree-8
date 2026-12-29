import BLBits
open Finset
namespace BL.Mask
open BL.Graph

namespace Projection

theorem side_not (w : Projection) (z : Bool) : w.side (!z) = !(w.side z) := by
  unfold side
  split <;> simp

@[simp] theorem bits_mem (xs : List ℕ) (i : ℕ) : (bits xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih =>
    simp only [bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

@[simp] theorem each_ok (n : ℕ) (f : ℕ → Bool) :
    each n f = true ↔ ∀ i < n, f i = true := by simp [each]

end Projection

variable {V : Type} [DecidableEq V] [Fintype V] {G : BL.Graph V}
variable {v : ℕ → V} {s t : State} {L : Bool → Finset V} {m D e : ℕ} {p : Limits}
variable {w : Projection}

theorem Model.proj_union (h : Model G s v L m D e) (a b : ℕ) :
    pick v s.n (a ||| b) = pick v s.n a ∪ pick v s.n b := by
  refine pick_ext (pick_sub ..) (union_subset (pick_sub ..) (pick_sub ..)) ?_
  intro i hi
  simp only [mem_union,h.mem_pick G hi,Nat.testBit_or,Bool.or_eq_true]

theorem Model.proj_single (h : Model G s v L m D e) (i : ℕ) (hi : i < s.n) :
    pick v s.n (2^i) = {v i} := by
  have a : v i ∈ marks v s.n := mem_image_of_mem v (mem_range.mpr hi)
  refine pick_ext (pick_sub ..) (singleton_subset_iff.mpr a) ?_
  intro j hj
  rw [h.mem_pick G hj,Nat.testBit_two_pow,decide_eq_true_eq,mem_singleton]
  exact ⟨fun eq => congrArg v eq.symm,
    fun eq => (h.inj (mem_range.mpr hj) (mem_range.mpr hi) eq).symm⟩

omit [Fintype V] in
theorem proj_zero (v : ℕ → V) (n : ℕ) : pick v n 0 = ∅ := by
  simp [pick,ix]

theorem Model.proj_peel (h : Model G s v L m D e) (z : Bool)
    {xs : List ℕ} (ok : Projection.peel s z xs = true) :
    G.degenerate 3 (L z ∪ pick v s.n (Projection.bits xs)) := by
  induction xs with
  | nil => simpa [Projection.bits,proj_zero] using h.sparse z
  | cons i xs ih =>
    simp only [Projection.peel,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hi,lo⟩,rest⟩ := ok
    rw [Projection.bits,h.proj_union,h.proj_single i hi]
    have eq (S T : Finset V) (x : V) : S ∪ ({x} ∪ T) = insert x (S ∪ T) := by
      ext y
      simp [or_comm,or_left_comm]
    rw [eq]
    apply G.peelOne (ih rest)
    rw [G.degUnion (Disjoint.mono_right (pick_sub ..) (h.sep z)),h.deg_pick i hi]
    rw [h.contact z i hi] at lo
    omega

omit [Fintype V] in
theorem proj_keep (v : ℕ → V) {w : Projection} {q n : ℕ}
    (valid : ∀ i < q, w.source i < n) :
    marks (fun i => v (w.source i)) q = pick v n (w.kept q) := by
  ext x
  simp only [marks,pick,mem_image,mem_range,mem_ix,Projection.kept,
    Projection.bits_mem,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,eq⟩
    exact ⟨w.source i,⟨valid i hi,i,hi,rfl⟩,eq⟩
  rintro ⟨j,⟨_,i,hi,rfl⟩,eq⟩
  exact ⟨i,hi,eq⟩

omit [Fintype V] in
theorem proj_sep {A S U W : Finset V} (sep : Disjoint A S) :
    Disjoint (A ∪ U) (S \ (U ∪ W)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨v,j⟩ := mem_sdiff.mp hy
  rcases mem_union.mp hx with a|u
  · exact disjoint_left.mp sep a v
  exact j (mem_union_left _ u)

theorem proj_partition {A B S U W : Finset V}
    (parts : (A ∪ S)ᶜ = B) (sep : Disjoint A S)
    (u : U ⊆ S) (w : W ⊆ S) (dis : Disjoint U W) :
    ((A ∪ U) ∪ (S \ (U ∪ W)))ᶜ = B ∪ W := by
  rw [← parts]
  ext x
  by_cases hx : x ∈ S
  · have a : x ∉ A := fun h => disjoint_left.mp sep h hx
    by_cases b : x ∈ U
    · have c : x ∉ W := disjoint_left.mp dis b
      simp [a,b,c,hx]
    simp [a,b,hx]
  have b : x ∉ U := fun h => hx (u h)
  have c : x ∉ W := fun h => hx (w h)
  simp [b,c,hx]

def Projection.rest (w : Projection) (v : ℕ → V) (n : ℕ)
    (L : Bool → Finset V) (z : Bool) : Finset V :=
  L (w.side z) ∪ pick v n (w.away (w.side z))

theorem Model.proj_marks (h : Model G s v L m D e)
    (valid : ∀ i < t.n, w.source i < s.n)
    (kept : w.kept t.n = diff s.n (full s.n) (w.away false ||| w.away true))
    (z : Bool) :
    marks (fun i => v (w.source i)) t.n =
      marks v s.n \ (pick v s.n (w.away z) ∪ pick v s.n (w.away (!z))) := by
  rw [proj_keep v valid,kept,h.pick_diff,pick_full,h.proj_union]
  cases z <;> simp [union_comm]

theorem Model.project (h : Model G s v L m D e) (ok : projectionOK s t w = true) :
    Model G t (fun i => v (w.source i)) (w.rest v s.n L) m D e := by
  simp only [projectionOK,Projection.tableOK,Projection.sideOK,Projection.each_ok,
    Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨eps,dis⟩,kept⟩,count⟩,tab⟩,left⟩,right⟩,lo⟩,hi⟩ := ok
  have valid : ∀ i < t.n, w.source i < s.n := fun i i' => (tab i i').1
  have sides (z : Bool) :
      (t.a z = s.a (w.side z) - pop s.n (w.away (w.side z)) ∧
       t.f z = -s.ex (w.side z) (w.away (w.side z))) ∧
      ∀ i < t.n, t.c z i = s.c (w.side z) (w.source i) +
        pop s.n (s.ad (w.source i) &&& w.away (w.side z)) := by
    cases z
    · exact lo
    exact hi
  have disjoint (z : Bool) :
      Disjoint (pick v s.n (w.away z)) (pick v s.n (w.away (!z))) := by
    have d : Disjoint (pick v s.n (w.away false)) (pick v s.n (w.away true)) := by
      rw [disjoint_iff_inter_eq_empty,← h.pick_inter,dis,proj_zero]
    cases z
    · exact d
    exact d.symm
  refine ⟨?_,?_,?_,eps.trans h.eps,?_,?_,?_,?_,?_⟩
  · apply card_image_iff.mp
    change (marks (fun i => v (w.source i)) t.n).card = (range t.n).card
    rw [proj_keep v valid,pick_card h.inj,count,card_range]
  · intro z
    rw [Projection.rest,Projection.rest,w.side_not,h.proj_marks valid kept (w.side z)]
    exact proj_partition (h.parts _) (h.sep _) (pick_sub ..) (pick_sub ..) (disjoint _)
  · intro z
    rw [Projection.rest,h.proj_marks valid kept (w.side z)]
    exact proj_sep (h.sep _)
  · intro z
    rw [Projection.rest,card_union_of_disjoint
      (Disjoint.mono_right (pick_sub ..) (h.sep (w.side z))),pick_card h.inj,
      (sides z).1.1,h.sizes]
    omega
  · intro z
    rw [Projection.rest,← h.excess_pick,(sides z).1.2]
    omega
  · intro z i h' 
    rw [Projection.rest,G.degUnion (Disjoint.mono_right (pick_sub ..) (h.sep (w.side z))),
      h.deg_pick _ (valid i h'),(sides z).2 i h',h.contact _ _ (valid i h')]
    omega
  · intro i j i' j'
    rw [(tab i i').2 j j']
    exact h.edge _ _ (valid i i') (valid j j')
  intro z
  rw [Projection.rest]
  cases w.side z
  · exact h.proj_peel false left
  exact h.proj_peel true right

theorem Refuted.project (h : Refuted p t) (ok : projectionOK s t w = true) : Refuted p s := by
  intro V _ _ G m D e r live
  obtain ⟨v,L,a⟩ := live
  exact h G r ⟨_,_,a.project ok⟩

end BL.Mask
