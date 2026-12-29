import BLPrice
open Finset
namespace BL.Mask
open BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] {G : BL.Graph V}
variable {v : ℕ → V} {s : State} {L : Bool → Finset V} {m D e : ℕ} {p : Limits}

omit [Fintype V] in
theorem pick_mono {a b n : ℕ} (v : ℕ → V) (sub : a &&& b = a) :
    pick v n a ⊆ pick v n b := by
  apply image_subset_image
  intro i hi
  have t := congrArg (fun w : ℕ => w.testBit i) sub
  simp only [Nat.testBit_and,(mem_ix.mp hi).2,Bool.true_and] at t
  exact mem_ix.mpr ⟨(mem_ix.mp hi).1,t⟩

theorem Model.unite (h : Model G s v L m D e) (r : Range G p m D e)
    {k : ℤ} (lim : k ≤ m) {b w : ℕ} (a : s.unionAsk k b w = true) :
    ∃ z, ∃ x ∈ L z, G.deg (L z ∪ pick v s.n (flipSet s.n w)) x ≤ 3 ∧
      5 ≤ G.deg (pick v s.n w) x := by
  simp only [State.unionAsk,Bool.and_eq_true,decide_eq_true_eq,h.eps] at a
  obtain ⟨⟨⟨n,sub,sz⟩,pin⟩,low⟩ := a
  have c : G.core (pick v s.n b) := by
    refine ⟨card_pos.mp (by rw [pick_card h.inj];exact n),?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,l⟩ := mem_ix.mp hi
    rw [h.deg_pick i j b]
    exact of_decide_eq_true (checkAll_spec pin j l)
  have incl : (pick v s.n w)ᶜ ⊆ (pick v s.n b)ᶜ :=
    fun x hx => mem_compl.mpr (fun k => mem_compl.mp hx (pick_mono v sub k))
  have ne : (pick v s.n w)ᶜ.Nonempty := by
    have := r.ord
    have := card_add_card_compl (pick v s.n w)
    have := pick_card h.inj w
    exact card_pos.mp (by omega)
  obtain ⟨x,hx,d⟩ := G.outside r.bad c _ incl ne
  have many : 5 ≤ G.deg (pick v s.n w) x := by
    have := G.splitDeg r.reg (pick v s.n w) x
    omega
  have u : pick v s.n (flipSet s.n w) = marks v s.n \ pick v s.n w := by
    refine pick_ext (pick_sub ..) sdiff_subset ?_
    intro i hi
    have y : v i ∈ marks v s.n := mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
    simp [h.mem_pick G hi,y,flipSet,full,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hi]
  have out : x ∉ marks v s.n := by
    intro a
    have t : x ∈ pick v s.n (flipSet s.n w) := by
      rw [u];exact mem_sdiff.mpr ⟨a,mem_compl.mp hx⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp t
    obtain ⟨j,l⟩ := mem_ix.mp hi
    have k : pop s.n (s.ad i &&& w) ≤ 4 := of_decide_eq_true (checkAll_spec low j l)
    rw [h.deg_pick i j w] at many
    omega
  have side : ∃ z, x ∈ L z := by
    by_cases q : x ∈ L false
    · exact ⟨false,q⟩
    refine ⟨!false,?_⟩
    rw [← h.parts false]
    simp [q,out]
  obtain ⟨z,i⟩ := side
  refine ⟨z,x,i,le_trans (G.monoDeg ?_ x) d,many⟩
  rw [u]
  intro y hy
  rcases mem_union.mp hy with l|l
  · exact mem_compl.mpr (fun k => disjoint_left.mp (h.sep z) l (pick_sub v s.n w k))
  exact mem_compl.mpr (mem_sdiff.mp l).2

theorem Model.demand (h : Model G s v L m D e) (r : Range G p m D e)
    {k : ℤ} (lim : k ≤ m) {hint : Hint} {req : Request}
    (pass : inspect p s k hint = some req) :
    ∃ z b, req.side z = some b ∧ ∃ x ∈ L z, G.deg (L z ∪ pick v s.n b) x ≤ 3 ∧
      (req.need = 0 ∨ 5 ≤ G.deg (pick v s.n req.need) x) := by
  have plain (req : Request) (empty : req.need = 0) (z : Bool) (b : ℕ)
      (en : req.side z = some b) (wit : ∃ x ∈ L z, G.deg (L z ∪ pick v s.n b) x ≤ 3) :
      ∃ z b, req.side z = some b ∧ ∃ x ∈ L z, G.deg (L z ∪ pick v s.n b) x ≤ 3 ∧
        (req.need = 0 ∨ 5 ≤ G.deg (pick v s.n req.need) x) := by
    obtain ⟨x,hx,u⟩ := wit
    exact ⟨z,b,en,x,hx,u,.inl empty⟩
  have noneed (z : Bool) (b : ℕ) : (Request.only z b).need = 0 := by cases z <;> rfl
  have only (z : Bool) (b : ℕ) : (Request.only z b).side z = some b := by
    cases z <;> rfl
  cases hint with
  | join b w =>
    simp only [inspect] at pass
    split at pass
    next t =>
      cases pass
      obtain ⟨z,x,hx,d,c⟩ := h.unite r lim t
      exact ⟨z,flipSet s.n w,by cases z <;> rfl,x,hx,d,.inr c⟩
    contradiction
  | price z b =>
    simp only [inspect] at pass
    split at pass
    next t => exact (h.noPrice r t).elim
    contradiction
  | cap z b =>
    simp only [inspect] at pass
    split at pass
    next t => exact (h.noCap r lim t).elim
    contradiction
  | small b =>
    simp only [inspect] at pass
    split at pass
    next t => exact (h.noSmall r lim t).elim
    contradiction
  | dense b =>
    simp only [inspect] at pass
    split at pass
    next t => exact (h.noDense r lim t).elim
    contradiction
  | rest z =>
    simp only [inspect] at pass
    split at pass
    next t =>
      cases pass
      have n := h.present r lim t
      have nil : pick v s.n 0 = ∅ := by simp [pick,ix]
      rw [nil,union_empty] at n
      refine plain _ (noneed z 0) z 0 (only z 0) ?_
      rw [nil,union_empty]
      exact h.sparse z (L z) Subset.rfl n
    contradiction
  | one z b w =>
    simp only [inspect] at pass
    split at pass
    next t =>
      cases pass
      obtain ⟨sub,ne,pin,force⟩ := t
      refine plain _ (noneed z w) z w (only z w) (G.p10Block (h.present r lim ne) ?_ (h.pin pin))
      exact G.sparseMono (h.force r lim force) (union_subset_union (Subset.refl _) (pick_mono v sub))
    contradiction
  | both b =>
    simp only [inspect,Bool.and_eq_true] at pass
    split at pass
    next t =>
      cases pass
      obtain ⟨⟨⟨ne,nf⟩,pin⟩,op⟩ := t
      rcases G.degenerateOr r.bad (L false ∪ pick v s.n b) with d|d
      · exact plain _ rfl false b rfl (G.p10Block (h.present r lim ne) d (h.pin pin))
      rw [h.compl] at d
      exact plain _ rfl true _ rfl (G.p10Block (h.present r lim nf) d (h.pin op))
    contradiction

end BL.Mask
