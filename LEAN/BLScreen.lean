import BLBounds
import P10BridgeScreen
open Finset
namespace BL.Mask
open BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] {G : BL.Graph V}
variable {v : ℕ → V} {s : State} {L : Bool → Finset V} {m D e : ℕ} {p : Limits}

theorem Model.estimate (h : Model G s v L m D e) (r : Range G p m D e) (z : Bool) :
    s.estimate p z ≤ m := by
  have large (j : ℕ) (hj : j ≤ s.n) : s.maxC z j ≤ (L z).card := by
    induction j with
    | zero => simp [State.maxC]
    | succ j ih =>
      rw [State.maxC,h.contact _ _ hj,← G.maskCard]
      exact max_le (ih (by omega)) (Int.ofNat_le.mpr (card_le_card (filter_subset _ _)))
  have cap := large _ le_rfl
  have sub : marks v s.n ⊆ (L z)ᶜ := fun x hx =>
    mem_compl.mpr (fun j => disjoint_left.mp (h.sep z) j hx)
  have contacts : (∑ i ∈ marks v s.n, G.deg (L z) i) ≤ G.cut (L z) := by
    rw [G.cutSymm,cut,compl_compl]
    exact sum_le_sum_of_subset_of_nonneg sub (by intros;omega)
  have c := h.cross_pick z (full s.n)
  rw [pick_full] at c
  have f := h.deficit z
  have := G.balance r.reg (L z)
  have := r.de
  unfold excess at f
  rw [State.estimate,h.sizes,h.eps]
  omega

theorem Model.floor (h : Model G s v L m D e) (r : Range G p m D e) :
    s.floorAt p ≤ m := max_le r.lo (max_le (h.estimate r false) (h.estimate r true))

theorem checkAll_spec {b n i : ℕ} {f : ℕ → Bool} (k : checkAll b f n = true)
    (hi : i < n) (a : b.testBit i = true) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkAll,Bool.and_eq_true] at k
    by_cases q : i = n
    · subst n
      simpa [a] using k.1
    exact ih k.2 (by omega)

theorem Model.pin (h : Model G s v L m D e) {z : Bool} {b : ℕ} (a : s.pin z b = true) :
    ∀ x ∈ pick v s.n b, 4 ≤ G.deg (L z ∪ pick v s.n b) x := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,l⟩ := mem_ix.mp hi
  have g : 4 ≤ s.c z i + (pop s.n (s.ad i &&& b) : ℤ) :=
    of_decide_eq_true (checkAll_spec a j l)
  rw [h.contact z _ j] at g
  rw [G.degUnion (Disjoint.mono_right (pick_sub ..) (h.sep z)),h.deg_pick i j b]
  omega

theorem Model.present (h : Model G s v L m D e) (r : Range G p m D e)
    {k : ℤ} (lim : k ≤ m) {z : Bool} {b : ℕ} (a : s.present k z b = true) :
    (L z ∪ pick v s.n b).Nonempty := by
  simp only [State.present,decide_eq_true_eq,h.sizes] at a
  rcases a with sm|f|w
  · exact (card_pos.mp (show 0 < (L z).card by omega)).mono subset_union_left
  · by_contra v
    have e0 : L z = ∅ := not_nonempty_iff_eq_empty.mp (fun h => v (h.mono subset_union_left))
    have l := h.deficit z
    simp only [e0,excess,total,sum_empty,card_empty] at l
    have := r.parity
    omega
  rw [← pick_card h.inj] at w
  exact (card_pos.mp w).mono subset_union_right

theorem Model.compl (h : Model G s v L m D e) (z : Bool) (b : ℕ) :
    (L z ∪ pick v s.n b)ᶜ = L (!z) ∪ pick v s.n (flipSet s.n b) := by
  have u : pick v s.n (flipSet s.n b) = marks v s.n \ pick v s.n b := by
    refine pick_ext (pick_sub ..) sdiff_subset ?_
    intro i hi
    have y : v i ∈ marks v s.n := mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
    simp [h.mem_pick G hi,y,flipSet,full,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hi]
  rw [u,← h.parts]
  ext x
  have sub : x ∈ pick v s.n b → x ∈ marks v s.n := fun a => pick_sub v s.n b a
  have sep : x ∈ L z → x ∉ marks v s.n := fun a c => disjoint_left.mp (h.sep z) a c
  simp only [mem_compl,mem_union,mem_sdiff]
  tauto

theorem Model.shift (h : Model G s v L m D e) (z : Bool) (b : ℕ) :
    s.shift z b = ((L z ∪ pick v s.n b).card : ℤ) - m := by
  rw [State.shift,h.sizes,card_union_of_disjoint (Disjoint.mono_right (pick_sub ..) (h.sep z)),
    pick_card h.inj]
  omega

theorem Model.force (h : Model G s v L m D e) (r : Range G p m D e)
    {k : ℤ} (lim : k ≤ m) {z : Bool} {b : ℕ} (a : s.force p k z b = true) :
    G.degenerate 3 (L z ∪ pick v s.n b) := by
  obtain ⟨M,mx,mc,df⟩ := r.mid
  have x := h.excess_pick z b
  have y := h.excess_pick (!z) (flipSet s.n b)
  rw [← h.compl z b] at y
  have t := h.shift z b
  simp only [State.force,decide_eq_true_eq,h.eps] at a
  let X := L z ∪ pick v s.n b
  rcases G.degenerateOr r.bad X with d|d
  · exact d
  exfalso
  have c := card_add_card_compl X
  have i := G.balance r.reg X
  have j := G.balance r.reg Xᶜ
  rw [← G.cutSymm] at j
  have n := r.ord
  have par := r.parity
  have de := r.de
  unfold excess at x y
  rcases a with a|a|a
  · have := G.propagate mx d (by dsimp [X] at *;omega)
    dsimp [X] at *;omega
  · have := G.propagate mx d (by dsimp [X] at *;omega)
    dsimp [X] at *;omega
  by_cases out : 3 ≤ Xᶜ.card
  · have := G.sparse d out
    have := p10FixNonneg (k+e-s.shift z b)
    dsimp [X] at *;omega
  have := G.p10Tiny (S:=Xᶜ) (k:=k+e-s.shift z b) (by omega) (by dsimp [X] at *;omega)
  dsimp [X] at *;omega

theorem Model.noCap (h : Model G s v L m D e) (r : Range G p m D e)
    {k : ℤ} (lim : k ≤ m) {z : Bool} {b : ℕ} (a : s.tooMany p k z b = true) : False := by
  simp only [State.tooMany,decide_eq_true_eq,h.eps,h.shift] at a
  have := h.excess_pick z b
  have := r.capBound lim (L z ∪ pick v s.n b)
  omega

theorem Model.noSmall (h : Model G s v L m D e) (r : Range G p m D e)
    {k : ℤ} (lim : k ≤ m) {b : ℕ} (a : s.small k b = true) : False := by
  simp only [State.small,decide_eq_true_eq,h.eps,← pick_card h.inj] at a
  have := h.total_pick b
  have := r.smallBound lim a.1
  omega

theorem Model.noDense (h : Model G s v L m D e) (r : Range G p m D e)
    {k : ℤ} (lim : k ≤ m) {b : ℕ} (a : s.dense k b = true) : False := by
  simp only [State.dense,Bool.and_eq_true,decide_eq_true_eq,h.eps] at a
  have n := pick_card h.inj b
  have c : G.core (pick v s.n b) := by
    refine ⟨card_pos.mp (by omega),?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,l⟩ := mem_ix.mp hi
    rw [h.deg_pick i j b]
    exact of_decide_eq_true (checkAll_spec a.2 j l)
  have := h.total_pick b
  have := r.ord
  have := G.coreMassEdges r.reg r.bad c (by omega)
  omega

end BL.Mask
