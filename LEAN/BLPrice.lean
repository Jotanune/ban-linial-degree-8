import BLScreen
open Finset
namespace BL.Mask
open BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] {G : BL.Graph V}
variable {v : ℕ → V} {s : State} {L : Bool → Finset V} {m D e : ℕ} {p : Limits}


theorem low_spec {z : Bool} {b d j i : ℕ} (a : s.lowMark z b d j = some i) :
    i < j ∧ b.testBit i = true ∧ s.c z i + (pop s.n (s.ad i &&& b) : ℤ) ≤ d := by
  induction j with
  | zero => contradiction
  | succ j ih =>
    rw [State.lowMark] at a
    split at a
    next t =>
      cases a
      simp only [Bool.and_eq_true,decide_eq_true_eq] at t
      exact ⟨Nat.lt_succ_self _,t⟩
    exact ⟨Nat.lt_succ_of_lt (ih a).1,(ih a).2⟩

theorem Model.peel (h : Model G s v L m D e) {z : Bool} {d b fuel : ℕ}
    (l : 3 ≤ d) (t : s.peel z d fuel b = true) :
    G.degenerate d (L z ∪ pick v s.n b) := by
  have empty : G.degenerate d (L z ∪ pick v s.n 0) := by
    have e : pick v s.n 0 = ∅ := by simp [pick,ix]
    rw [e,union_empty]
    intro T a ne
    obtain ⟨x,hx,w⟩ := h.sparse z T a ne
    exact ⟨x,hx,w.trans l⟩
  induction fuel generalizing b with
  | zero =>
    simp only [State.peel,beq_iff_eq] at t
    exact t.symm ▸ empty
  | succ n ih =>
    rw [State.peel] at t
    split at t
    next e => exact e.symm ▸ empty
    split at t
    · contradiction
    next i t0 =>
      obtain ⟨hi,q,g⟩ := low_spec t0
      intro T a ne
      by_cases it : v i ∈ T
      · refine ⟨v i,it,le_trans (G.monoDeg a _) ?_⟩
        have u := Disjoint.mono_right (pick_sub v s.n b) (h.sep z)
        rw [G.degUnion u,h.deg_pick i hi b]
        rw [h.contact z _ hi] at g
        omega
      apply ih t T _ ne
      rw [h.pick_diff]
      intro x hx
      rcases mem_union.mp (a hx) with u|u
      · exact mem_union_left _ u
      apply mem_union_right
      refine mem_sdiff.mpr ⟨u,?_⟩
      intro v0
      obtain ⟨j,hj,rfl⟩ := mem_image.mp v0
      have := (mem_ix.mp hj).2
      simp only [Nat.testBit_two_pow,decide_eq_true_eq] at this
      exact it (this ▸ hx)

theorem Range.fourPrice (r : Range G p m D e) {A : Finset V}
    (d : G.degenerate 4 A) (a : m+p.rank ≤ A.card) :
    2*(m+6+D+p.rank) ≤ G.cut A := by
  rcases G.degenerateOr r.bad A with q|q
  · obtain ⟨M,mx,mc,df⟩ := r.mid
    have := G.propagate mx q (by omega)
    have := G.balance r.reg A
    omega
  exact r.price _ ⟨d,G.weakenDeg q⟩

theorem Model.noPrice (h : Model G s v L m D e) (r : Range G p m D e)
    {z : Bool} {b : ℕ} (t : s.tooCheap p z b = true) : False := by
  simp only [State.tooCheap,Bool.and_eq_true,decide_eq_true_eq,h.eps,h.shift] at t
  have u := r.fourPrice (h.peel (by decide : 3 ≤ 4) t.2) (by omega)
  have f := h.excess_pick z b
  have := G.balance r.reg (L z ∪ pick v s.n b)
  unfold excess at f
  omega

theorem Model.pricedErase (h : Model G s v L m D e) (r : Range G p m D e)
    {k : ℤ} (lim : k ≤ m) {z : Bool} {b : ℕ} (a : s.usable p k z b = true)
    {x : V} (hx : x ∈ L z) :
    2*(m+6+D+p.rank) ≤ G.cut ((L z ∪ pick v s.n b).erase x) := by
  let A := L z ∪ pick v s.n b
  have shift : s.shift z b = (A.card:ℤ)-m := h.shift z b
  have er : (A.erase x).card+1 = A.card := card_erase_add_one (mem_union_left _ hx)
  have f (u : s.peel z 4 s.n b = true) : G.degenerate 4 (A.erase x) :=
    fun T i => h.peel (by decide : 3 ≤ 4) u T (i.trans (erase_subset _ _))
  simp only [State.usable,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,h.eps] at a
  change 2*(m+6+D+p.rank) ≤ G.cut (A.erase x)
  rcases a with ⟨u,l⟩|⟨u,l⟩
  · exact r.fourPrice (f u) (by omega)
  have B : G.degenerate 3 Aᶜ := by
    unfold A
    rw [h.compl]
    rcases l with l|l
    · exact h.peel (by decide : 3 ≤ 3) l
    exact h.force r lim l
  have g : G.degenerate 4 (A.erase x)ᶜ := by
    rw [compl_erase]
    exact G.insertSparse B x
  rcases u with u|u
  · exact r.price _ ⟨f u,g⟩
  have := card_add_card_compl (A.erase x)
  have := r.ord
  rw [G.cutSymm]
  exact r.fourPrice g (by omega)


end BL.Mask
