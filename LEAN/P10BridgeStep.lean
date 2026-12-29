import P10BridgeRows
open Finset BanLinial.Reflection.H97
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)
variable {g : Tables V} {L : Bool → Finset V} {m D e : ℕ}

theorem p10TransferEx (r : G.P10RangeData m D e) (t : G.Encodes g L m D e)
    {z : Bool} {x : V} (hx : x ∈ L z) (w : Bool)
    {S : Finset V} (i : S ⊆ insert x g.xs.toFinset) :
    2*(takeAt x g ⟨z,G.deg (L z) x,G.mask x g.xs.toFinset⟩).ex w S =
    G.excess D e (moved L z x w ∪ S) := by
  have j := eraseSub i
  have a := t.ex w _ j
  have q := G.countMask x j
  have d := G.degUnion (Disjoint.mono_right j (t.sep w)) x
  by_cases wz : w = z
  · subst w
    simp only [takeAt, moved, if_true]
    by_cases v : x ∈ S
    · have eq : (L z).erase x ∪ S = L z ∪ S.erase x := by
        ext u
        by_cases e : u = x
        · subst u; simp [v,hx]
        simp [e]
      rw [if_pos v,eq]
      exact a
    rw [if_neg v]
    rw [erase_eq_of_not_mem v] at a q d ⊢
    have eq : (L z).erase x ∪ S = (L z ∪ S).erase x := by
      ext u
      by_cases e : u = x
      · subst u; simp [v]
      simp [e]
    rw [eq]
    have b := G.eraseTotal _ x (mem_union_left S hx)
    have c := card_erase_of_mem (mem_union_left S hx)
    have p := card_pos.mpr (show (L z ∪ S).Nonempty from ⟨x,mem_union_left _ hx⟩)
    unfold excess at a ⊢
    omega
  have o : w = !z := by cases w <;> cases z <;> simp at wz ⊢
  simp only [takeAt, moved, if_neg wz]
  by_cases v : x ∈ S
  · rw [if_pos v]
    have eq : L w ∪ S = insert x (L w ∪ S.erase x) := by
      ext u
      by_cases e : u = x
      · subst u; simp [v]
      simp [e]
    rw [eq]
    have notin : x ∉ L w ∪ S.erase x := by
      rw [o,← t.parts]
      simp [hx]
    have b := G.insertTotal _ x notin
    have c := card_insert_of_not_mem notin
    have p := G.p10SplitRow r t z x
    rw [← o] at p
    unfold excess at a ⊢
    omega
  rw [if_neg v]
  rwa [erase_eq_of_not_mem v] at a ⊢


theorem p10TransferContact (r : G.P10RangeData m D e) (t : G.Encodes g L m D e)
    {z : Bool} {x : V} (hx : x ∈ L z) (w : Bool)
    {y : V} (hy : y ∈ insert x g.xs.toFinset) :
    (takeAt x g ⟨z,G.deg (L z) x,G.mask x g.xs.toFinset⟩).contact w y =
      G.deg (moved L z x w) y := by
  simp only [takeAt,moved]
  by_cases yx : y = x
  · subst y
    rw [if_pos rfl]
    by_cases wz : w = z
    · subst w
      have a := sum_erase_add (L z) (G.adj x) hx
      rw [G.loop,add_zero] at a
      simp only [if_true,deg,a]
    have o : w = !z := by cases w <;> cases z <;> simp at wz ⊢
    rw [if_neg wz,if_neg wz,o]
    have := G.p10SplitRow r t z x
    omega
  rw [if_neg yx]
  have i := (mem_insert.mp hy).resolve_left yx
  rw [t.contact w y i]
  by_cases wz : w = z
  · subst w
    have a := sum_erase_add (L z) (G.adj y) hx
    rw [G.sym y x] at a
    have := G.simple x y
    simp only [mask,mem_filter,i,true_and,if_true,deg]
    split <;> omega
  simp [wz]

theorem p10Transfer (r : G.P10RangeData m D e) (t : G.Encodes g L m D e)
    {z : Bool} {x : V} (hx : x ∈ L z) :
    G.Encodes (takeAt x g ⟨z,G.deg (L z) x,G.mask x g.xs.toFinset⟩)
      (moved L z x) m D e := by
  have notin : x ∉ L (!z) := by rw [← t.parts]; simp [hx]
  refine ⟨?_,?_,t.eps,?_,?_,?_,?_⟩
  · intro w
    simp only [takeAt,List.toFinset_cons,moved]
    by_cases wz : w = z
    · subst w
      have eq : (L z).erase x ∪ insert x g.xs.toFinset = L z ∪ g.xs.toFinset := by
        ext u
        by_cases e : u = x
        · subst u; simp [hx]
        simp [e]
      simp [eq,t.parts]
    have o : (!w) = z := by cases w <;> cases z <;> simp at wz ⊢
    rw [if_neg wz,if_pos o]
    have eq : L w ∪ insert x g.xs.toFinset = insert x (L w ∪ g.xs.toFinset) := by
      ext; simp [or_comm,or_left_comm]
    rw [eq,compl_insert,t.parts,o]
  · intro w
    simp only [takeAt,List.toFinset_cons,moved]
    apply disjoint_left.mpr
    intro y hy k
    rcases mem_insert.mp k with h | h
    · subst y
      split at hy
      · exact not_mem_erase _ _ hy
      next a =>
        have o : w = !z := by cases w <;> cases z <;> simp at a ⊢
        exact notin (o ▸ hy)
    split at hy
    · exact disjoint_left.mp (t.sep _) (mem_erase.mp hy).2 h
    exact disjoint_left.mp (t.sep _) hy h
  · intro w
    simp only [takeAt,moved,t.sizes]
    by_cases wz : w = z
    · subst w
      simp only [if_true,card_erase_of_mem hx]
      have := card_pos.mpr (show (L z).Nonempty from ⟨x,hx⟩)
      omega
    simp [wz]
  · intro w y i
    exact G.p10TransferContact r t hx w (by simpa [takeAt] using i)
  · intro S i
    exact G.transferEdges t (by simpa [takeAt] using i)
  intro w S i
  exact G.p10TransferEx r t hx w (by simpa [takeAt] using i)
omit [Fintype V] in
theorem p10MoveNormalized (x : V) {k : ℤ} {req : Demand V} (hg : Normalized g)
    {z : Bool} {d : ℤ} {Q : Finset V} (hw : P10Witness k g req z d Q) :
    Normalized (takeAt x g ⟨z,d,Q⟩) := by
  refine ⟨hg.parity, ?_, ?_, ?_⟩
  · intro j
    have := hg.side j
    simp only [takeAt]
    split <;> omega
  · intro j
    have := hg.deficit j
    have := hw.low
    simp only [takeAt]
    split <;> omega
  · intro j
    by_cases h : j = z
    · simp [takeAt, h, hg.empty]
      omega
    · simp [takeAt, h, hg.empty]


omit [Fintype V] in
theorem p10MoveDegenerate (d : ∀ z, G.degenerate 3 (L z)) (z : Bool) (x : V) :
    ∀ w, G.degenerate 3 (moved L z x w) := by
  intro w T j
  apply d w T
  apply j.trans
  unfold moved
  split
  next eq => subst w; exact erase_subset _ _
  exact Subset.rfl

theorem p10Covered (r : G.P10RangeData m D e) (t : G.Encodes g L m D e)
    (hg : Normalized g) (d : ∀ z, G.degenerate 3 (L z))
    {k : ℤ} (bound : k ≤ m) {req : Demand V} (answer : G.Answer g L req) :
    ∃ (z : Bool) (h : ℤ) (Q : Finset V), P10Witness k g req z h Q ∧
      (∀ i ∈ g.xs.toFinset, (m : ℤ) ≤ g.contact z i + g.a z → i ∈ Q) ∧
      g.a z + 1 + h ≤ m ∧ g.a (!z) + (8-h-Q.card) ≤ m ∧
      ∃ x ∉ g.xs.toFinset, G.Live m D e (takeAt x g ⟨z,h,Q⟩) := by
  obtain ⟨z,hz,i,x,hx,low⟩ := answer
  have hw := G.p10RealWitness r t hg bound hx req hz i low
  have new := G.p10Transfer r t hx
  refine ⟨z,G.deg (L z) x,G.mask x g.xs.toFinset,hw,
    fun _ hi => G.p10ContactFull t hx hi,?_,?_,x,
    fun u => disjoint_left.mp (t.sep z) hx u,p10MoveNormalized x hg hw,_,new,
    G.p10MoveDegenerate d z x⟩
  · have c := G.degreeBound (L z) x hx
    rw [t.sizes]
    omega
  have c := G.p10SplitRow r t z x
  have a := G.maskCard (L (!z)) x
  have b := card_le_card (show G.mask x (L (!z)) ⊆ L (!z) from filter_subset _ _)
  rw [t.sizes]
  omega

end BL.Graph

