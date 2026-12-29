import Bridge
open Finset BanLinial.Reflection.H97
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)

def takeAt (v : V) (g : Tables V) (r : Row V) : Tables V :=

  let u := 8 - r.d - (r.mask.card : ℤ)
  { xs := v :: g.xs
    ε := g.ε
    a := fun z => if z = r.z then g.a z + 1 else g.a z
    f := fun z => if z = r.z then g.f z + r.d - 3 else g.f z
    contact := fun z i =>
      if i = v then (if z = r.z then r.d else u)
      else if z = r.z ∧ i ∈ r.mask then g.contact z i - 1 else g.contact z i
    edges := fun S =>
      let T := S.erase v
      g.edges T + if v ∈ S then ((T ∩ r.mask).card : ℤ) else 0
    ex := fun z S =>
      let T := S.erase v
      let q := ((T ∩ r.mask).card : ℤ)
      let e := g.ex z T
      if z = r.z then (if v ∈ S then e else e + 3 - r.d - q)
      else (if v ∈ S then e + u + q - 3 else e) }


theorem take_eq (g : Tables Nat) (r : Row Nat) :
    BanLinial.Reflection.H97.take g r = takeAt g.xs.length g r := rfl

def moved (L : Bool → Finset V) (z : Bool) (x : V) (w : Bool) :=
  if w = z then (L z).erase x else L w

variable {g : Tables V} {L : Bool → Finset V} {m D e : ℕ}

omit [Fintype V] in
theorem eraseSub {S C : Finset V} {x : V} (i : S ⊆ insert x C) : S.erase x ⊆ C := by
  intro y hy
  exact (mem_insert.mp (i (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1

theorem transferEdges (t : G.Encodes g L m D e)
    {z : Bool} {x : V} {S : Finset V} (i : S ⊆ insert x g.xs.toFinset) :
    2*(takeAt x g ⟨z,G.deg (L z) x,G.mask x g.xs.toFinset⟩).edges S = G.total S := by
  have j := eraseSub i
  have a := t.edges _ j
  simp only [takeAt]
  split
  next v =>
    have b := G.eraseTotal S x v
    have d := sum_erase_add S (G.adj x) v
    rw [G.loop,add_zero] at d
    have q := G.countMask x j
    unfold deg at q b
    omega
  next v =>
    rw [erase_eq_of_not_mem v] at a ⊢
    omega

theorem transferEx (r : G.RangeData m D e) (t : G.Encodes g L m D e)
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
    have p := G.splitRow r t z x
    rw [← o] at p
    unfold excess at a ⊢
    omega
  rw [if_neg v]
  rwa [erase_eq_of_not_mem v] at a ⊢


theorem transferContact (r : G.RangeData m D e) (t : G.Encodes g L m D e)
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
    have := G.splitRow r t z x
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

theorem transfer (r : G.RangeData m D e) (t : G.Encodes g L m D e)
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
    exact G.transferContact r t hx w (by simpa [takeAt] using i)
  · intro S i
    exact G.transferEdges t (by simpa [takeAt] using i)
  intro w S i
  exact G.transferEx r t hx w (by simpa [takeAt] using i)
omit [Fintype V] in
theorem moveNormalized (x : V) {req : Demand V} (hg : Normalized g)
    {z : Bool} {d : ℤ} {Q : Finset V} (hw : Witness g req z d Q) :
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


theorem covered (r : G.RangeData m D e) (t : G.Encodes g L m D e)
    (large : ∀ z, 4 ≤ (L z).card) (hg : Normalized g)
    (req : Demand V) (z : Bool) (onSide : req.enabled z = true)
    (inside : req.blocked z ⊆ g.xs.toFinset)
    (low : ∃ x ∈ L z, G.deg (L z ∪ req.blocked z) x ≤ 3) :
    ∃ x ∈ L z, ∃ row ∈ options g req,
      Normalized (takeAt x g row) ∧ G.Encodes (takeAt x g row) (moved L z x) m D e := by
  obtain ⟨x,hx,v⟩ := low
  have hw := G.realWitness r t large hx req onSide inside v
  exact ⟨x,hx,_,options_complete hg hw,moveNormalized x hg hw,G.transfer r t hx⟩
end BL.Graph
