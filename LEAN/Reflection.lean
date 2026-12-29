import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Dedup

namespace BanLinial.Reflection

/-- An interrupted local exploration returns none. Only some [] is a closed leaf. -/
def closed {σ : Type} (step : σ → Option (List σ)) : Nat → σ → Bool
  | 0, _ => false
  | k+1, s => match step s with
    | none => false
    | some children => children.all (closed step k)

/-- Each realized node with a completed expansion must have a realized child.
The induction never uses an assertion about an unfinished expansion. -/
theorem closed_sound {σ : Type} (step : σ → Option (List σ)) (realized : σ → Prop)
    (covers : ∀ s cs, step s = some cs → realized s → ∃ t ∈ cs, realized t)
    (fuel : Nat) (s : σ) (h : closed step fuel s = true) : ¬ realized s := by
  induction fuel generalizing s with
  | zero => simp [closed] at h
  | succ k ih =>
    cases hs : step s with
    | none => simp [closed, hs] at h
    | some cs =>
      simp only [closed, hs, List.all_eq_true] at h
      intro hr
      obtain ⟨t, ht, hr'⟩ := covers s cs hs hr
      exact ih t (h t ht) hr'

#print axioms closed_sound

namespace H97
open Finset
variable {α : Type} [DecidableEq α]

/-- One step per marked position. The two branches read the entries with and
without the bit. A repeated entry is harmless by idempotence. -/
def upper (f : Finset α → ℤ) : List α → Finset α → ℤ
  | [], W => f W
  | x :: xs, W => min (upper f xs W) (upper f xs (insert x W))

def lower (f : Finset α → ℤ) : List α → Finset α → ℤ
  | [], W => f W
  | x :: xs, W => max (lower f xs W) (lower f xs (W.erase x))

theorem upper_spec (f : Finset α → ℤ) (xs : List α) (W : Finset α) (m : ℤ) :
    m ≤ upper f xs W ↔ ∀ S, W ⊆ S → S ⊆ W ∪ xs.toFinset → m ≤ f S := by
  induction xs generalizing W with
  | nil =>
    simp only [upper, List.toFinset_nil, union_empty]
    exact ⟨fun h S h₁ h₂ => (Subset.antisymm h₁ h₂) ▸ h,
      fun h => h W (Subset.refl _) (Subset.refl _)⟩
  | cons x xs ih =>
    rw [upper, le_min_iff, ih, ih, List.toFinset_cons, union_insert, insert_union]
    constructor
    · rintro ⟨h, k⟩ S h₁ h₂
      by_cases hx : x ∈ S
      · exact k S (insert_subset_iff.mpr ⟨hx, h₁⟩) h₂
      · apply h S h₁
        intro y hy
        exact (mem_insert.mp (h₂ hy)).resolve_left (fun e => hx (e ▸ hy))
    · intro h
      exact ⟨fun S h₁ h₂ => h S h₁ (Subset.trans h₂ (subset_insert _ _)),
        fun S h₁ h₂ => h S (Subset.trans (subset_insert _ _) h₁) h₂⟩

theorem lower_spec (f : Finset α → ℤ) (xs : List α) (W : Finset α) (m : ℤ) :
    lower f xs W ≤ m ↔ ∀ S, S ⊆ W → W ⊆ S ∪ xs.toFinset → f S ≤ m := by
  induction xs generalizing W with
  | nil =>
    simp only [lower, List.toFinset_nil, union_empty]
    exact ⟨fun h S h₁ h₂ => (Subset.antisymm h₂ h₁) ▸ h,
      fun h => h W (Subset.refl _) (Subset.refl _)⟩
  | cons x xs ih =>
    simp only [lower, max_le_iff, ih, List.toFinset_cons, union_insert]
    constructor
    · rintro ⟨h, k⟩ S h₁ h₂
      by_cases hx : x ∈ S
      · apply h S h₁
        intro y hy
        rcases mem_insert.mp (h₂ hy) with rfl | h'
        · exact mem_union.mpr (.inl hx)
        · exact h'
      · apply k S
        · intro y hy
          exact mem_erase.mpr ⟨fun e => hx (e ▸ hy), h₁ hy⟩
        · intro y hy
          obtain ⟨hn, hw⟩ := mem_erase.mp hy
          exact (mem_insert.mp (h₂ hw)).resolve_left hn
    · intro h
      refine ⟨fun S h₁ h₂ => h S h₁ (Subset.trans h₂ (subset_insert _ _)), ?_⟩
      intro S h₁ h₂
      apply h S (Subset.trans h₁ (erase_subset _ _))
      intro y hy
      by_cases e : y = x
      · exact mem_insert.mpr (.inl e)
      · exact mem_insert.mpr (.inr (h₂ (mem_erase.mpr ⟨e, hy⟩)))

/-- The three comparisons in profile97.cpp, Test::candidate. Here d is the
degree into the current remainder and u the degree into the opposite one. -/
def candidate (xs : List α) (Q : Finset α) (d u : ℤ)
    (A B D : Finset α → ℤ) : Bool :=
  decide (∀ W ∈ Q.powerset, (W.card : ℤ) ≤ upper A xs W ∧
    (W.card : ℤ) + u ≤ upper B xs W ∧
    lower D xs (W ∪ (xs.toFinset \ Q)) ≤ (W.card : ℤ) + d)

/-- The mask tests are equivalent to checking every subset of marked vertices
in the original inequalities, even when the witness mask is empty. -/
theorem candidate_spec (xs : List α) (Q : Finset α) (d u : ℤ)
    (A B D : Finset α → ℤ) (hq : Q ⊆ xs.toFinset) :
    candidate xs Q d u A B D = true ↔
      ∀ S ⊆ xs.toFinset, ((S ∩ Q).card : ℤ) ≤ A S ∧
        ((S ∩ Q).card : ℤ) + u ≤ B S ∧ D S ≤ ((S ∩ Q).card : ℤ) + d := by
  simp only [candidate, decide_eq_true_eq, mem_powerset, upper_spec, lower_spec]
  constructor
  · intro h S hs
    obtain ⟨ha, hb, hd⟩ := h (S ∩ Q) inter_subset_right
    have hu : S ⊆ S ∩ Q ∪ (xs.toFinset \ Q) := by
      intro y hy
      by_cases e : y ∈ Q
      · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hy, e⟩))
      · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hs hy, e⟩))
    exact ⟨ha S inter_subset_left (Subset.trans hs subset_union_right),
      hb S inter_subset_left (Subset.trans hs subset_union_right),
      hd S hu (union_subset (Subset.trans inter_subset_left subset_union_left)
        (Subset.trans sdiff_subset subset_union_right))⟩
  · intro h W hw
    have hwc := Subset.trans hw hq
    have bound : ∀ S, W ⊆ S → S ⊆ W ∪ xs.toFinset →
        (W.card : ℤ) ≤ A S ∧ (W.card : ℤ) + u ≤ B S := by
      intro S h₁ h₂
      obtain ⟨ha, hb, _⟩ := h S (Subset.trans h₂ (union_subset hwc (Subset.refl _)))
      have hc := card_le_card (subset_inter h₁ hw)
      omega
    refine ⟨fun S h₁ h₂ => (bound S h₁ h₂).1, fun S h₁ h₂ => (bound S h₁ h₂).2, ?_⟩
    intro S h₁ _
    have hd := (h S (Subset.trans h₁ (union_subset hwc sdiff_subset))).2.2
    have hsub : S ∩ Q ⊆ W := by
      intro y hy
      obtain ⟨hs, he⟩ := mem_inter.mp hy
      exact (mem_union.mp (h₁ hs)).resolve_right (fun k => (mem_sdiff.mp k).2 he)
    have hc := card_le_card hsub
    omega

#print axioms candidate_spec

/-- At depth two the normalized surplus on sets of size m+t. -/
def surplus (ε t : ℤ) : ℤ :=
  max 0 (2*t-ε) - if -2 ≤ t ∧ t ≤ 2+ε then ε else 0

def small (ε n : ℤ) : ℤ := max 0 (2*(n-14+ε)-ε)

/-- Test for the actual three rows of H97. E and F denote the normalized
excesses on the witness side and the opposite side, respectively. -/
def test (xs : List α) (Q : Finset α) (ε a b d : ℤ)
    (edges E F : Finset α → ℤ) : Bool :=
  candidate xs Q d (8-d-Q.card)
    (fun S => if S.card < 2 then 10 else
      3*(S.card : ℤ)-3-edges S+small ε (S.card+1))
    (fun S => 3+surplus ε ((S.card : ℤ)+1-b)-F S)
    (fun S => 3+E S-surplus ε ((S.card : ℤ)-1-a))

theorem test_spec (xs : List α) (Q : Finset α) (ε a b d : ℤ)
    (edges E F : Finset α → ℤ) (hq : Q ⊆ xs.toFinset) :
    test xs Q ε a b d edges E F = true ↔
      ∀ S ⊆ xs.toFinset,
        (2 ≤ S.card → edges S + (S ∩ Q).card ≤ 3*(S.card : ℤ)-3+small ε (S.card+1)) ∧
        F S + (8-d-Q.card) + (S ∩ Q).card - 3 ≤ surplus ε ((S.card : ℤ)+1-b) ∧
        E S + 3 - d - (S ∩ Q).card ≤ surplus ε ((S.card : ℤ)-1-a) := by
  unfold test
  rw [candidate_spec _ _ _ _ _ _ _ hq]
  apply forall_congr'
  intro S
  apply forall_congr'
  intro _
  have hcard : (S ∩ Q).card ≤ S.card := card_le_card inter_subset_left
  split <;> omega

#print axioms test_spec

/-- Minimal data consumed by the row filter. The two sides are false and true.
Nothing here presupposes a labeling order or a symmetry reduction. -/
structure Tables (α : Type) where
  xs : List α
  ε : ℤ
  a : Bool → ℤ
  f : Bool → ℤ
  contact : Bool → α → ℤ
  edges : Finset α → ℤ
  ex : Bool → Finset α → ℤ

structure Demand (α : Type) where
  enabled : Bool → Bool
  blocked : Bool → Finset α

structure Row (α : Type) where
  z : Bool
  d : ℤ
  mask : Finset α

def masks : List α → List (Finset α)
  | [] => [∅]
  | x :: xs => masks xs ++ (masks xs).map (insert x)

theorem masks_spec (xs : List α) (Q : Finset α) :
    Q ∈ masks xs ↔ Q ⊆ xs.toFinset := by
  induction xs generalizing Q with
  | nil => simp [masks]
  | cons x xs ih =>
    simp only [masks, List.mem_append, List.mem_map, ih, List.toFinset_cons]
    constructor
    · rintro (h | ⟨W, hw, rfl⟩)
      · exact Subset.trans h (subset_insert _ _)
      · exact insert_subset_insert x hw
    · intro h
      by_cases hx : x ∈ Q
      · refine .inr ⟨Q.erase x, ?_, insert_erase hx⟩
        intro y hy
        obtain ⟨hn, hw⟩ := mem_erase.mp hy
        exact (mem_insert.mp (h hw)).resolve_left hn
      · left
        intro y hy
        exact (mem_insert.mp (h hy)).resolve_left (fun e => hx (e ▸ hy))

def keep (g : Tables α) (req : Demand α) (z : Bool) (d : ℤ) (Q : Finset α) : Bool :=
  req.enabled z &&
  decide (Q ≠ ∅ ∧ (∀ i ∈ Q, 0 < g.contact z i) ∧
    3-g.f z ≤ d ∧ d + (Q ∩ req.blocked z).card ≤ 3 ∧
    0 ≤ 8-d-Q.card ∧ 8-d-Q.card ≤ 3+g.f (!z)) &&
  test g.xs Q g.ε (g.a z) (g.a (!z)) d g.edges (g.ex z) (g.ex (!z))

/-- Enumerate both sides. A one-sided demand disables the other side.
The raw list can contain duplicates and makes no symmetry assumption. -/
def options (g : Tables α) (req : Demand α) : List (Row α) :=
  [false, true].flatMap fun z => ([2,3] : List ℤ).flatMap fun d =>
    ((masks g.xs).filter (keep g req z d)).map (fun Q => ⟨z,d,Q⟩)

structure Normalized (g : Tables α) : Prop where
  parity : 0 ≤ g.ε
  side : ∀ z, 1 ≤ g.a z
  deficit : ∀ z, g.f z ≤ 1
  empty : ∀ z, g.ex z ∅ = -g.f z

/-- Conditions stated before the transforms. In particular there is no
nonempty-mask condition and there are no explicit degree-loop bounds. -/
structure Witness (g : Tables α) (req : Demand α) (z : Bool) (d : ℤ) (Q : Finset α) : Prop where
  enabled : req.enabled z = true
  marked : Q ⊆ g.xs.toFinset
  capacity : ∀ i ∈ Q, 0 < g.contact z i
  low : d + (Q ∩ req.blocked z).card ≤ 3
  other : 0 ≤ 8-d-Q.card
  raw : ∀ S ⊆ g.xs.toFinset,
    (2 ≤ S.card → g.edges S + (S ∩ Q).card ≤ 3*(S.card : ℤ)-3+small g.ε (S.card+1)) ∧
    g.ex (!z) S + (8-d-Q.card) + (S ∩ Q).card - 3 ≤
      surplus g.ε ((S.card : ℤ)+1-g.a (!z)) ∧
    g.ex z S + 3 - d - (S ∩ Q).card ≤ surplus g.ε ((S.card : ℤ)-1-g.a z)

theorem surplus_nonpos {ε t : ℤ} (he : 0 ≤ ε) (ht : t ≤ 0) : surplus ε t ≤ 0 := by
  unfold surplus
  split <;> omega

/-- The empty subset already forces all bounds in the degree loop, including
the nonzero mask. The remaining subsets give the three transformed rows. -/
theorem options_complete {g : Tables α} {req : Demand α} (hg : Normalized g)
    {z : Bool} {d : ℤ} {Q : Finset α} (hw : Witness g req z d Q) :
    (⟨z,d,Q⟩ : Row α) ∈ options g req := by
  obtain ⟨_, hb, hd⟩ := hw.raw ∅ (empty_subset _)
  simp only [empty_inter, card_empty, Int.natCast_zero, hg.empty] at hb hd
  have ha := hg.side z
  have ha' := hg.side (!z)
  have hc := surplus_nonpos (t := 0-1-g.a z) hg.parity (by omega)
  have hc' := surplus_nonpos (t := 0+1-g.a (!z)) hg.parity (by omega)
  have hf := hg.deficit z
  have hf' := hg.deficit (!z)
  have hl := hw.low
  have hne : Q ≠ ∅ := by
    intro he
    have hz : Q.card = 0 := by simp [he]
    omega
  have hg1 : d ∈ ([2,3] : List ℤ) := by simp only [List.mem_cons, List.not_mem_nil]; omega
  have hz : z ∈ [false, true] := by cases z <;> simp
  unfold options
  apply List.mem_flatMap.mpr
  refine ⟨z, hz, List.mem_flatMap.mpr ⟨d, hg1, List.mem_map.mpr ⟨Q, ?_, rfl⟩⟩⟩
  apply List.mem_filter.mpr
  refine ⟨(masks_spec _ _).mpr hw.marked, ?_⟩
  simp only [keep, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hw.enabled, hne, hw.capacity, by omega, hl, hw.other, by omega⟩,
    (test_spec _ _ _ _ _ _ _ _ _ hw.marked).mpr hw.raw⟩

#print axioms options_complete

/-- Transfer a vertex of the source remainder to the marked set, numbering
it by the previous number of marks. E is updated by deleting the witness on
its own side, or inserting it on the other side. -/
def take (g : Tables Nat) (r : Row Nat) : Tables Nat :=
  let v := g.xs.length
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

theorem take_normalized {g : Tables Nat} {req : Demand Nat} (hg : Normalized g)
    {z : Bool} {d : ℤ} {Q : Finset Nat} (hw : Witness g req z d Q) :
    Normalized (take g ⟨z,d,Q⟩) := by
  refine ⟨hg.parity, ?_, ?_, ?_⟩
  · intro j
    have := hg.side j
    simp only [take]
    split <;> omega
  · intro j
    have := hg.deficit j
    have := hw.low
    simp only [take]
    split <;> omega
  · intro j
    by_cases h : j = z
    · simp [take, h, hg.empty]
      omega
    · simp [take, h, hg.empty]

/-- A missing decision suspends the local verification. A rejection must
be justified semantically. A demand triggers the complete finite row list. -/
inductive Decision where
  | interrupted
  | reject
  | demand (req : Demand Nat)

def step (screen : Tables Nat → Decision) (g : Tables Nat) : Option (List (Tables Nat)) :=
  match screen g with
  | .interrupted => none
  | .reject => some []
  | .demand req => some ((options g req).map (take g))

/-- The outstanding graph-theoretic interface is explicit. Given a valid
screen and a witness theorem for each demand, exhaustion is a refutation. -/
theorem exhausted_sound (screen : Tables Nat → Decision) (realized : Tables Nat → Prop)
    (reject_ok : ∀ g, Normalized g → realized g → screen g ≠ .reject)
    (demand_ok : ∀ g req, Normalized g → realized g → screen g = .demand req →
      ∃ z d Q, Witness g req z d Q ∧ realized (take g ⟨z,d,Q⟩))
    (fuel : Nat) (g : Tables Nat) (hg : Normalized g)
    (h : closed (step screen) fuel g = true) : ¬ realized g := by
  intro hr
  refine closed_sound (step screen) (fun s => Normalized s ∧ realized s)
    ?_ fuel g h ⟨hg, hr⟩
  rintro s cs hs ⟨hn, hr'⟩
  cases hd : screen s with
  | interrupted => simp [step, hd] at hs
  | reject => exact (reject_ok s hn hr' hd).elim
  | demand req =>
    obtain ⟨z,d,Q,hw,hi⟩ := demand_ok s req hn hr' hd
    simp only [step, hd, Option.some.injEq] at hs
    rw [← hs]
    exact ⟨_, List.mem_map.mpr ⟨_, options_complete hn hw, rfl⟩,
      take_normalized hn hw, hi⟩

#print axioms exhausted_sound

end H97
end BanLinial.Reflection

