import Split
open Finset BL.Graph BanLinial.Reflection BanLinial.Reflection.H97
namespace BL.Uniform

def viable (g : State) (req : Demand Label) (z : Bool) (d : ℤ)
    (lo hi : Finset Label) : Bool :=
  req.enabled z && decide (hi ≠ ∅ ∧ (∀ i ∈ lo, 0 < g.contact z i) ∧
    3-g.f z ≤ d ∧ d + (lo ∩ req.blocked z).card ≤ 3 ∧
    0 ≤ 8-d-lo.card ∧ 8-d-hi.card ≤ 3+g.f (!z))

def sampleOK (g : State) (z : Bool) (d : ℤ) (lo hi S : Finset Label) : Bool :=
  decide ((2 ≤ S.card → g.edges S + (S ∩ lo).card ≤ 3*(S.card : ℤ)-3+small g.ε (S.card+1)) ∧
    g.ex (!z) S + (8-d-hi.card) + (S ∩ lo).card - 3 ≤
      surplus g.ε ((S.card : ℤ)+1-g.a (!z)) ∧
    g.ex z S + 3 - d - (S ∩ hi).card ≤ surplus g.ε ((S.card : ℤ)-1-g.a z))

variable {g : State} {req : Demand Label} {z : Bool} {d : ℤ} {Q lo hi : Finset Label}

theorem intervalNecessary (q : Q ⊆ g.xs.toFinset) (k : keep g req z d Q = true)
    (a : lo ⊆ Q) (b : Q ⊆ hi) :
    viable g req z d lo hi = true ∧
    ∀ S ⊆ g.xs.toFinset, sampleOK g z d lo hi S = true := by
  simp only [keep, Bool.and_eq_true, decide_eq_true_eq] at k
  obtain ⟨⟨en,n,c,l,u,p,r⟩,testQ⟩ := k
  have cap := card_le_card a
  have cup := card_le_card b
  constructor
  · have := card_le_card (inter_subset_inter a (Subset.refl (req.blocked z)))
    simp only [viable, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨en,fun h => n (Subset.antisymm (by rw [h] at b;exact b) (empty_subset _)),fun i j => c i (a j),
      l,by omega,by omega,by omega⟩
  intro S i
  obtain ⟨one,two,three⟩ := (test_spec _ _ _ _ _ _ _ _ _ q).mp testQ S i
  have := card_le_card (inter_subset_inter (Subset.refl S) a)
  have := card_le_card (inter_subset_inter (Subset.refl S) b)
  simp only [sampleOK,decide_eq_true_eq]
  exact ⟨fun h => by have := one h;omega,by omega,by omega⟩

inductive MaskProof where
  | halt
  | fork (i : Label) (zero one : MaskProof)
  | capacity
  | sample (S : Finset Label)
  | retain

def checkMask (g : State) (req : Demand Label) (z : Bool) (d : ℤ)
    (allow : Finset Label → Bool) : MaskProof → Finset Label → Finset Label → Bool
  | .halt, _, _ => false
  | .capacity, l, h => !viable g req z d l h
  | .sample S, l, h => decide (S ⊆ g.xs.toFinset) && !sampleOK g z d l h S
  | .retain, l, h => decide (l = h) && allow l
  | .fork i a b, l, h => checkMask g req z d allow a l (h.erase i) &&
      checkMask g req z d allow b (insert i l) h

theorem maskSound (q : Q ⊆ g.xs.toFinset) (k : keep g req z d Q = true)
    (tree : MaskProof) {allow : Finset Label → Bool}
    (a : lo ⊆ Q) (b : Q ⊆ hi)
    (ok : checkMask g req z d allow tree lo hi = true) : allow Q = true := by
  induction tree generalizing lo hi with
  | halt => contradiction
  | capacity => simp [checkMask,(intervalNecessary q k a b).1] at ok
  | sample S =>
    simp only [checkMask,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp [(intervalNecessary q k a b).2 S ok.1] at ok
  | retain =>
    simp only [checkMask,Bool.and_eq_true,decide_eq_true_eq] at ok
    have e := Subset.antisymm a (b.trans ok.1.ge)
    rw [← e];exact ok.2
  | fork i t u left right =>
    simp only [checkMask,Bool.and_eq_true] at ok
    by_cases h : i ∈ Q
    · exact right (insert_subset h a) b ok.2
    exact left a (fun x hx => mem_erase.mpr ⟨fun (e : x = i) => h (e ▸ hx),b hx⟩) ok.1

abbrev MaskPlan := Bool → ℤ → MaskProof
abbrev Permit := Bool → ℤ → Finset Label → Bool

def intervals (g : State) (req : Demand Label) (plan : MaskPlan) (allow : Permit) :=
  [false,true].all fun z => ([2,3] : List ℤ).all fun d =>
    checkMask g req z d (allow z d) (plan z d) ∅ g.xs.toFinset

theorem intervalStep (x : Label) (hint : Hint Label) (plan : MaskPlan) (allow : Permit)
    (fresh : x ∉ g.xs.toFinset) (safe : safeSize g = true)
    (branch : inspectHint g hint = .branch req)
    (ok : intervals g req plan allow = true) (live : Projects g) :
    ∃ (z : Bool) (d : ℤ) (Q : Finset Label),
      allow z d Q = true ∧ Projects (takeAt x g ⟨z,d,Q⟩) := by
  have step : indexedStep (fun _ => x) (fun _ => hint) g =
      some ((options g req).map (takeAt x g)) := by
    unfold indexedStep
    rw [if_neg fresh]
    simp [successors,safe,branch]
  obtain ⟨c,i,w⟩ := cover _ _ _ _ step live
  obtain ⟨r,j,rfl⟩ := List.mem_map.mp i
  obtain ⟨z,a,i⟩ := List.mem_flatMap.mp j
  obtain ⟨d,b,i⟩ := List.mem_flatMap.mp i
  obtain ⟨Q,t,rfl⟩ := List.mem_map.mp i
  obtain ⟨m,k⟩ := List.mem_filter.mp t
  have q := (masks_spec _ _).mp m
  have p := List.all_eq_true.mp (List.all_eq_true.mp ok z a) d b
  exact ⟨z,d,Q,maskSound q k (plan z d) (empty_subset _) q p,w⟩

def rowCode (z : Bool) (d : ℤ) (Q : Finset Label) :=
  (z,d,Q)

def listed (rows : List (Bool × ℤ × Finset Label)) : Permit :=
  fun z d Q => decide (rowCode z d Q ∈ rows)

theorem listedStep (x : Label) (hint : Hint Label) (plan : MaskPlan)
    (rows : List (Bool × ℤ × Finset Label))
    (fresh : x ∉ g.xs.toFinset) (safe : safeSize g = true)
    (branch : inspectHint g hint = .branch req)
    (ok : intervals g req plan (listed rows) = true) (live : Projects g) :
    ∃ r ∈ rows, Projects (takeAt x g (decode r)) := by
  obtain ⟨a,b,c,h,f⟩ := intervalStep x hint plan _ fresh safe branch ok live
  exact ⟨(a,b,c),of_decide_eq_true h,f⟩


end BL.Uniform
