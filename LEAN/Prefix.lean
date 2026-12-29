import Extension
open Finset BanLinial.Reflection
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G P : BL.Graph V)

def Agrees (S : Finset V) := ∀ x ∈ S, ∀ y ∈ S, G.adj x y = P.adj x y

def put (v : V) (Q : Finset V) : BL.Graph V where
  adj x y := if x = v then (if y ≠ v ∧ y ∈ Q then 1 else 0)
    else if y = v then (if x ∈ Q then 1 else 0) else P.adj x y
  simple x y := by
    split
    · split <;> decide
    split
    · split <;> decide
    exact P.simple _ _
  sym x y := by
    by_cases xv : x = v <;> by_cases yv : y = v <;> simp [xv,yv,P.sym x y]
  loop x := by by_cases k : x = v <;> simp [k,P.loop]

omit [DecidableEq V] [Fintype V] in
theorem agreeDeg {S : Finset V} (a : G.Agrees P S)
    {A : Finset V} (i : A ⊆ S) {x : V} (hx : x ∈ S) :
    G.deg A x = P.deg A x :=
  sum_congr rfl fun _ hy => a _ hx _ (i hy)

omit [Fintype V] in
theorem agreePut {S : Finset V} (a : G.Agrees P S) {x : V} (_hx : x ∉ S) :
    G.Agrees (P.put x (G.mask x S)) (insert x S) := by
  intro u hu v hv
  have b : ∀ w ∈ S, G.adj x w = if w ∈ G.mask x S then 1 else 0 := by
    intro w i
    have := G.simple x w
    simp [mask,i]
    split <;> omega
  by_cases ux : u = x
  · subst u
    by_cases vx : v = x
    · subst v; rw [G.loop,loop]
    have i := (mem_insert.mp hv).resolve_left vx
    simpa [put,vx] using b v i
  have i := (mem_insert.mp hu).resolve_left ux
  by_cases vx : v = x
  · subst v
    rw [G.sym u x]
    simpa [put,ux] using b u i
  simpa [put,ux,vx] using a u i v ((mem_insert.mp hv).resolve_left vx)

omit [Fintype V] in
theorem agreeChoices {S : Finset V} (a : G.Agrees P S) (n : ℕ) (f : Finset V → Bool) :
    G.choices S n f = P.choices S n f := by
  have e : ∀ v ∈ S, G.deg S v = P.deg S v := fun v h => G.agreeDeg P a Subset.rfl h
  have b : G.free S = P.free S := by
    ext x;by_cases i : x ∈ S
    · simp [free,i,e x i]
    simp [free,i]
  have c : ∀ k, G.must S k = P.must S k := by
    intro k;ext x;by_cases i : x ∈ S
    · simp [must,i,e x i]
    simp [must,i]
  have d : G.places S n = P.places S n := by
    unfold places
    rw [sum_congr (show S = S from rfl) (show ∀ x ∈ S, 8-G.deg S x = 8-P.deg S x from
      fun x h => by rw [e x h])]
  simp [choices,b,c,d]

omit [Fintype V] in
theorem maskRen (p : Equiv.Perm V) {S : Finset V} (fixed : ∀ v ∈ S, p v = v) (x : V) :
    (G.relabel p).mask x S = G.mask (p x) S := by
  ext y
  by_cases i : y ∈ S
  · simp [mask,i,relabel,fixed y i]
  simp [mask,i]

structure Partial (V : Type) where
  graph : BL.Graph V
  seen : Finset V
  earlier : Finset V → Bool

def realizes (s : Partial V) :=
  G.regular8 ∧ ¬G.packing ∧ G.Agrees s.graph s.seen ∧
  G.degenerate 3 s.seenᶜ ∧ ∀ x ∈ s.seenᶜ, s.earlier (G.mask x s.seen) = true

def putState (s : Partial V) (x : V) (priority : Finset V → ℕ) (Q : Finset V) :
    Partial V :=
  ⟨s.graph.put x Q,insert x s.seen,fun T =>
   s.earlier (T ∩ s.seen) && laterOK s.seen Q priority T⟩

theorem keepNext {s : Partial V} (h : G.realizes s) {v : V} (hv : v ∉ s.seen)
    (priority : Finset V → ℕ) :
    ∃ Q ∈ s.graph.choices s.seen (Fintype.card V) s.earlier,
       ∃ H : BL.Graph V, H.realizes (putState s v priority Q) := by
  obtain ⟨reg,bad,a,d,pr⟩ := h
  obtain ⟨x,hx,c,l,u⟩ := G.greedy reg d ⟨v,mem_compl.mpr hv⟩ priority s.earlier pr
  let p := Equiv.swap v x
  have b : p v = x := Equiv.swap_apply_left _ _
  have f : ∀ w ∈ s.seen, p w = w := by
    intro w i
    exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl;contradiction)
      (by rintro rfl;exact mem_compl.mp hx i)
  have e : (G.relabel p).Agrees s.graph s.seen := by
    intro w i y j
    simp [relabel,f w i,f y j,a w i y j]
  rw [G.agreeChoices s.graph a] at c
  refine ⟨_,c,G.relabel p,G.regRen p reg,G.badRen p bad,?_,?_,?_⟩
  · have t := (G.relabel p).agreePut s.graph e hv
    rw [G.maskRen p f,b] at t
    exact t
  · have t := G.degenerateRen p l
    have eq : renamed p (insert x s.seen)ᶜ = (insert v s.seen)ᶜ := by
      ext w
      have j : p w ∈ s.seen ↔ w ∈ s.seen := by
        rw [← memRen, fixedRen p f (Subset.refl _)]
      have k : p w = x ↔ w = v := by rw [← b,p.apply_eq_iff_eq]
      simp [j,k]
    rw [eq] at t
    exact t

  intro y i
  change y ∈ (insert v s.seen)ᶜ at i
  have j : p y ∈ s.seen ↔ y ∈ s.seen := by
    rw [← memRen, fixedRen p f (Subset.refl _)]
  have k : p y = x ↔ y = v := by rw [← b,p.apply_eq_iff_eq]
  have z : p y ∈ (insert x s.seen)ᶜ := by simpa [j,k] using i
  have sub (H : BL.Graph V) (w r : V) :
      H.mask w (insert r s.seen) ∩ s.seen = H.mask w s.seen := by
    ext a
    by_cases q : a ∈ s.seen <;> simp [mask,q]
  have t := u (p y) z
  simp only [laterOK,sub] at t
  simpa only [putState,laterOK,sub,G.maskRen p f] using t

inductive Advice (V : Type) where
  | interrupt
  | disjointCores (A B : Finset V)
  | excessCore (A : Finset V)
  | next (v : V)

instance (A : Finset V) : Decidable (G.core A) := by unfold core; infer_instance

def extendStep (labels : List V) (priority : Finset V → ℕ)
    (advice : Partial V → Advice V) (s : Partial V) : Option (List (Partial V)) :=
  match advice s with
  | .interrupt => none
  | .disjointCores A B =>
    if A ⊆ s.seen ∧ B ⊆ s.seen ∧ s.graph.core A ∧ s.graph.core B ∧ Disjoint A B
    then some [] else none
  | .excessCore A =>
    if A ⊆ s.seen ∧ s.graph.core A ∧ A.card+3 ≤ Fintype.card V ∧
        10*A.card < s.graph.total A + 2*Fintype.card V + 12 then some [] else none
  | .next v =>
    if v ∈ s.seen then none else
    some (((H97.masks (labels.filter fun i => decide (i ∈ s.graph.free s.seen))).filter fun Q =>
      decide (Q ∈ s.graph.choices s.seen (Fintype.card V) s.earlier)).map (putState s v priority))

omit [DecidableEq V] [Fintype V] in
theorem agreeCore {S A : Finset V} (a : G.Agrees P S) (i : A ⊆ S) (c : P.core A) :
    G.core A :=
  ⟨c.1,fun v j => (G.agreeDeg P a i (i j)).symm ▸ c.2 v j⟩

theorem extensionSound (labels : List V) (allV : ∀ x, x ∈ labels)
    (priority : Finset V → ℕ) (advice : Partial V → Advice V)
    (fuel : ℕ) (s : Partial V)
    (pass : closed (extendStep labels priority advice) fuel s = true) :
    ¬ ∃ H : BL.Graph V, H.realizes s := by
  refine closed_sound (extendStep labels priority advice)
    (fun p => ∃ H : BL.Graph V, H.realizes p) ?_ fuel s pass
  rintro t cs hs ⟨H,j⟩
  have a := j.2.2.1
  unfold extendStep at hs
  cases h : advice t with
  | interrupt => simp [h] at hs
  | disjointCores A B =>
    rw [h] at hs
    dsimp only at hs
    split at hs
    next k =>
      exact (j.2.1 ⟨A,B,H.agreeCore t.graph a k.1 k.2.2.1,
        H.agreeCore t.graph a k.2.1 k.2.2.2.1,k.2.2.2.2⟩).elim
    contradiction
  | excessCore A =>
    rw [h] at hs
    dsimp only at hs
    split at hs
    next k =>
      have c := H.agreeCore t.graph a k.1 k.2.1
      have e := H.coreMassEdges j.1 j.2.1 c k.2.2.1
      have eq : H.total A = t.graph.total A :=
        sum_congr rfl fun _ i => H.agreeDeg t.graph a k.1 (k.1 i)
      have := k.2.2.2
      omega
    contradiction
  | next v =>
    rw [h] at hs
    dsimp only at hs
    split at hs
    · contradiction
    next hv =>
      obtain ⟨Q,u,w⟩ := H.keepNext j hv priority
      let freeList := labels.filter fun x => decide (x ∈ t.graph.free t.seen)
      have freeSub : Q ⊆ t.graph.free t.seen := mem_powerset.mp (mem_filter.mp u).1
      have i : Q ⊆ freeList.toFinset := fun x hx => List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨allV x,decide_eq_true (freeSub hx)⟩)
      rw [Option.some.injEq] at hs
      rw [← hs]
      exact ⟨_,List.mem_map.mpr ⟨Q,List.mem_filter.mpr
        ⟨(H97.masks_spec freeList Q).mpr i,decide_eq_true u⟩,rfl⟩,w⟩
end BL.Graph
