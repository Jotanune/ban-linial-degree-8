import Propagation
open Finset
namespace BL.Graph
theorem gridChoice {a b : ℕ} (u v : ℕ → ℕ)
    (bound : ∀ j ≤ b, u j ≤ a)
    (start : v 0 < u 0) (finish : u b < v b)
    (nz : ∀ j ≤ b, 0 < u j ∨ 0 < v j)
    (inc : ∀ j < b, v j ≤ v (j+1)) :
    ∃ i j : ℕ, i < a ∧ j ≤ b ∧ i < u j ∧
      (u j = i+1 ∨ (j < b ∧ u (j+1) ≤ i)) ∧
      (v j = i+1 ∨ (j < b ∧ v j ≤ i ∧ i < v (j+1))) := by
  by_cases eq : ∃ j ≤ b, u j = v j
  · obtain ⟨j,h,e⟩ := eq
    have := nz j h
    have := bound j h
    exact ⟨u j - 1,j,by omega,h,by omega,.inl (by omega),.inl (by omega)⟩
  have t : ∃ j, u j < v j := ⟨b,finish⟩
  have f := Nat.find_spec t
  have m : Nat.find t ≤ b := Nat.find_min' t finish
  have pos : Nat.find t ≠ 0 := by intro e;rw [e] at f;omega
  let j := Nat.find t - 1
  have hj : j+1 = Nat.find t := by unfold j;omega
  have jb : j < b := by omega
  have g : v j < u j := by
    have h := Nat.find_min t (show j < Nat.find t by omega)
    have ne : u j ≠ v j := fun z => eq ⟨j,jb.le,z⟩
    omega
  rw [← hj] at f
  have st := inc j jb
  have h := bound j jb.le
  let i := min (u j) (v (j+1)) - 1
  refine ⟨i,j,?_,jb.le,?_,?_,?_⟩ <;> unfold i <;> omega

variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)

structure PeelChain (S : Finset V) (P : ℕ → Finset V) : Prop where
  start : P 0 = ∅
  last : P S.card = S
  step : ∀ i < S.card, ∃ x ∈ S, x ∉ P i ∧ P (i+1) = insert x (P i) ∧
      G.deg (S \ P i) x ≤ 3
  mono : Monotone P
  inside : ∀ i, P i ⊆ S

omit [Fintype V] in
theorem chainExists (S : Finset V) (d : G.degenerate 3 S) : ∃ P, G.PeelChain S P := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S = ∅
    · subst S; exact ⟨fun _ => ∅,rfl,rfl,by simp,monotone_const,fun _ => Subset.rfl⟩
    obtain ⟨x,hx,l⟩ := d S Subset.rfl (nonempty_iff_ne_empty.mpr h)
    obtain ⟨Q,q⟩ := ih (S.erase x) (erase_ssubset hx)
      (fun T i => d T (i.trans (erase_subset _ _)))
    let P : ℕ → Finset V := fun i => match i with
      | 0 => ∅
      | k+1 => insert x (Q k)
    have c := card_erase_add_one hx
    refine ⟨P,rfl,?_,?_,?_,?_⟩
    · conv => lhs;arg 1;rw [← c]
      simp [P,q.last,insert_erase hx]
    · rintro (_|i) hi
      · exact ⟨x,hx,by simp [P],by simp [P,q.start],by simpa [P] using l⟩
      obtain ⟨y,hy,e,z,k⟩ := q.step i (by omega)
      obtain ⟨ne,m⟩ := mem_erase.mp hy
      have u : S \ insert x (Q i) = S.erase x \ Q i := by ext;simp;tauto
      refine ⟨y,m,by simp [P,ne,e],by simp [P,z,insert_comm],?_⟩
      change G.deg (S \ insert x (Q i)) y ≤ 3
      rwa [u]
    · rintro (_|i) (_|j) ij
      · exact Subset.rfl
      · exact empty_subset _
      · omega
      exact insert_subset_insert _ (q.mono (by omega : i ≤ j))
    rintro (_|i)
    · exact empty_subset _
    exact insert_subset hx ((q.inside i).trans (erase_subset _ _))

omit [DecidableEq V] [Fintype V] in
theorem coreWithin {S : Finset V} (h : ¬G.degenerate 3 S) :
    ∃ T ⊆ S, G.core T := by
  unfold degenerate at h
  push_neg at h
  obtain ⟨T,i,t,u⟩ := h
  exact ⟨T,i,t,fun x hx => by have := u x hx;omega⟩

omit [DecidableEq V] [Fintype V] in
theorem sparseMono {S T : Finset V} (h : G.degenerate 3 S) (i : T ⊆ S) :
    G.degenerate 3 T := fun U j => h U (j.trans i)

omit [DecidableEq V] [Fintype V] in
theorem coreObstruct {S T : Finset V} (c : G.core T) (i : T ⊆ S) :
    ¬ G.degenerate 3 S := by
  intro d
  obtain ⟨x,hx,h⟩ := d T i c.1
  have := c.2 x hx
  omega

omit [Fintype V] in
theorem rowThreshold {A : Finset V} {P : ℕ → Finset V} (p : G.PeelChain A P)
    (C : Finset V) (last : ¬ G.degenerate 3 (C ∪ A)) :
    ∃ u ≤ A.card, ∀ i, G.degenerate 3 (C ∪ P i) ↔ i < u := by
  classical
  have f : ∃ i, ¬ G.degenerate 3 (C ∪ P i) := ⟨A.card,by rwa [p.last]⟩
  refine ⟨Nat.find f,Nat.find_min' f (by rwa [p.last]),fun i => ⟨?_,?_⟩⟩
  · intro d
    by_contra! h
    exact Nat.find_spec f (G.sparseMono d (union_subset_union Subset.rfl (p.mono h)))
  intro h
  exact not_not.mp (Nat.find_min f h)


omit [Fintype V] in
theorem borderSparse (bad : ¬G.packing) {K B : Finset V}
    (thin : ∀ v ∈ K, G.deg (K ∪ B) v + G.deg K v ≤ 7)
    {Q : Finset V} (sub : Q ⊆ B) :
    G.degenerate 3 (K ∪ Q) ∨ G.degenerate 3 (K ∪ (B \ Q)) := by
  by_contra! h
  obtain ⟨S,j,c⟩ := G.coreWithin h.1
  obtain ⟨T,k,d⟩ := G.coreWithin h.2
  obtain ⟨v,hv,gv⟩ := not_disjoint_iff.mp (show ¬ Disjoint S T from fun e => bad ⟨S,T,c,d,e⟩)
  have i : v ∈ K := by
    by_contra a
    exact (mem_sdiff.mp ((mem_union.mp (k gv)).resolve_left a)).2
      ((mem_union.mp (j hv)).resolve_left a)
  have one := (c.2 v hv).trans (G.monoDeg j v)
  have two := (d.2 v gv).trans (G.monoDeg k v)
  have eq : G.deg ((K ∪ Q) ∪ (K ∪ (B \ Q))) v +
      G.deg ((K ∪ Q) ∩ (K ∪ (B \ Q))) v =
      G.deg (K ∪ Q) v + G.deg (K ∪ (B \ Q)) v := sum_union_inter
  have uu : (K ∪ Q) ∪ (K ∪ (B \ Q)) = K ∪ B := by
    ext x; simp only [mem_union,mem_sdiff]
    have : x ∈ Q → x ∈ B := @sub x
    tauto
  have ii : (K ∪ Q) ∩ (K ∪ (B \ Q)) = K := by
    ext x; simp only [mem_union,mem_sdiff,mem_inter];tauto
  rw [uu,ii] at eq
  have := thin v i
  omega

def thresholdBelow (S : Finset V) :=
  G.degenerate 3 S ∧ ∃ x ∉ S, ¬ G.degenerate 3 (insert x S)
def thresholdAbove (S : Finset V) :=
  ¬ G.degenerate 3 S ∧ ∃ x ∈ S, G.degenerate 3 (S.erase x)

omit [Fintype V] in
theorem belowOfAdd {S : Finset V} {x : V} (d : G.degenerate 3 S)
    (b : ¬G.degenerate 3 (insert x S)) : G.thresholdBelow S :=
  ⟨d,x,fun h => b (by rwa [insert_eq_of_mem h]),b⟩

omit [Fintype V] in
theorem gridCross (bad : ¬G.packing) {K A B : Finset V}
    {P Q : ℕ → Finset V} (p : G.PeelChain A P) (q : G.PeelChain B Q)
    (ka : ¬G.degenerate 3 (K ∪ A)) (kb : ¬G.degenerate 3 (K ∪ B))
    (thin : ∀ v ∈ K, G.deg (K ∪ B) v + G.deg K v ≤ 7) :
    ∃ i < A.card, ∃ j ≤ B.card, G.thresholdBelow (K ∪ Q j ∪ P i) ∧
        (G.thresholdBelow (K ∪ (B \ Q j) ∪ P i) ∨
         G.thresholdAbove (K ∪ (B \ Q j) ∪ P i)) := by
  classical
  have allU (j : ℕ) := G.rowThreshold p (K ∪ Q j)
    (fun d => ka (G.sparseMono d (union_subset_union subset_union_left Subset.rfl)))
  have allV (j : ℕ) := G.rowThreshold p (K ∪ (B \ Q j))
    (fun d => ka (G.sparseMono d (union_subset_union subset_union_left Subset.rfl)))
  choose u hu using allU
  choose v hv using allV
  have nz (j : ℕ) (_ : j ≤ B.card) : 0 < u j ∨ 0 < v j := by
    rw [← (hu j).2,← (hv j).2,p.start,union_empty,union_empty]
    exact G.borderSparse bad thin (q.inside j)
  have a : v 0 = 0 := by
    by_contra! h
    have := (hv 0).2 0 |>.mpr (Nat.pos_of_ne_zero h)
    exact kb (by simpa [p.start,q.start] using this)
  have b : u B.card = 0 := by
    by_contra! h
    have := (hu B.card).2 0 |>.mpr (Nat.pos_of_ne_zero h)
    exact kb (by simpa [p.start,q.last] using this)
  have inc (j : ℕ) (_ : j < B.card) : v j ≤ v (j+1) := by
    by_contra! h
    have one := ((hv j).2 _).mpr h
    have s : B \ Q (j+1) ⊆ B \ Q j :=
      sdiff_subset_sdiff Subset.rfl (q.mono (Nat.le_succ j))
    have z := G.sparseMono one (union_subset_union (union_subset_union Subset.rfl s) Subset.rfl)
    exact (lt_irrefl _) (((hv (j+1)).2 _).mp z)
  have start := nz 0 (Nat.zero_le _)
  have finish := nz _ le_rfl
  obtain ⟨i,j,hi,hj,low,z,w⟩ := gridChoice u v (fun j _ => (hu j).1)
    (by omega) (by omega) nz inc
  obtain ⟨x,_,_,xp,_⟩ := p.step i hi
  refine ⟨i,hi,j,hj,?_,?_⟩
  · have d := ((hu j).2 i).mpr low
    rcases z with t|⟨step,up⟩
    · apply G.belowOfAdd (x:=x) d
      have e : K ∪ Q j ∪ P (i+1) = insert x (K ∪ Q j ∪ P i) := by
        rw [xp];ext;simp
      rw [← e,(hu j).2];omega
    obtain ⟨y,_,_,yq,_⟩ := q.step j step
    apply G.belowOfAdd (x:=y) d
    have e : K ∪ Q (j+1) ∪ P i = insert y (K ∪ Q j ∪ P i) := by
      rw [yq];ext;simp
    rw [← e,(hu (j+1)).2];omega
  rcases w with t|⟨step,vj,vn⟩
  · left
    apply G.belowOfAdd (x:=x) (((hv j).2 i).mpr (by omega))
    have e : K ∪ (B \ Q j) ∪ P (i+1) = insert x (K ∪ (B \ Q j) ∪ P i) := by
      rw [xp];ext;simp
    rw [← e,(hv j).2];omega
  obtain ⟨y,yb,yn,yq,_⟩ := q.step j step
  right
  refine ⟨fun d => (not_lt.mpr vj) (((hv j).2 i).mp d),y,
    mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨yb,yn⟩)),?_⟩
  apply G.sparseMono (((hv (j+1)).2 i).mpr vn)
  rw [yq]
  intro a ha
  simp only [mem_erase,mem_union,mem_sdiff,mem_insert] at *
  tauto

theorem belowStrong (reg : G.regular8) (bad : ¬G.packing)
    {W : Finset V} (h : G.thresholdBelow W) :
    G.feasible W ∧ ∃ x ∈ Wᶜ, G.degenerate 3 (Wᶜ.erase x) ∧ G.deg Wᶜ x ≤ 4 := by
  obtain ⟨d,x,hx,b⟩ := h
  have t := (G.degenerateOr bad (insert x W)).resolve_left b
  rw [compl_insert] at t
  have p := mem_compl.mpr hx
  have q : G.degenerate 4 Wᶜ := by simpa [insert_erase p] using G.insertSparse t x
  have hi : ¬ G.deg W x ≤ 3 := fun a => b (G.peelOne d a)
  have := G.splitDeg reg W x
  exact ⟨⟨G.weakenDeg d,q⟩,x,p,t,by omega⟩

theorem aboveStrong (bad : ¬G.packing)
    {W : Finset V} (h : G.thresholdAbove W) : G.feasible W ∧ G.degenerate 3 Wᶜ := by
  obtain ⟨b,x,hx,d⟩ := h
  have t := (G.degenerateOr bad W).resolve_left b
  exact ⟨⟨by simpa [insert_erase hx] using G.insertSparse d x,G.weakenDeg t⟩,t⟩

theorem crossingPenalty (reg : G.regular8) (bad : ¬G.packing) {W : Finset V}
    (h : G.thresholdBelow W ∨ G.thresholdAbove W) (l : 4 ≤ W.card) (r : 4 ≤ Wᶜ.card) :
    2*(W.card+1) ≤ G.cut W ∧ 2*(Wᶜ.card+5) ≤ G.cut W := by
  have u := G.balance reg W
  have v := G.balance reg Wᶜ
  rw [← G.cutSymm] at v
  rcases h with low|high
  · obtain ⟨x,hx,t,a⟩ := (G.belowStrong reg bad low).2
    have d := G.sparse low.1 (by omega)
    have c := card_erase_of_mem hx
    have e := G.sparse t (by omega)
    have := G.eraseTotal _ x hx
    omega
  have d := G.sparse (G.aboveStrong bad high).2 (by omega)
  obtain ⟨x,hx,t⟩ := high.2
  have c := card_erase_of_mem hx
  have e := G.sparse t (by omega)
  have := G.eraseTotal _ x hx
  have := G.splitDeg reg W x
  omega

theorem triangleCross (reg : G.regular8) (n : 16 ≤ Fintype.card V) (bad : ¬ G.packing)
    {S : Finset V} (o : G.LeastCore S) :
    ∃ (x u y : V) (A B : Finset V) (P Q : ℕ → Finset V),
      G.Triangle x u y B A ∧ A = (S.erase x).erase u ∧ B = Sᶜ.erase y ∧
      G.PeelChain A P ∧ G.PeelChain B Q ∧
      ∃ i < A.card, ∃ j ≤ B.card,
        let Z := {x,u,y} ∪ Q j ∪ P i
        let W := {x,u,y} ∪ (B \ Q j) ∪ P i
        G.thresholdBelow Z ∧ (G.thresholdBelow W ∨ G.thresholdAbove W) ∧
        G.feasible Z ∧ G.feasible W ∧ G.cut S ≤ G.cut Z ∧ G.cut S ≤ G.cut W ∧
        2*(Z.card+6) ≤ G.cut Z ∧
        (4 ≤ W.card → 4 ≤ Wᶜ.card → 2*(W.card+1) ≤ G.cut W ∧ 2*(Wᶜ.card+5) ≤ G.cut W) := by
  obtain ⟨x,hx,u,hu,y,hy,dy,t⟩ := G.triangleRoot reg n bad o
  let K : Finset V := {x,u,y}
  let A := (S.erase x).erase u
  let B := Sᶜ.erase y
  have ka : S ⊆ K ∪ A := by intro v i; simp [K,A,i];tauto
  have kb : insert x Sᶜ ⊆ K ∪ B := by
    intro v i
    simp only [K,B,mem_union,mem_insert,mem_singleton,mem_erase] at i ⊢
    tauto
  have e : G.deg S x = 4 := by
    have b := (t.contacts x (by simp)).2
    have m := sum_erase_add S (G.adj x) hx
    have f := sum_erase_add (S.erase x) (G.adj x) (mem_erase.mpr ⟨t.xu.symm,hu⟩)
    rw [G.loop] at m
    rw [t.xuEdge] at f
    unfold deg at b ⊢
    omega
  have c := (G.shiftFour reg bad o hx e).2.2.1
  have ks : K.card = 3 := by simp [K,t.xu,t.xy,t.uy]
  have thin : ∀ v ∈ K, G.deg (K ∪ B) v + G.deg K v ≤ 7 := by
    intro v i
    have k := G.degreeBound K v i
    have f := (t.contacts v i).1
    have b : G.deg (K ∪ B) v + G.deg (K ∩ B) v = G.deg K v + G.deg B v := sum_union_inter
    change G.deg B v = 3 at f
    omega
  obtain ⟨P,p⟩ := G.chainExists A t.db
  obtain ⟨Q,q⟩ := G.chainExists B t.da
  obtain ⟨i,hi,j,hj,z,w⟩ := G.gridCross bad p q (G.coreObstruct o.core ka)
    (G.coreObstruct c kb) thin
  have cost : ∀ T, G.feasible T → G.cut S ≤ G.cut T := by
    intro T ht
    have := o.best T ht
    have := G.scoreCut reg S
    have := G.scoreCut reg T
    omega
  have a := (G.belowStrong reg bad z).1
  have b := w.elim (fun h => (G.belowStrong reg bad h).1) (fun h => (G.aboveStrong bad h).1)
  refine ⟨x,u,y,A,B,P,Q,t,rfl,rfl,p,q,i,hi,j,hj,z,w,a,b,cost _ a,cost _ b,?_,
    G.crossingPenalty reg bad w⟩
  have k := card_le_card (show K ⊆ K ∪ Q j ∪ P i from subset_union_left.trans subset_union_left)
  have d := G.sparse z.1 (by omega)
  have r := G.balance reg (K ∪ Q j ∪ P i)
  change 2*((K ∪ Q j ∪ P i).card+6) ≤ G.cut (K ∪ Q j ∪ P i)
  omega

theorem crossingSides (reg : G.regular8) (n : 27 ≤ Fintype.card V) (bad : ¬G.packing)
    {S W : Finset V} (o : G.LeastCore S) (cut : G.cut S ≤ G.cut W) :
    5 ≤ W.card ∧ 5 ≤ Wᶜ.card := by
  obtain ⟨q,c⟩ := G.halfCut reg S
  obtain ⟨a,b,_⟩ := G.frameBounds reg (by omega) bad o c
  have := card_add_card_compl S
  have := G.balance reg W
  have e := G.balance reg Wᶜ
  rw [← G.cutSymm] at e
  omega

end BL.Graph
