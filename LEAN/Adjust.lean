import Width
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)
variable {H K A B R : Finset V} {v w : V}

structure Terminal (H : Finset V) (x : V) : Prop where
  mem : x ∈ H
  degree : G.deg H x = 5
  opt : G.Optimal (H.erase x)
  core : G.core (H.erase x)

theorem optByCut (reg : G.regular8) {X Y : Finset V} (o : G.Optimal X)
    (f : G.feasible Y) (e : G.cut X = G.cut Y) : G.Optimal Y := by
  refine ⟨f,fun T t => ?_⟩
  have := G.scoreCut reg X
  have := G.scoreCut reg Y
  have := o.best T t
  omega

theorem terminalSpread (reg : G.regular8) (bad : ¬G.packing) (h : G.Terminal H v)
    (i : w ∈ H) (d : G.deg H w = 5) (adj : G.adj v w = 1) :
    G.Terminal H w := by
  have j := h.mem
  have ne : v ≠ w := by rintro rfl;rw [G.loop] at adj;contradiction
  have dv := h.degree
  have a : G.degenerate 4 (H.erase w) := by
    have old : G.degenerate 4 ((H.erase w).erase v) :=
      fun U k => h.opt.feasible.1 U (k.trans (erase_subset_erase v (erase_subset _ _)))
    have q : G.deg ((H.erase w).erase v) v ≤ 4 := by
      have u := sum_erase_add (H.erase w) (G.adj v) (mem_erase.mpr ⟨ne,j⟩)
      have t := sum_erase_add H (G.adj v) i
      rw [G.loop] at u
      unfold deg at dv ⊢
      omega
    simpa only [insert_erase (mem_erase.mpr ⟨ne,j⟩)] using G.peelOne old q
  have out : G.degenerate 3 Hᶜ := G.sparseMono (G.outside bad h.core)
    (fun x hx => mem_compl.mpr (fun k => mem_compl.mp hx (mem_erase.mp k).2))
  have b : G.degenerate 3 (H.erase w)ᶜ := by
    rw [compl_erase]
    have := G.splitDeg reg H w
    exact G.peelOne out (by omega)
  have f : G.feasible (H.erase w) := ⟨a,G.weakenDeg b⟩
  have t := G.optByCut reg h.opt f (by
    have := G.balance reg (H.erase v)
    have := G.balance reg (H.erase w)
    have := G.eraseTotal H v j
    have := G.eraseTotal H w i
    have := card_erase_of_mem j
    have := card_erase_of_mem i
    omega)
  exact ⟨i,d,t,G.optimalCore reg f t.best b ⟨v,mem_erase.mpr ⟨ne,j⟩⟩⟩

theorem dropTerminal (reg : G.regular8) (bad : ¬G.packing) (h : G.Terminal H v)
    (ne : w ≠ v) (hw : w ∈ H) (dw : G.deg H w ≤ 4) :
    G.deg H w = 4 ∧ G.adj w v = 0 ∧ G.Terminal (H.erase w) v := by
  have wv := mem_erase.mpr ⟨ne,hw⟩
  have dv := h.degree
  have j := h.mem
  have a := h.core.2 w wv
  have b : G.deg (H.erase v) w + G.adj w v = G.deg H w := sum_erase_add _ _ j
  have d : G.deg (H.erase w) v = 5 := by
    have q : G.deg (H.erase w) v + G.adj v w = G.deg H v := sum_erase_add _ _ hw
    rw [G.sym] at q
    omega
  let T := (H.erase v).erase w
  have f : G.feasible T := by
    refine ⟨fun U k => h.opt.feasible.1 U (k.trans (erase_subset _ _)),?_⟩
    unfold T
    rw [compl_erase]
    exact G.insertSparse (G.outside bad h.core) w
  have o := G.optByCut reg h.opt f (by
    have := G.balance reg (H.erase v)
    have := G.balance reg T
    have := card_erase_of_mem wv
    have := G.eraseTotal _ w wv
    unfold T at *
    omega)
  have m : T = (H.erase w).erase v := erase_right_comm
  have i := mem_erase.mpr ⟨ne.symm,j⟩
  rw [m] at o f
  have out := G.complementOpt o
  have l := (G.optDichotomy reg bad out).resolve_left (by
    intro core
    have vout : v ∈ ((H.erase w).erase v)ᶜ := by simp
    have g := core.2 v vout
    have t := G.splitDeg reg ((H.erase w).erase v) v
    have u := sum_erase_add (H.erase w) (G.adj v) i
    rw [G.loop] at u
    unfold deg at d g t
    omega)
  have r := G.degreeBound (H.erase w) v i
  have z := card_erase_of_mem i
  exact ⟨by omega,by omega,i,d,o,G.optimalCore reg f o.best l (card_pos.mp (by omega))⟩

structure Adjusted (K B R : Finset V) : Prop where
  sub : R ⊆ B
  high : ∀ x ∈ R, 5 ≤ G.deg (K ∪ R) x
  fixed : ∀ v ∈ K, G.Terminal (K ∪ R) v
  moved : ∀ T ⊆ B \ R, G.total (B \ T) + 8*T.card ≤ G.total B
  loss : G.total R + 8*(B.card - R.card) = G.total B

theorem adjust (reg : G.regular8) (bad : ¬G.packing) (nk : K.Nonempty)
    (dis : Disjoint K B) (t : ∀ x ∈ K, G.Terminal (K ∪ B) x) :
    ∃ R, G.Adjusted K B R := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases h : ∀ x ∈ B, 5 ≤ G.deg (K ∪ B) x
    · refine ⟨B,Subset.rfl,h,t,?_,by simp⟩
      intro T i
      have : T = ∅ := by simpa using i
      simp [this]
    push_neg at h
    obtain ⟨w,hw,d⟩ := h
    have out : w ∉ K := disjoint_right.mp dis hw
    have next (x : V) (hx : x ∈ K) :=
      G.dropTerminal reg bad (t x hx) (show w ≠ x by rintro rfl;contradiction)
        (mem_union_right K hw) (show G.deg (K ∪ B) w ≤ 4 by omega)
    have b : G.deg B w = 4 := by
      have m : G.deg K w = 0 := sum_eq_zero fun x hx => (next x hx).2.1
      obtain ⟨x,hx⟩ := nk
      have a := (next x hx).1
      rw [G.degUnion dis,m] at a
      omega
    have eq : K ∪ B.erase w = (K ∪ B).erase w := by
      ext x;by_cases e : x = w <;> simp [e,out]
    obtain ⟨R,j⟩ := ih (B.erase w) (erase_ssubset hw) (dis.mono_right (erase_subset _ _))
      (fun x hx => by rw [eq];exact (next x hx).2.2)
    have m := G.eraseTotal B w hw
    have k := card_erase_add_one hw
    have u := j.loss
    have s := card_le_card j.sub
    refine ⟨R,j.sub.trans (erase_subset _ _),j.high,j.fixed,?_,by omega⟩
    intro T i
    have a : T.erase w ⊆ B.erase w \ R := by
      intro x hx
      obtain ⟨ne,o⟩ := mem_erase.mp hx
      have p := mem_sdiff.mp (i o)
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,p.1⟩,p.2⟩
    have z := j.moved _ a
    have e : B.erase w \ T.erase w = (B \ T).erase w := by ext;simp;tauto
    rw [e] at z
    by_cases f : w ∈ T
    · have l := card_erase_add_one f
      rw [erase_eq_of_not_mem (by simp [f])] at z
      omega
    rw [erase_eq_of_not_mem f] at z
    have q := G.eraseTotal (B \ T) w (mem_sdiff.mpr ⟨hw,f⟩)
    have r := G.monoDeg (show B \ T ⊆ B from sdiff_subset) w
    omega

def excessLimit (K A : Finset V) (c : ℕ) :=
  ∀ L ⊆ A, (∀ x ∈ L, G.deg (K ∪ A) x = 5) →
    G.total L + 2*G.arcs L K ≤ 2*L.card+2*c

structure Frame (S K A : Finset V) : Prop where
  dis : Disjoint K A
  size : K.card = 3
  contacts : ∀ x ∈ K, G.deg A x = 3
  fixed : ∀ x ∈ K, G.Terminal (K ∪ A) x
  high : ∀ x ∈ A, 5 ≤ G.deg (K ∪ A) x
  least : S.card ≤ A.card + 2

omit [Fintype V] [DecidableEq V] in
theorem nine (size : K.card = 3) (a : ∀ x ∈ K, G.deg A x = 3) : G.arcs A K = 9 := by
  rw [G.arcsSwap]
  unfold arcs
  rw [sum_congr (Subset.antisymm (Subset.refl K) Subset.rfl) a]
  simp [size]

omit [Fintype V] in
theorem triEdges {x u y : V} (t : G.Triangle x u y B A) :
    ∀ z ∈ ({x,u,y} : Finset V), G.deg {x,u,y} z = 2 := by
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with e|e|e <;> subst z <;>
    simp [deg,t.xu,t.xy,t.uy,G.loop,t.xyEdge,t.xuEdge,t.uyEdge,
      (G.sym u x).trans t.xuEdge,(G.sym y u).trans t.uyEdge,(G.sym y x).trans t.xyEdge]

theorem reduceWidth (reg : G.regular8) (n : 27 ≤ Fintype.card V) (bad : ¬G.packing)
    {S : Finset V} (o : G.LeastCore S)
    (bound : ∀ K A, G.Frame S K A →
      G.excessLimit K A (if A.card+2 = S.card then 13 else 14)) :
    Fintype.card V ≤ 125 := by
  obtain ⟨x,hx,u,hu,y,hy,dy,t⟩ := G.triangleRoot reg (by omega) bad o
  let K : Finset V := {x,u,y}
  let A := (S.erase x).erase u
  let B := Sᶜ.erase y
  have xK : x ∈ K := by simp [K]
  have uK : u ∈ K := by simp [K]
  have yK : y ∈ K := by simp [K]
  have ks : K.card = 3 := by simp [K,t.xu,t.xy,t.uy]
  have yo := mem_compl.mp hy
  have da : Disjoint K A := by
    refine disjoint_left.mpr ?_
    intro z hz i
    simp only [K,mem_insert,mem_singleton] at hz
    rcases hz with e|e|e <;> subst z <;> simp [A,yo] at i
  have db : Disjoint K B := by
    refine disjoint_left.mpr ?_
    intro z hz i
    simp only [K,mem_insert,mem_singleton] at hz
    rcases hz with e|e|e <;> subst z <;> simp [B,hx,hu] at i
  have left : K ∪ A = insert y S := by
    ext z
    have ax : z = x → z ∈ S := by rintro rfl;assumption
    have au : z = u → z ∈ S := by rintro rfl;assumption
    simp only [K,A,mem_union,mem_insert,mem_singleton,mem_erase]
    tauto
  have right : K ∪ B = insert u (insert x Sᶜ) := by
    ext z
    have ay : z = y → z ∈ Sᶜ := by rintro rfl;assumption
    simp only [K,B,mem_union,mem_insert,mem_singleton,mem_erase]
    tauto
  have kA (z : V) (i : z ∈ K) : G.deg (K ∪ A) z = 5 := by
    rw [G.degUnion da,G.triEdges t z i,(t.contacts z i).2]
  have kB (z : V) (i : z ∈ K) : G.deg (K ∪ B) z = 5 := by
    rw [G.degUnion db,G.triEdges t z i,(t.contacts z i).1]
  have l : G.Terminal (K ∪ A) y := by
    refine ⟨mem_union_left _ yK,kA y yK,?_,?_⟩
    · rw [left,erase_insert yo];exact o.toOptimal
    rw [left,erase_insert yo];exact o.core
  have fh : ∀ z ∈ K, G.Terminal (K ∪ A) z := by
    intro z i
    by_cases h : z = y
    · rwa [h]
    apply G.terminalSpread reg bad l (mem_union_left _ i) (kA z i)
    simp only [K,mem_insert,mem_singleton] at i
    rw [G.sym]
    rcases i with e|e|e <;> subst z
    · exact t.xyEdge
    · exact t.uyEdge
    contradiction
  have dx : G.deg S x = 4 := by
    have d := kA x xK
    rw [left,deg,sum_insert yo,t.xyEdge] at d
    unfold deg;omega
  have v := G.shiftFour reg bad o hx dx
  have r : G.Terminal (K ∪ B) u := by
    have j : u ∉ insert x Sᶜ := by simp [t.xu.symm,hu]
    refine ⟨mem_union_left _ uK,kB u uK,?_,?_⟩
    · rw [right,erase_insert j,← compl_erase]
      exact G.complementOpt v.1
    rw [right,erase_insert j];exact v.2.2.1
  have fix : ∀ z ∈ K, G.Terminal (K ∪ B) z := by
    intro z i
    by_cases h : z = u
    · rwa [h]
    apply G.terminalSpread reg bad r (mem_union_left _ i) (kB z i)
    simp only [K,mem_insert,mem_singleton] at i
    rcases i with e|e|e <;> subst z
    · rw [G.sym];exact t.xuEdge
    · contradiction
    exact t.uyEdge
  obtain ⟨R,j⟩ := G.adjust reg bad ⟨x,xK⟩ db fix
  have ta := G.frameMin reg bad o hy dy.le
  have hg : ∀ z ∈ A, 5 ≤ G.deg (K ∪ A) z := by
    intro z i
    have k : z ∈ K ∪ A := mem_union_right _ i
    rw [left] at k ⊢
    exact ta _ k
  have size : A.card+2 = S.card := by
    have a := card_erase_add_one hx
    have b := card_erase_add_one (mem_erase.mpr ⟨t.xu.symm,hu⟩)
    unfold A;omega
  have aa := bound K A ⟨da,ks,fun z i => (t.contacts z i).2,fh,hg,size.ge⟩
  rw [if_pos size] at aa
  have dr := db.mono_right j.sub
  have tr := j.fixed x xK
  have rr := o.least _ tr.opt tr.core
  have q := card_erase_add_one tr.mem
  rw [card_union_of_disjoint dr] at q
  have bb := bound K R ⟨dr,ks,?_,j.fixed,j.high,by omega⟩
  · obtain ⟨P,p⟩ := G.chainExists A t.db
    obtain ⟨Q,w⟩ := G.chainExists B t.da
    apply G.width125 reg n bad o p w (K:=K) (R:=R) _ da j.sub
      (G.coreObstruct l.core (erase_subset _ _)) (G.coreObstruct r.core (erase_subset _ _))
      _ ks (G.nine ks (fun z i => (t.contacts z i).2)) (G.nine ks (fun z i => (t.contacts z i).1))
      _ j.moved hg j.high aa
    · intro L i d;have := bb L i d;split at this <;> omega
    · rw [left,compl_insert]
    · intro z i;rw [kB z i,G.triEdges t z i]
    · have a := G.balance reg Sᶜ
      rw [← G.cutSymm] at a
      have b := G.balance reg B
      have h := G.eraseTotal Sᶜ y hy
      have m := card_erase_add_one hy
      unfold B at *;omega
  intro z i
  have b := (j.fixed z i).degree
  rw [G.degUnion dr,G.triEdges t z i] at b
  omega

end BL.Graph
