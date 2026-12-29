import ElevenProof
open Finset BL.OrderRows
namespace BL.Eleven
variable {V : Type} [DecidableEq V] [Fintype V] (G : Graph V)

def restriction (f : I ↪ V) : Graph I where
  adj i j := G.adj (f i) (f j)
  simple _ _ := G.simple _ _
  sym _ _ := G.sym _ _
  loop _ := G.loop _

omit [DecidableEq V] [Fintype V] in
theorem degMap (f : I ↪ V) (S : Finset I) (i : I) :
    G.deg (S.map f) (f i) = (restriction G f).deg S i := by
  simp [Graph.deg,sum_map,restriction]

theorem baseI (i : I) : i ∈ base.toFinset ↔ i.val < 10 := by
  exact (show ∀ i : I, i ∈ base.toFinset ↔ i.val < 10 by decide) i

variable {D : Finset V}

omit [DecidableEq V] [Fintype V] in
theorem orderedDegrees (p : Fin 10 ≃ D) 
    (low : ∀ v ∈ D, 5 ≤ G.deg D v) (edges : G.total D = 56)
    (mono : Monotone (fun i => G.deg D (p i)))
    (shape : ((G.level D 5).card = 4 ∧ (G.level D 6).card = 6) ∨
       ((G.level D 5).card = 5 ∧ (G.level D 6).card = 4 ∧ (G.level D 7).card = 1)) :
    ∀ i : Fin 10, G.deg D (p i) = goal (G.level D 5).card i.castSucc := by
  let l := (G.level D 5).card
  let f (i : Fin 10) := G.deg D (p i)
  have small : l = 4 ∨ l = 5 := by unfold l;omega
  have point : ∀ i ∈ (univ : Finset (Fin 10)), goal l i.castSucc ≤ f i := by
    intro i _
    have a : 5 ≤ f i := low _ (p i).property
    have b : l ≤ i.val → 6 ≤ f i := by
      intro q
      by_contra fail
      have u : (Iic i).card ≤ (G.level D 5).card := by
        apply card_le_card_of_injOn (fun j => (p j : V))
        · intro j hj
          have jle : j ≤ i := mem_Iic.mp hj
          have c : f j ≤ f i := mono jle
          have d : 5 ≤ f j := low _ (p j).property
          exact mem_filter.mpr ⟨(p j).property,show f j = 5 by omega⟩
        intro j _ k _ e
        exact p.injective (Subtype.ext e)
      rw [Fin.card_Iic] at u
      unfold l at q
      omega
    have c : l = 5 → i.val = 9 → 7 ≤ f i := by
      intro h z
      unfold l at h
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (G.level D 7).card by omega)
      obtain ⟨k,g⟩ := mem_filter.mp hv
      have t := mono (show p.symm ⟨v,k⟩ ≤ i by
        apply Fin.le_def.mpr;omega)
      simpa only [Equiv.apply_symm_apply,g] using t
    unfold goal
    change (if i.val < l ∨ i.val = 10 then 5 else if l=5 ∧ i.val=9 then 7 else 6) ≤ f i
    split_ifs <;> omega
  have eq : ∑ i : Fin 10, f i = G.total D := by
    refine sum_bij (fun i _ => (p i : V)) (fun i _ => (p i).property) ?_ ?_ (fun _ _ => rfl)
    · intro i _ j _ e;exact p.injective (Subtype.ext e)
    intro v h
    exact ⟨p.symm ⟨v,h⟩,mem_univ _,by simp⟩
  have num : ∑ i : Fin 10, goal l i.castSucc = 56 := by
    rcases small with h|h <;> rw [h] <;> decide +kernel
  exact fun i => ((sum_eq_sum_iff_of_le point).mp (num.trans (eq.trans edges).symm) i
    (mem_univ _)).symm

omit [DecidableEq V] [Fintype V] in
theorem attach (p : Fin 10 ≃ D) {y : V} (out : y ∉ D) :
    ∃ f : I ↪ V, (∀ i : Fin 10, f i.castSucc = (p i : V)) ∧ f 10 = y ∧
      base.toFinset.map f = D := by
  let g : I → V := fun i => if h : i.val < 10 then (p ⟨i.val,h⟩ : V) else y
  have inj : Function.Injective g := by
    intro a b e
    unfold g at e
    split at e
    next ha =>
      split at e
      next hb =>
        have k : (⟨a.val,ha⟩ : Fin 10) = ⟨b.val,hb⟩ := p.injective (Subtype.ext e)
        exact Fin.ext (congrArg (fun z : Fin 10 => z.val) k)
      exact (out (e ▸ (p ⟨a.val,ha⟩).property)).elim
    split at e
    next hb => exact (out (e.symm ▸ (p ⟨b.val,hb⟩).property)).elim
    apply Fin.ext;omega
  let f : I ↪ V := ⟨g,inj⟩
  have e : ∀ i : Fin 10, f i.castSucc = (p i : V) := fun i => by simp [f,g,i.isLt]
  refine ⟨f,e,rfl,?_⟩
  ext a
  constructor
  · intro j
    obtain ⟨i,hi,rfl⟩ := mem_map.mp j
    let k : Fin 10 := ⟨_,(baseI i).mp hi⟩
    exact (show f i = (p k : V) from e k).symm ▸ (p k).property
  intro j
  let k := p.symm ⟨a,j⟩
  exact mem_map.mpr ⟨k.castSucc,(baseI _).mpr k.isLt,by simp [e,k]⟩

theorem real (reg : G.regular8) (n : Fintype.card V = 16) (bad : ¬G.packing) :
    ∃ (l : ℕ) (A : Graph I), (l = 4 ∨ l = 5) ∧ Valid l A := by
  obtain ⟨seven,eight,D,y,size,edges,low,hy,dy,ind,shape⟩ := G.sixteenShape reg n bad
  let l := (G.level D 5).card
  have sm : l = 4 ∨ l = 5 := by unfold l;omega
  obtain ⟨p,mono,lex⟩ := orderedKind (induced G D) (n:=10) ((Fintype.card_coe D).trans size)
    (fun x => G.deg D x)
  obtain ⟨f,e,ey,img⟩ := attach p hy
  have degs := orderedDegrees G p low edges mono shape
  have deg : ∀ i, G.deg D (f i) = goal l i := by
    intro i
    by_cases b : i.val < 10
    · let j : Fin 10 := ⟨i.val,b⟩
      change G.deg D (f j.castSucc) = goal l j.castSucc
      rw [e]
      exact degs j
    have it : i = 10 := Fin.ext (by change i.val = 10;omega)
    rw [it,ey,dy,goal,if_pos (Or.inr (by decide))]
  have lowmem : ∀ i : I, i.val < l → f i ∈ G.level D 5 := by
    intro i h
    apply mem_filter.mpr
    refine ⟨?_,by rw [deg];simp [goal,h]⟩
    rw [← img]
    exact mem_map.mpr ⟨i,(baseI i).mpr (by omega),rfl⟩
  refine ⟨l,restriction G f,sm,?_,?_,?_,?_,?_⟩
  · intro i
    rw [← degMap,img,deg]
  · intro i j hi hj
    exact ind _ (lowmem i hi) _ (lowmem j hj)
  · intro i j r lt jb rb ni nj eq prev
    let x : Fin 10 := ⟨i.val,lt_trans (show i.val < j.val from lt) jb⟩
    let w : Fin 10 := ⟨j.val,jb⟩
    let u : Fin 10 := ⟨r.val,rb⟩
    have xi : f i = (p x : V) := e x
    have wj : f j = (p w : V) := e w
    have ur : f r = (p u : V) := e u
    have k : G.deg D (p x) = G.deg D (p w) := by rw [← xi,← wj,deg,deg,eq]
    have rn : u ∈ rest x w := by
      exact mem_erase.mpr ⟨fun h => nj (congrArg Fin.castSucc h),mem_erase.mpr
        ⟨fun h => ni (congrArg Fin.castSucc h),mem_univ _⟩⟩
    change G.adj (f j) (f r) ≤ G.adj (f i) (f r)
    rw [xi,wj,ur]
    apply lex x w (show x.val < w.val from lt) k u rn
    intro a ha au
    obtain ⟨aw,h⟩ := mem_erase.mp ha
    have ax := (mem_erase.mp h).1
    have q := prev a.castSucc (show a.val < u.val from au)
      (fun z => ax (Fin.ext (congrArg (fun i : I => i.val) z))) (fun z => aw (Fin.ext (congrArg (fun i : I => i.val) z)))
    change G.adj (f i) (f a.castSucc) = G.adj (f j) (f a.castSucc) at q
    rw [xi,wj,e] at q
    exact q
  · intro S sz c
    refine seven (S.map f) (by rwa [card_map]) ⟨map_nonempty.mpr c.1,?_⟩
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
    rw [degMap]
    exact c.2 _ hi
  intro S sz
  have z := eight (S.map f) (by rwa [card_map])
  unfold Graph.total at z ⊢
  rw [sum_map] at z
  simp_rw [degMap] at z
  exact z

theorem order16 (reg : G.regular8) (n : Fintype.card V = 16) : G.internal := by
  apply (G.equivalence reg).mpr
  by_contra bad
  obtain ⟨l,A,h,v⟩ := real G reg n bad
  rcases h with rfl|rfl
  · exact no4 A v
  exact no5 A v

end BL.Eleven
