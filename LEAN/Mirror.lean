import Frontier
open Finset BL.Graph BanLinial.Reflection BanLinial.Reflection.H97
namespace BL.Uniform
variable {U V : Type} [DecidableEq U] [DecidableEq V]
variable {p : U ↪ V} {s : Tables U} {t : Tables V}

structure Mirror (p : U ↪ V) (s : Tables U) (t : Tables V) : Prop where
  names : t.xs.toFinset = s.xs.toFinset.map p
  parity : t.ε = s.ε
  side : t.a = s.a
  deficit : t.f = s.f
  contact : ∀ z i, i ∈ s.xs.toFinset → t.contact z (p i) = s.contact z i
  edges : ∀ S ⊆ s.xs.toFinset, t.edges (S.map p) = s.edges S
  ex : ∀ z S, S ⊆ s.xs.toFinset → t.ex z (S.map p) = s.ex z S

theorem subMap (p : U ↪ V) (S T : Finset U) :
    (S \ T).map p = S.map p \ T.map p := by
  ext x
  constructor
  · intro j
    obtain ⟨i,k,rfl⟩ := mem_map.mp j
    simpa using k
  intro j
  obtain ⟨k,l⟩ := mem_sdiff.mp j
  obtain ⟨i,h,rfl⟩ := mem_map.mp k
  exact mem_map_of_mem p (mem_sdiff.mpr ⟨h,fun a => l (mem_map_of_mem p a)⟩)

def mapped (p : U ↪ V) (r : Row U) : Row V := ⟨r.z,r.d,r.mask.map p⟩
def send (p : U ↪ V) (r : Demand U) : Demand V :=
  ⟨r.enabled,fun z => (r.blocked z).map p⟩

theorem Mirror.next (m : Mirror p s t) (v : U) (r : Row U) :
    Mirror p (takeAt v s r) (takeAt (p v) t (mapped p r)) := by
  constructor
  · simp [takeAt,m.names]
  · exact m.parity
  · funext z; simp [takeAt,mapped,m.side]
  · funext z; simp [takeAt,mapped,m.deficit]
  · intro z i h
    change i ∈ (v :: s.xs).toFinset at h
    simp only [List.toFinset_cons,mem_insert] at h
    rcases h with rfl|a
    · simp [takeAt,mapped]
    simp [takeAt,mapped,m.contact z i a]
  · intro S h
    simp only [takeAt,List.toFinset_cons] at h
    have d := m.edges _ (eraseSub h)
    simp only [takeAt,mapped,← map_erase,← map_inter,card_map,d,mem_map]
    simp
  intro z S h
  simp only [takeAt,List.toFinset_cons] at h
  have d := m.ex z _ (eraseSub h)
  simp only [takeAt,mapped,← map_erase,← map_inter,card_map,d]
  simp

theorem recover (m : Mirror p s t) {req : Demand U} {row : Row V}
    (j : row ∈ options t (send p req)) :
    ∃ r ∈ options s req, row = mapped p r := by
  obtain ⟨z,hz,b⟩ := List.mem_flatMap.mp j
  obtain ⟨d,hd,b⟩ := List.mem_flatMap.mp b
  obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp b
  obtain ⟨masksQ,k⟩ := List.mem_filter.mp hQ
  have i := (masks_spec _ _).mp masksQ
  have n := i
  rw [m.names] at i
  obtain ⟨R,a,rfl⟩ := subset_map_iff.mp i
  refine ⟨⟨z,d,R⟩,List.mem_flatMap.mpr ⟨z,hz,List.mem_flatMap.mpr ⟨d,hd,
    List.mem_map.mpr ⟨R,List.mem_filter.mpr ⟨(masks_spec _ _).mpr a,?_⟩,rfl⟩⟩⟩,rfl⟩
  simp only [keep,send,Bool.and_eq_true,decide_eq_true_eq,← map_inter,card_map,
    m.deficit,m.side,m.parity] at k ⊢
  obtain ⟨⟨enabled,non,cap,lo,up,other,rest⟩,tst⟩ := k
  have raw := (test_spec _ _ _ _ _ _ _ _ _ n).mp tst
  refine ⟨⟨enabled,?_,?_,lo,up,other,rest⟩,(test_spec _ _ _ _ _ _ _ _ _ a).mpr ?_⟩
  · intro e;rw [e,map_empty] at non;contradiction
  · intro x hx
    rw [← m.contact z x (a hx)]
    exact cap _ (mem_map_of_mem p hx)
  intro S sub
  have b := raw (S.map p) (by rw [m.names];exact map_subset_map.mpr sub)
  rwa [← map_inter,card_map,card_map,card_map,m.edges _ sub,m.ex _ _ sub,m.ex _ _ sub] at b


theorem pins (m : Mirror p s t) {S : Finset U} {z : Bool} (k : S ⊆ s.xs.toFinset)
    (h : pinned s z S) : pinned t z (S.map p) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  rw [m.contact _ _ (k hi),m.edges _ k,← map_erase,m.edges _ ((erase_subset _ _).trans k)]
  exact h _ hi

theorem force (m : Mirror p s t) {S : Finset U} {z : Bool} (k : S ⊆ s.xs.toFinset)
    (h : forceTest s z S) : forceTest t z (S.map p) := by
  unfold forceTest sizeShift at *
  simp only [card_map,m.side,m.parity,m.names,← subMap,m.ex _ _ k,
    m.ex _ _ (sdiff_subset (s:=s.xs.toFinset) (t:=S))]
  exact h

def hint (p : U ↪ V) : Hint U → Hint V
  | .stop => .stop
  | .cap z S => .cap z (S.map p)
  | .smallSet S => .smallSet (S.map p)
  | .dense S => .dense (S.map p)
  | .rest z => .rest z
  | .one z S W => .one z (S.map p) (W.map p)
  | .both S => .both (S.map p)

def verdict (p : U ↪ V) : Verdict U → Verdict V
  | .reject => .reject
  | .branch req => .branch (send p req)
  | .unknown => .unknown

theorem inspect (m : Mirror p s t) (h : Hint U) (good : inspectHint s h ≠ .unknown) :
    inspectHint t (hint p h) = verdict p (inspectHint s h) := by
  have sub (S : Finset U) (k : S ⊆ s.xs.toFinset) : S.map p ⊆ t.xs.toFinset := by
    rw [m.names];exact map_subset_map.mpr k
  cases h with
  | stop => exact (good rfl).elim
  | rest z =>
    simp [hint,inspectHint,verdict,send,single]
  | cap z S =>
    simp only [hint,inspectHint] at good ⊢
    split at good
    next k =>
      rw [if_pos k,if_pos]
      · rfl
      refine ⟨sub S k.1,?_⟩
      rw [m.ex _ _ k.1,m.parity,sizeShift,card_map,m.side]
      exact k.2
    exact (good rfl).elim
  | smallSet S =>
    simp only [hint,inspectHint] at good ⊢
    split at good
    next k =>
      rw [if_pos k,if_pos]
      · rfl
      refine ⟨sub S k.1,?_⟩
      rw [m.edges _ k.1,m.parity,card_map]
      exact k.2
    exact (good rfl).elim
  | dense S =>
    simp only [hint,inspectHint] at good ⊢
    split at good
    next k =>
      rw [if_pos k,if_pos]
      · rfl
      refine ⟨sub S k.1,map_nonempty.mpr k.2.1,by rw [card_map,m.parity];exact k.2.2.1,?_⟩
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      rw [m.edges _ k.1,← map_erase,m.edges _ ((erase_subset _ _).trans k.1)]
      exact k.2.2.2 _ hi
    exact (good rfl).elim
  | one z S W =>
    simp only [hint,inspectHint] at good ⊢
    split at good
    next k =>
      rw [if_pos k,if_pos]
      · rfl
      exact ⟨sub S k.1,map_subset_map.mpr k.2.1,pins m (k.2.1.trans k.1) k.2.2.1,
        force m k.1 k.2.2.2⟩
    exact (good rfl).elim
  | both S =>
    simp only [hint,inspectHint] at good ⊢
    split at good
    next k =>
      rw [if_pos k,if_pos]
      · rw [m.names,← subMap]
        simp [verdict,double,send,apply_ite (fun W => Finset.map p W)]
      refine ⟨sub S k.1,pins m k.1 k.2.1,?_⟩
      rw [m.names,← subMap]
      exact pins m sdiff_subset k.2.2
    exact (good rfl).elim

def Projects (s : Tables U) := ∃ (n : ℕ) (p : U ↪ Fin n) (t : Tables (Fin n)),
    Mirror p s t ∧ Possible t

theorem cover (fresh : Tables U → U) (supply : Tables U → Hint U)
    (s : Tables U) (cs : List (Tables U)) (hs : indexedStep fresh supply s = some cs)
    (live : Projects s) : ∃ c ∈ cs, Projects c := by
  obtain ⟨n,p,t,m,H,m',D',e',M,r,mx,mc,df,hg,L,u,d⟩ := live
  unfold indexedStep at hs
  split at hs
  · contradiction
  next v =>
    unfold successors at hs
    split at hs
    next ok =>
      have large : ∀ z, 4 ≤ (L z).card := by
        apply H.sizeGuard r u
        simp only [safeSize,decide_eq_true_eq] at ok
        rw [m.parity,m.side]
        intro z;cases z
        · exact ok.1
        exact ok.2
      have h := H.inspectSound r u large mx mc df d (hint p (supply s))
      have good : inspectHint s (supply s) ≠ .unknown := by
        intro a;simp [a] at hs
      rw [inspect m _ good] at h
      cases a : inspectHint s (supply s) with
      | unknown => exact (good a).elim
      | reject => rw [a] at h; exact False.elim h
      | branch req =>
        rw [a] at h
        have ne : p (fresh s) ∉ t.xs.toFinset := by simp [m.names,v]
        obtain ⟨row,j,b⟩ := H.relabelChild r mx mc df u large d hg
          (show H.Answer t L (send p req) from h) ne
        obtain ⟨k,w,rfl⟩ := recover m j
        simp only [a,Option.some.injEq] at hs
        rw [← hs]
        exact ⟨_,List.mem_flatMap.mpr ⟨fresh s,by simp,List.mem_map.mpr ⟨k,w,rfl⟩⟩,
          n,p,_,m.next (fresh s) k,b⟩
    contradiction

theorem mirrorIso {b : Tables U} {σ : Equiv.Perm U} (m : Mirror p s t)
    (h : matchesTable σ s b) : Mirror (σ.toEmbedding.trans p) b t := by
  have inv (T : Finset U) : renamed σ (T.map σ.toEmbedding) = T := by
    ext x; simp [memRen]
  have sub (T : Finset U) (j : T ⊆ b.xs.toFinset) : T.map σ.toEmbedding ⊆ s.xs.toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    have := j hi
    rw [h.2.1,memRen] at this
    exact this
  refine ⟨?_,m.parity.trans h.1.symm,?_,?_,?_,?_,?_⟩
  · rw [m.names,h.2.1,← map_map]
    have eq : (renamed σ s.xs.toFinset).map σ.toEmbedding = s.xs.toFinset := by
      ext x;simp [mem_map_equiv]
    rw [eq]
  · rw [m.side];exact funext (fun z => (matchesAll h z).1.symm)
  · rw [m.deficit];exact funext (fun z => (matchesAll h z).2.1.symm)
  · intro z i j
    have q := (matchesAll h z).2.2.1 i j
    rw [h.2.1,memRen] at j
    exact (m.contact z _ j).trans q.symm
  · intro T j
    have a := sub T j
    have q := ((matchesAll h false).2.2.2 _ (mem_powerset.mpr a)).1
    rw [inv] at q
    rw [← map_map,m.edges _ a,q]
  intro z T j
  have a := sub T j
  have q := ((matchesAll h z).2.2.2 _ (mem_powerset.mpr a)).2
  rw [inv] at q
  rw [← map_map,m.ex _ _ a,q]

theorem uniformCover [Fintype U] (fresh : Tables U → U) (supply : Tables U → Hint U)
    (keep : Tables U → Bool) (perms : Tables U → List (Equiv.Perm U))
    (s : Tables U) (ds : List (Tables U)) (hs : reduced fresh supply keep perms s = some ds)
    (live : Projects s) : ∃ b ∈ ds, Projects b := by
  unfold reduced at hs
  cases hstep : indexedStep fresh supply s with
  | none => simp [hstep] at hs
  | some cs =>
    obtain ⟨c,i,h⟩ := cover fresh supply s cs hstep live
    simp only [hstep,Option.bind_eq_bind,Option.bind] at hs
    simp only [trim] at hs
    split at hs
    next v =>
      simp only [Option.some.injEq] at hs
      rw [← hs]
      have a := List.all_eq_true.mp v c i
      simp only [Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at a
      rcases a with k|⟨b,j,σ,_,e⟩
      · exact ⟨c,List.mem_filter.mpr ⟨i,k⟩,h⟩
      obtain ⟨n,p,t,m,w⟩ := h
      exact ⟨b,j,n,_,t,mirrorIso m e,w⟩
    contradiction

abbrev Label := Fin 15
abbrev State := Tables Label

def seed (e : ℕ) : State := rootTable 0 1 2 e

theorem threeNames {n : ℕ} (size : 15 ≤ n) (x u y : Fin n)
    (xu : x ≠ u) (xy : x ≠ y) (uy : u ≠ y) :
    ∃ p : Label ↪ Fin n, p 0 = x ∧ p 1 = u ∧ p 2 = y := by
  let f : Label ↪ Fin n := ⟨fun i => ⟨i.val,lt_of_lt_of_le i.isLt size⟩,
    fun _ _ h => Fin.ext (congrArg (fun z : Fin n => z.val) h)⟩
  let g := f.trans (Equiv.swap (f 0) x).toEmbedding
  have g0 : g 0 = x := Equiv.swap_apply_left (f 0) x
  let h := g.trans (Equiv.swap (g 1) u).toEmbedding
  have h1 : h 1 = u := Equiv.swap_apply_left (g 1) u
  have h0 : h 0 = x :=
    (Equiv.swap_apply_of_ne_of_ne (g.injective.ne (by decide : (0:Label) ≠ 1))
      (show g 0 ≠ u by rwa [g0])).trans g0
  let p := h.trans (Equiv.swap (h 2) y).toEmbedding
  refine ⟨p,?_,?_,Equiv.swap_apply_left (h 2) y⟩
  · exact (Equiv.swap_apply_of_ne_of_ne (h.injective.ne (by decide : (0:Label) ≠ 2))
      (show h 0 ≠ y by rwa [h0])).trans h0
  exact (Equiv.swap_apply_of_ne_of_ne (h.injective.ne (by decide : (1:Label) ≠ 2))
      (show h 1 ≠ y by rwa [h1])).trans h1

theorem projectRoot {n : ℕ} (size : 15 ≤ n) (live : TriangleLive n) :
    Projects (seed (n%2)) := by
  obtain ⟨x,u,y,xu,xy,uy,r⟩ := live
  obtain ⟨p,i,j,k⟩ := threeNames size x u y xu xy uy
  refine ⟨n,p,_,?_,r⟩
  constructor
  · simp [rootTable,seed,i,j,k]
  · rfl
  · rfl
  · rfl
  · intros;rfl
  · intro S _; simp [rootTable,seed]
  intro z S _; simp [rootTable,seed]

structure Instructions where
  fresh : State → Label
  supply : State → Hint Label
  keep : State → Bool
  perms : State → List (Equiv.Perm Label)
  fuel : ℕ

def checkRoot (a : Instructions) (e : ℕ) :=
  closed (reduced a.fresh a.supply a.keep a.perms) a.fuel (seed e)

theorem rootSound (a : Instructions) (e : ℕ) (u : checkRoot a e = true) :
    ¬Projects (seed e) :=
  closed_sound _ Projects (uniformCover a.fresh a.supply a.keep a.perms) _ _ u

theorem twoRoots {n : ℕ} (size : 27 ≤ n) (even odd : Instructions)
    (a : checkRoot even 0 = true) (b : checkRoot odd 1 = true) :
    ¬TriangleLive n := by
  intro t
  have r := projectRoot (by omega : 15 ≤ n) t
  rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with z|z
  · rw [z] at r; exact rootSound _ _ a r
  rw [z] at r
  exact rootSound _ _ b r

end BL.Uniform
