import BLBits
import Saturated
open Finset
namespace BL.Mask
open BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] {G : BL.Graph V}
variable {v : ℕ → V} {s : State} {L : Bool → Finset V} {m D e : ℕ} {p : Limits}

def triLab (x u y : V) (i : ℕ) := if i=0 then x else if i=1 then u else y

omit [Fintype V] in
theorem tri_marks (x u y : V) : marks (triLab x u y) 3 = {x,u,y} := by
  ext i
  simp only [marks,mem_image,mem_range,mem_insert,mem_singleton]
  constructor
  · rintro ⟨j,h,rfl⟩
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> simp [triLab]
  rintro (rfl|rfl|rfl)
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  exact ⟨2,by decide,rfl⟩

theorem tri_model {x u y : V} {A B : Finset V} {k : ℕ} (t : G.Triangle x u y A B)
    (a : A.card+1 = m+k) (b : B.card+2+k = m+e)
    (fa : G.excess D e A = -(2*(e : ℤ))) (fb : G.excess D e B = -2-4*(k:ℤ)) :
    Model G (root e k) (triLab x u y) (wings A B) m D e := by
  have eq : marks (triLab x u y) (root e k).n = {x,u,y} := tri_marks x u y
  have sep : ∀ z, Disjoint (wings A B z) ({x,u,y} : Finset V) := by
    intro z
    apply disjoint_left.mpr
    intro v hv h
    simp only [mem_insert,mem_singleton] at h
    cases z
    · obtain ⟨_,i,j,l⟩ := (t.parts v).mp hv
      rcases h with q|q|q <;> contradiction
    have d := t.outside
    change v ∈ B at hv
    rcases h with rfl|rfl|rfl <;> simp_all
  refine ⟨?_,?_,fun z => by rw [eq]; exact sep z,rfl,?_,?_,?_,?_,?_⟩
  · intro i hi j hj
    have h : i < 3 := mem_range.mp hi
    have l : j < 3 := mem_range.mp hj
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
      simp [triLab,t.xu,t.xy,t.uy,Ne.symm t.xu,Ne.symm t.xy,Ne.symm t.uy]
  · intro z
    rw [eq]
    ext v
    have d := t.outside
    cases z <;> simp only [wings, Bool.not_false, Bool.not_true, if_true,
      Bool.false_eq_true, if_false, mem_compl,mem_union,mem_insert,mem_singleton,t.parts]
    · by_cases s : v = x <;> by_cases q : v = u <;> by_cases l : v = y <;> simp_all
    simp [and_assoc]
  · intro z
    cases z <;> simp [State.a,root,wings] <;> omega
  · intro z
    cases z <;> simp [State.f,root,wings,fa,fb]
    omega
  · intro z i hi
    have f : triLab x u y i ∈ ({x,u,y} : Finset V) := by
      rw [← eq]; exact mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
    have r := t.contacts _ f
    change i < 3 at hi
    cases z <;> rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp [State.c,root,wings,r]
  · intro i j hi hj
    change i < 3 at hi
    change j < 3 at hj
    have ux := (G.sym u x).trans t.xuEdge
    have yx := (G.sym y x).trans t.xyEdge
    have yu := (G.sym y u).trans t.uyEdge
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
      simp [State.ad,root,triLab,t.xuEdge,t.xyEdge,t.uyEdge,G.loop,ux,yx,yu] <;> decide
  intro z
  cases z
  · exact t.da
  exact t.db

theorem least_root {S : Finset V} {k : ℕ} (reg : G.regular8) (bad : ¬G.packing)
    (ord : Fintype.card V = 2*m+e) (parity : e ≤ 1) (lb : 17 ≤ Fintype.card V)
    (o : G.LeastCore S) (size : Sᶜ.card = m+k) (q : G.cut S = 2*(m+k+6+D)) :
    Live G m D e (root e k) := by
  obtain ⟨x,hx,u,hu,y,hy,dy,t⟩ := G.triangleRoot reg (by omega) bad o
  have xy := t.xyEdge
  have uy := t.uyEdge
  have ux := t.xu.symm
  have f := t.contacts x (by simp)
  have g := t.contacts u (by simp)
  have ax := G.splitDeg reg S x
  have au := G.splitDeg reg S u
  have bx := sum_erase_add Sᶜ (G.adj x) hy
  have bu := sum_erase_add Sᶜ (G.adj u) hy
  have c := sum_erase_add S (G.adj u) hx
  rw [G.sym u x,t.xuEdge] at c
  have ex := G.eraseTotal S x hx
  have eu := G.eraseTotal _ u (mem_erase.mpr ⟨ux,hu⟩)
  have ey := G.eraseTotal _ y hy
  have s := card_add_card_compl S
  have b := G.balance reg Sᶜ
  rw [← G.cutSymm] at b
  have a := G.balance reg S
  have ca := card_erase_of_mem hy
  have cb := card_erase_of_mem (mem_erase.mpr ⟨ux,hu⟩)
  have cs := card_erase_of_mem hx
  refine ⟨_,_,tri_model t (by omega) (by omega) ?_ ?_⟩
  · unfold excess
    omega
  unfold deg at f g ax au ex eu
  unfold excess
  omega

/-- Four families, yielding seven concrete roots after parity.
    The second and last two families cover all branches formerly called ParamGap. -/
structure Closed : Prop where
  normal : ∀ e : ℕ, e ≤ 1 → Refuted ⟨9-(e:ℤ),0,0⟩ (root e 0)
  large : ∀ e : ℕ, e ≤ 1 → Refuted ⟨18-(e:ℤ),2,0⟩ (root e 0)
  shift : ∀ e : ℕ, e ≤ 1 → Refuted ⟨39-(e:ℤ),0,1⟩ (root e 1)
  short : Refuted ⟨18,-1,1⟩ (root 1 1)

theorem root_cases (h : Closed) (reg : G.regular8) (bad : ¬G.packing)
    (ord : Fintype.card V = 2*m+e) (parity : e ≤ 1)
    (lb : 17 ≤ Fintype.card V) (ub : Fintype.card V ≤ 105) : False := by
  obtain ⟨M,D,mx,mc,df⟩ := G.middleDeficit reg bad ord (by omega)
  obtain ⟨S,o⟩ := G.leastExists reg (by omega) bad
  obtain ⟨q,a,b⟩ := G.firstLow reg bad ord parity lb ub mx mc df o
  have B := G.nextLow reg bad ord parity lb mx mc df o
  have flat := G.flatTwo reg bad ord parity (by omega) mx mc df
  have useRoot (p : Limits) (k : ℕ) (size : Sᶜ.card = m+k)
      (lo : p.floor ≤ m) (de : (D : ℤ) ≤ e+p.extra)
      (rk : p.rank = k) (r : Refuted p (root e k)) : False := by
    have price (X : Finset V) (f : G.feasible X) :
        2*(m+6+D+p.rank) ≤ G.cut X := by
      have := G.scoreCut reg S
      have := G.scoreCut reg X
      have := o.best X f
      omega
    exact r G ⟨reg,bad,ord,parity,by omega,lo,de,price,flat,⟨M,mx,mc,df⟩⟩
      (least_root reg bad ord parity lb o size (by omega))
  by_cases shift : Sᶜ.card = m+1
  · by_cases high : 39 ≤ m+e
    · exact useRoot _ 1 shift (by dsimp;omega) (by dsimp;omega) rfl (h.shift e parity)
    have one : e = 1 := by omega
    subst e
    exact useRoot _ 1 shift (by dsimp;omega) (by dsimp;omega) rfl h.short
  by_cases small : D ≤ e
  · exact useRoot _ 0 (by omega) (by dsimp;omega) (by dsimp;omega) rfl (h.normal e parity)
  obtain ⟨X,size,ma⟩ := G.maximaAt (m-3) (by omega)
  have := card_add_card_compl X
  have j := G.jumpThree reg bad ord parity lb mx mc df ma (by omega)
  exact useRoot _ 0 (by omega) (by dsimp;omega) (by dsimp;omega) rfl (h.large e parity)

universe u

theorem toTarget (h : Closed) : BL.Target.{u} := by
  intro W f d H reg lb
  by_cases a : Fintype.card W = 16
  · exact BL.internal16 H reg a
  by_cases b : 106 ≤ Fintype.card W
  · exact BL.internal106 H reg b
  let v := (Fintype.equivFin W).symm
  have r := BL.numberedReg H reg v
  apply (H.equivalence reg).mpr
  apply BL.numberedBack H v
  by_contra bad
  let n := Fintype.card W
  have card : Fintype.card (Fin n) = n := Fintype.card_fin n
  exact root_cases (m:=n/2) (e:=n%2) h r bad
    (by change Fintype.card (Fin n) = _; omega) (by omega)
    (by change 17 ≤ Fintype.card (Fin n); unfold n at *;omega)
    (by change Fintype.card (Fin n) ≤ _; unfold n at *;omega)

end BL.Mask
