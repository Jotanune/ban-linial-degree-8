import BLMachine
import Parameters
import Pruning
open Finset BanLinial.Reflection.H97
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)
variable {m D e : ℕ}

/-- The two middle parameters and the genuine middle maximum are retained.
The lower bound on the order is seventeen. -/
structure P10RangeData (m D e : ℕ) : Prop where
  reg : G.regular8
  bad : ¬G.packing
  ord : Fintype.card V = 2*m+e
  parity : e ≤ 1
  lb : 9 ≤ m+e
  de : D ≤ e
  flat : ∃ J, G.Maximal J ∧ J.card + 2 = m ∧ G.total J + 12 + 2*D = 6*J.card
  mid : ∃ M, G.Maximal M ∧ M.card = m ∧ G.total M + 12 + 2*D = 6*M.card

def P10Possible (g : Tables V) : Prop :=
  ∃ (H : BL.Graph V) (m D e : ℕ), H.P10RangeData m D e ∧ H.Live m D e g

theorem p10RootFromCut {m D e : ℕ} (r : G.P10RangeData m D e)
    {S : Finset V} (o : G.LeastCore S) (k : S.card = m+e) (q : G.cut S = 2*(m+6+D)) :
    ∃ x u y A B, G.Triangle x u y A B ∧ Normalized (rootTable x u y e) ∧
      G.Encodes (rootTable x u y e) (wings A B) m D e := by
  have n : 16 ≤ Fintype.card V := by
    have := r.ord
    have := r.lb
    have := r.parity
    omega
  obtain ⟨x,hx,u,hu,y,hy,dy,t⟩ := G.triangleRoot r.reg n r.bad o
  have xy := t.xyEdge
  have uy := t.uyEdge
  have ux := t.xu.symm
  have f := t.contacts x (by simp)
  have g := t.contacts u (by simp)
  have ax := G.splitDeg r.reg S x
  have au := G.splitDeg r.reg S u
  have bx := sum_erase_add Sᶜ (G.adj x) hy
  have bu := sum_erase_add Sᶜ (G.adj u) hy
  have c := sum_erase_add S (G.adj u) hx
  rw [G.sym u x,t.xuEdge] at c
  have ex := G.eraseTotal S x hx
  have eu := G.eraseTotal _ u (mem_erase.mpr ⟨ux,hu⟩)
  have ey := G.eraseTotal _ y hy
  have s := card_add_card_compl S
  have b := G.balance r.reg Sᶜ
  rw [← G.cutSymm] at b
  have a := G.balance r.reg S
  have ca := card_erase_of_mem hy
  have cb := card_erase_of_mem (mem_erase.mpr ⟨ux,hu⟩)
  have cs := card_erase_of_mem hx
  have ord := r.ord
  have lb := r.lb
  have par := r.parity
  refine ⟨x,u,y,_,_,t,rootNormal x u y r.parity,G.triEncoding t (by omega) (by omega) ?_ ?_⟩
  · unfold excess
    omega
  unfold deg at f g ax au ex eu
  unfold excess
  omega

theorem p10RootGivenParameters (h : G.regular8) (hn : ¬G.packing)
    (ord : Fintype.card V = 2*m+e) (parity : e ≤ 1) (lb : 17 ≤ Fintype.card V)
    {M S : Finset V} (mx : G.Maximal M) (mc : M.card = m)
    (df : G.total M + 12 + 2*D = 6*M.card) (o : G.LeastCore S)
    (smallD : D ≤ e) (q : G.cut S = 2*(m+6+D)) :
    ∃ x u y : V, x ≠ u ∧ x ≠ y ∧ u ≠ y ∧ P10Possible (rootTable x u y e) := by
  have n : 16 ≤ Fintype.card V := by omega
  have k := G.leastBound h n hn ord mx mc df o
  have c := card_add_card_compl S
  have a := (G.frameBounds h n hn o q).1
  have flat := G.flatTwo h hn ord parity (by omega) mx mc df
  have r : G.P10RangeData m D e := ⟨h,hn,ord,parity,by omega,smallD,flat,M,mx,mc,df⟩
  obtain ⟨x,u,y,A,B,t,b,j⟩ := G.p10RootFromCut r o (by omega) q
  refine ⟨x,u,y,t.xu,t.xy,t.uy,G,m,D,e,r,b,wings A B,j,?_⟩
  intro z
  cases z
  · exact t.da
  exact t.db

theorem p10SmallRoot (h : G.regular8) (hn : ¬G.packing)
    (ord : Fintype.card V = 2*m+e) (parity : e ≤ 1) (lb : 17 ≤ Fintype.card V)
    (ub : Fintype.card V ≤ 26) :
    ∃ x u y : V, x ≠ u ∧ x ≠ y ∧ u ≠ y ∧ P10Possible (rootTable x u y e) := by
  obtain ⟨S,o⟩ := G.leastExists h (by omega) hn
  obtain ⟨M,D,mx,mc,df⟩ := G.middleDeficit h hn ord (by omega)
  obtain ⟨de,q⟩ := G.smallParameters h hn ord parity lb ub mx mc df o
  exact G.p10RootGivenParameters h hn ord parity lb mx mc df o de q

omit [DecidableEq V] in
theorem p10RangeRen (p : Equiv.Perm V) (r : G.P10RangeData m D e) :
    (G.relabel p).P10RangeData m D e := by
  obtain ⟨J,mx,j,f⟩ := r.flat
  obtain ⟨M,my,k,g⟩ := r.mid
  exact ⟨G.regRen p r.reg,G.badRen p r.bad,r.ord,r.parity,r.lb,r.de,
    ⟨_,G.maxRen p mx,by simpa using j,by simpa using f⟩,
    _,G.maxRen p my,by simpa using k,by simpa using g⟩

def p10Surplus (k ε t : ℤ) : ℤ :=
  surplus ε t + max (p10Fix (k+t)) (p10Fix (k+ε-t))

theorem p10FixNonneg (x : ℤ) : 0 ≤ p10Fix x := by
  unfold p10Fix
  split_ifs <;> omega

theorem p10FixAnti {x y : ℤ} (le : x ≤ y) : p10Fix y ≤ p10Fix x := by
  unfold p10Fix
  split_ifs <;> omega

omit [Fintype V] in
theorem p10Tiny {S : Finset V} (tiny : S.card ≤ 2) {k : ℤ} (bound : k ≤ S.card) :
    (G.total S : ℤ) - 6*S.card + 12 ≤ 2 * p10Fix k := by
  have b := p10FixAnti bound
  have a := G.completeBound S
  have c : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases c with c|c|c <;> rw [c] at a b ⊢ <;> norm_num [p10Fix] at a b ⊢ <;> omega

theorem p10CapBound (r : G.P10RangeData m D e) {k : ℤ} (bound : k ≤ m)
    (S : Finset V) :
    G.excess D e S ≤ 2 * p10Surplus k e ((S.card : ℤ)-m) := by
  obtain ⟨J,mx,jc,flat⟩ := r.flat
  have c := card_add_card_compl S
  have ord := r.ord
  have lb := r.lb
  have p := r.parity
  have de := r.de
  unfold p10Surplus
  by_cases a : 3 ≤ S.card
  · by_cases b : 3 ≤ Sᶜ.card
    · have h := G.capBound r.reg r.bad ord p de mx jc flat S a b
      have := p10FixNonneg (k+((S.card : ℤ)-m))
      omega
    have y := G.p10Tiny (S:=Sᶜ) (k:=k+e-((S.card : ℤ)-m)) (by omega) (by omega)
    have f := G.balance r.reg S
    have g := G.balance r.reg Sᶜ
    rw [← G.cutSymm] at g
    unfold excess surplus
    split <;> omega
  have y := G.p10Tiny (S:=S) (k:=k+((S.card : ℤ)-m)) (by omega) (by omega)
  unfold excess surplus
  split <;> omega

theorem p10SmallBound (r : G.P10RangeData m D e) {k : ℤ} (bound : k ≤ m)
    {S : Finset V} (size : 3 ≤ S.card) :
    (G.total S : ℤ) - 6*S.card + 12 ≤ 2 * p10Small k e S.card := by
  have c := card_add_card_compl S
  have ord := r.ord
  unfold p10Small
  have h := p10FixNonneg (2*k+e-S.card)
  by_cases a : S.card ≤ Sᶜ.card
  · have := G.basicSmall r.reg r.bad S size a
    omega
  have f := G.balance r.reg S
  have g := G.balance r.reg Sᶜ
  rw [← G.cutSymm] at g
  by_cases b : 3 ≤ Sᶜ.card
  · have := G.basicSmall r.reg r.bad Sᶜ b (by rw [compl_compl];omega)
    omega
  have y := G.p10Tiny (S:=Sᶜ) (k:=2*k+e-S.card) (by omega) (by omega)
  omega

end BL.Graph
