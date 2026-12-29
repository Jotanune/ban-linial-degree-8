import Symmetry
import Population
open Finset BanLinial.Reflection BanLinial.Reflection.H97
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)
variable {m e D : ℕ}

omit [DecidableEq V] in
theorem maximaAt (k : ℕ) (u : k ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = k ∧ G.Maximal S := by
  obtain ⟨A,_,a⟩ := exists_subset_card_eq (show k ≤ (univ : Finset V).card by simpa)
  obtain ⟨S,j,mx⟩ := G.maxExists A
  exact ⟨S,j.trans a,mx⟩

theorem middleDeficit (h : G.regular8) (hn : ¬G.packing)
    (ord : Fintype.card V = 2*m+e) (lb : 3 ≤ m) :
    ∃ (M : Finset V) (D : ℕ), G.Maximal M ∧ M.card = m ∧
      G.total M + 12 + 2*D = 6*M.card := by
  obtain ⟨M,k,mx⟩ := G.maximaAt m (by omega)
  have a := card_add_card_compl M
  have b := G.basicSmall h hn M (by omega) (by omega)
  obtain ⟨w,q⟩ := G.twiceEdges M
  exact ⟨M,3*M.card-6-w,mx,k,by omega⟩

theorem lowAtLevel (h : G.regular8) (hn : ¬G.packing) {S : Finset V}
    (mx : G.Maximal S) (l : 3 ≤ S.card) (a : S.card + 2 ≤ Sᶜ.card)
    (b : Sᶜ.card ≤ S.card + 5) : ∃ x ∈ Sᶜ, G.deg Sᶜ x = 5 := by
  have s := G.basicSmall h hn S l (by omega)
  have j := G.balance h S
  have k := G.balance h Sᶜ
  rw [← G.cutSymm] at k
  by_contra v
  have t : (∑ _x ∈ Sᶜ, 6) ≤ G.total Sᶜ := by
    apply sum_le_sum
    intro x hx
    have := G.largeMinFive h hn mx a x hx
    have ne : G.deg Sᶜ x ≠ 5 := fun d => v ⟨x,hx,d⟩
    omega
  simp at t
  omega

theorem fullStep (h : G.regular8) (hn : ¬G.packing) {S T : Finset V}
    (mx : G.Maximal S) (mt : G.Maximal T) (k : T.card = S.card+1)
    (l : 3 ≤ S.card) (a : S.card + 2 ≤ Sᶜ.card) (b : Sᶜ.card ≤ S.card + 5) :
    G.total T = G.total S + 6 := by
  obtain ⟨x,hx,c⟩ := G.lowAtLevel h hn mx l a b
  have q := mt (insert x S) ((card_insert_of_not_mem (mem_compl.mp hx)).trans k.symm)
  rw [G.insertTotal _ _ (mem_compl.mp hx)] at q
  have := G.splitDeg h S x
  have e₁ := card_add_card_compl T
  have e₂ := card_add_card_compl S
  have w := G.stepBound h hn mx k (by omega)
  omega

theorem flatTwo (h : G.regular8) (hn : ¬G.packing)
    (ord : Fintype.card V = 2*m+e) (parity : e ≤ 1) (lb : 5 ≤ m)
    {M : Finset V} (mx : G.Maximal M) (mc : M.card = m)
    (df : G.total M + 12 + 2*D = 6*M.card) :
    ∃ J, G.Maximal J ∧ J.card+2=m ∧ G.total J + 12 + 2*D = 6*J.card := by
  obtain ⟨A,j,ma⟩ := G.maximaAt (m-1) (by omega)
  obtain ⟨B,k,mb⟩ := G.maximaAt (m-2) (by omega)
  have a := card_add_card_compl A
  have b := card_add_card_compl B
  have v := G.fullStep h hn ma mx (by omega) (by omega) (by omega) (by omega)
  have w := G.fullStep h hn mb ma (by omega) (by omega) (by omega) (by omega)
  exact ⟨B,mb,by omega,by omega⟩

theorem leastBound (h : G.regular8) (n : 16 ≤ Fintype.card V) (hn : ¬G.packing)
    (ord : Fintype.card V = 2*m+e)
    {M : Finset V} (mx : G.Maximal M) (mc : M.card = m)
    (df : G.total M + 12 + 2*D = 6*M.card)
    {S : Finset V} (o : G.LeastCore S) :
    2*(Sᶜ.card + 6 + D) ≤ G.cut S := by
  obtain ⟨q,cq⟩ := G.halfCut h S
  have a := (G.frameBounds h n hn o cq).1
  have c := card_add_card_compl S
  have b := G.balance h Sᶜ
  rw [← G.cutSymm] at b
  have := G.propagate mx (G.outside hn o.core) (by omega)
  omega

/-- Only conditional P40 data, no additional flatness hypothesis. -/
theorem rootGivenParameters (h : G.regular8) (hn : ¬G.packing)
    (ord : Fintype.card V = 2*m+e) (parity : e ≤ 1) (lb : 27 ≤ Fintype.card V)
    {M S : Finset V} (mx : G.Maximal M) (mc : M.card = m)
    (df : G.total M + 12 + 2*D = 6*M.card) (o : G.LeastCore S)
    (smallD : D ≤ e) (q : G.cut S = 2*(m+6+D)) :
    ∃ x u y : V, x ≠ u ∧ x ≠ y ∧ u ≠ y ∧ Possible (rootTable x u y e) := by
  have n : 16 ≤ Fintype.card V := by omega
  have k := G.leastBound h n hn ord mx mc df o
  have c := card_add_card_compl S
  have a := (G.frameBounds h n hn o q).1
  have flat := G.flatTwo h hn ord parity (by omega) mx mc df
  have r : G.RangeData m D e := ⟨h,hn,ord,parity,by omega,smallD,flat⟩
  obtain ⟨x,u,y,A,B,t,b,j⟩ := G.rootFromCut r o (by omega) q
  refine ⟨x,u,y,t.xu,t.xy,t.uy,G,m,D,e,M,r,mx,mc,df,b,wings A B,j,?_⟩
  intro z
  cases z
  · exact t.da
  exact t.db

theorem residualLarge (h : G.regular8) (hn : ¬G.packing)
    (ord : Fintype.card V = 2*m+e) (parity : e ≤ 1) (lb : 27 ≤ Fintype.card V) :
    (∃ (M S : Finset V) (D : ℕ), G.Maximal M ∧ M.card = m ∧
      G.total M + 12 + 2*D = 6*M.card ∧ G.Fewest S ∧
      (e < D ∨ 2*(m+6+D) < G.cut S)) ∨
    (∃ x u y : V, x ≠ u ∧ x ≠ y ∧ u ≠ y ∧ Possible (rootTable x u y e)) := by
  have n : 16 ≤ Fintype.card V := by omega
  obtain ⟨S,o⟩ := G.fewestExists h n hn
  obtain ⟨M,D,mx,mc,df⟩ := G.middleDeficit h hn ord (by omega)
  by_cases a : e < D ∨ 2*(m+6+D) < G.cut S
  · exact .inl ⟨M,S,D,mx,mc,df,o,a⟩
  have k := G.leastBound h n hn ord mx mc df o.toLeastCore
  have c := card_add_card_compl S
  obtain ⟨q,cq⟩ := G.halfCut h S
  have b := (G.frameBounds h n hn o.toLeastCore cq).1
  exact .inr (G.rootGivenParameters h hn ord parity lb mx mc df o.toLeastCore
    (by omega) (by omega))
end BL.Graph
