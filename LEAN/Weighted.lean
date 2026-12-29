import Excess
import Cross
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : BL.Graph V)
variable {S H K R A T : Finset V} {v : V} {t : ℕ}

theorem inactiveWeight (reg : G.regular8) (bad : ¬G.packing) (a : G.active H v)
    (j : R ⊆ H) (low : ∀ w ∈ R, G.deg H w = 5)
    (sub : T ⊆ H) (c : G.core T) (sep : Disjoint T R)
    (nv : v ∉ R) (zero : G.deg R v = 0)
    (size : 3 ≤ Hᶜ.card) (deficit : G.total Hᶜ + 12 + 2*t = 6*Hᶜ.card) :
    (1+t)*G.total R ≤ 2*R.card*t := by
  by_cases ne : R.Nonempty
  · have u : Hᶜ ∪ R ⊆ Tᶜ := by
      intro w hw
      apply mem_compl.mpr
      intro h
      rcases mem_union.mp hw with b|b
      · exact mem_compl.mp b (sub h)
      exact disjoint_left.mp sep h b
    have d := G.sparseMono (G.outside bad c) u
    have p : G.total R < 2*R.card := by
      by_contra! e
      exact G.cycleActivation reg bad a j ne nv zero low e (G.weakenDeg d)
    have dis : Disjoint Hᶜ R := disjoint_left.mpr fun _ l r => mem_compl.mp l (j r)
    have cap := G.sparse d (size.trans (card_le_card subset_union_left))
    have l : ∀ w ∈ R, G.deg Hᶜ w = 3 := by
      intro w hw
      have := G.splitDeg reg H w
      have := low w hw
      omega
    rw [G.unionTotal dis,card_union_of_disjoint dis,sum_congr rfl l] at cap
    simp at cap
    obtain ⟨k,e⟩ := G.twiceEdges R
    have y := Nat.mul_le_mul_right t (show G.total R + 2 ≤ 2*R.card by omega)
    rw [Nat.add_mul,one_mul,mul_comm t]
    rw [Nat.add_mul] at y
    omega
  simp [not_nonempty_iff_eq_empty.mp ne,total]

theorem weightedLayer (reg : G.regular8) (bad : ¬G.packing)
    (high : ∀ w ∈ H, 5 ≤ G.deg H w) (nk : K.Nonempty)
    (ac : ∀ w ∈ K, G.active H w)
    (size : 3 ≤ Hᶜ.card) (deficit : G.total Hᶜ + 12 + 2*t = 6*Hᶜ.card)
    (b : ∀ U, K ⊆ U → (∀ w ∈ U, G.Terminal H w) → G.total U ≤ 42 ∧ G.total U ≤ 2*U.card+20)
    (sub : K ⊆ S) (i : S ⊆ H) (low : ∀ w ∈ S, G.deg H w = 5) :
    (1+t)*G.total S ≤ 42+(2*S.card+20)*t := by
  have fix : ∀ w ∈ K, G.Terminal H w := fun w h =>
    ⟨(ac w h).1,(ac w h).2.1,(ac w h).2.2.toOptimal,(ac w h).2.2.core⟩
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases test : ∀ w ∈ S, G.Terminal H w
    · obtain ⟨p,q⟩ := b S sub test
      rw [add_mul,one_mul,mul_comm t]
      exact Nat.add_le_add p (Nat.mul_le_mul_right t q)
    push_neg at test
    obtain ⟨w,hw,no⟩ := test
    obtain ⟨v,hv⟩ := nk
    obtain ⟨T,t,ne,p⟩ := G.terminalOr reg bad (fix v hv) high (i hw) (low w hw) no
    have th := t.trans (erase_subset _ _)
    let U := S ∩ T
    let R := S \ U
    have j : U ⊆ S := inter_subset_left
    have q : K ⊆ U := by
      intro x hx
      refine mem_inter.mpr ⟨sub hx,?_⟩
      by_contra e
      have l : T ⊆ H.erase x := fun z hz =>
        mem_erase.mpr ⟨fun h => e (h ▸ hz),th hz⟩
      obtain ⟨z,hz,m⟩ := (fix x hx).opt.feasible.1 T l ne
      have := p z hz
      omega
    have less : U ⊂ S := ⟨j,fun a => (mem_erase.mp (t (mem_inter.mp (a hw)).2)).1 rfl⟩
    have h := ih _ less q (j.trans i) (fun x hx => low x (j hx))
    have r : R ⊆ S := sdiff_subset
    have sep : Disjoint T R := disjoint_left.mpr fun _ l k =>
      (mem_sdiff.mp k).2 (mem_inter.mpr ⟨r k,l⟩)
    have zero : ∀ x ∈ U, G.deg R x = 0 := by
      intro x hx
      apply sum_eq_zero
      intro y hy
      have e := G.simple x y
      by_contra a
      have xy : G.adj x y = 1 := by omega
      exact disjoint_left.mp sep (G.allNeighbors th (low _ (j hx)) (p _ (mem_inter.mp hx).2)
        (i (r hy)) ((G.sym y x).trans xy)) hy
    have ub := G.inactiveWeight reg bad (ac v hv) (r.trans i) (fun x hx => low _ (r hx))
      th ⟨ne,fun x hx => le_trans (by decide : 4 ≤ 5) (p x hx)⟩ sep
      (fun a => (mem_sdiff.mp a).2 (q hv)) (zero _ (q hv)) size deficit
    have eq : G.arcs U R = 0 := sum_eq_zero zero
    have a := G.arcsSplit j
    have l : R.card = S.card-U.card := card_sdiff j
    have := card_le_card j
    change G.total S = G.total U + G.total R + 2*G.arcs U R at a
    rw [a,eq,mul_zero,add_zero,mul_add]
    have card : 2*S.card+20 = 2*U.card+20+2*R.card := by omega
    rw [card,add_mul (2*U.card+20),← add_assoc]
    exact Nat.add_le_add h ub

def sharpLayer (H K : Finset V) :=
  ∀ U, K ⊆ U → (∀ w ∈ U, G.Terminal H w) → G.total U ≤ 42 ∧ G.total U ≤ 2*U.card+20

theorem weightedPrefix (reg : G.regular8) (bad : ¬G.packing) (o : G.LeastCore S)
    (f : G.Frame S K A) (eq : A.card+2 = S.card)
    (size : 3 ≤ (K ∪ A)ᶜ.card)
    (deficit : G.total (K ∪ A)ᶜ + 12 + 2*t = 6*(K ∪ A)ᶜ.card)
    (sharp : G.sharpLayer (K ∪ A) K)
    {P : Finset V} (sub : P ⊆ A) (loss : G.total A ≤ G.total (A \ P) + 6*P.card) :
    ∃ l ≤ P.card, G.arcs (K ∪ P) (A \ P) ≤ 9+l ∧
      (1+t)*(4*l+6) ≤ (1+t)*(6*(P.card-l)) + 42 + (2*l+26)*t := by
  let H := K ∪ A
  let L := P.filter (fun x => G.deg H x = 5)
  have i : L ⊆ P := filter_subset _ _
  have j := i.trans sub
  have sz := f.size
  have ac : ∀ w ∈ K, G.active H w := by
    intro w hw
    have u := f.fixed w hw
    refine ⟨u.mem,u.degree,u.opt,u.core,?_⟩
    intro R q r
    have d := card_erase_add_one u.mem
    rw [card_union_of_disjoint f.dis] at d
    have := o.least R q r
    unfold H
    omega
  have high : ∀ w ∈ H, 5 ≤ G.deg H w := by
    intro w h
    rcases mem_union.mp h with k|k
    · exact (f.fixed w k).degree.ge
    exact f.high w k
  have z : ∀ w ∈ K ∪ L, G.deg H w = 5 := by
    intro w hw
    rcases mem_union.mp hw with a|a
    · exact (f.fixed w a).degree
    exact (mem_filter.mp a).2
  have ub := G.weightedLayer reg bad high (card_pos.mp (by omega)) ac size deficit sharp
    subset_union_left (union_subset_union (Subset.refl K) j) z
  have d := f.dis.mono_right j
  have kd : ∀ v ∈ K, G.deg K v = 2 := by
    intro y hy
    have e := (f.fixed y hy).degree
    rw [G.degUnion f.dis,f.contacts y hy] at e
    omega
  have tk : G.total K = 6 := by
    unfold total
    rw [sum_congr rfl kd]
    simp [sz]
  have eqs : G.total (K ∪ L) = G.total K + G.total L + 2*G.arcs L K := G.unionTotal d
  rw [card_union_of_disjoint d,sz,show 2*(3+L.card)+20 = 2*L.card+26 by omega] at ub
  have lp := card_le_card i
  refine ⟨L.card,lp,?_,?_⟩
  · have b : 6*P.card ≤ G.arcs P H + L.card := by
      unfold arcs L
      rw [card_filter,← sum_add_distrib]
      calc
        _ = ∑ _x ∈ P, (6:ℕ) := by simp [mul_comm]
        _ ≤ _ := by
          apply sum_le_sum
          intro x hx
          have : 5 ≤ G.deg H x := f.high x (sub hx)
          split <;> omega
    unfold H at b
    rw [G.incidence sub f.dis] at b
    have a := G.arcsSplit sub
    have k := G.arcsLeft K (show Disjoint P (A \ P) from disjoint_sdiff_self_right)
    rw [union_sdiff_of_subset sub,G.nine sz f.contacts] at k
    rw [G.arcsLeft _ (f.dis.mono_right sub),G.arcsSwap K]
    omega
  have num : G.arcs L (K ∪ A) = 5*L.card := by
    have m : ∀ x ∈ L, G.deg (K ∪ A) x = 5 := fun _ h => (mem_filter.mp h).2
    unfold arcs
    rw [sum_congr rfl m]
    simp [mul_comm]
  have useL := G.incidence j f.dis
  have lossL := G.arcsSplit j
  have u := G.totalsMono (sdiff_subset_sdiff (Subset.refl A) i)
  have incidence : 4*L.card+6 ≤ 6*(P.card-L.card)+G.total (K ∪ L) := by omega
  have := Nat.mul_le_mul_left (1+t) incidence
  rw [Nat.mul_add (1+t) (6*(P.card-L.card))] at this
  omega

theorem lossNumerical {l p t : ℕ} (le : l ≤ p)
    (b : (1+t)*(4*l+6) ≤ (1+t)*(6*(p-l)) + 42 + (2*l+26)*t) :
    3*((p:ℤ)-l)+2 ≤ (3*((p:ℤ)-l)+10-l)*(t+2) := by
  have a : (1+(t:ℤ))*(4*l+6) ≤ (1+(t:ℤ))*(6*((p:ℤ)-l)) + 42 + (2*(l:ℤ)+26)*t := by
    rw [← Int.ofNat_sub le]
    exact_mod_cast b
  have eq : 2*((3*((p:ℤ)-l)+10-l)*(t+2)-(3*((p:ℤ)-l)+2)) =
      (1+(t:ℤ))*(6*((p:ℤ)-l)) + 42 + (2*(l:ℤ)+26)*t - (1+(t:ℤ))*(4*l+6) := by ring
  omega

set_option maxHeartbeats 1500000 in
theorem width105 (reg : G.regular8) (n : 106 ≤ Fintype.card V) (bad : ¬G.packing)
    {S : Finset V} (o : G.LeastCore S)
    {B R : Finset V} {F J : ℕ → Finset V} (p : G.PeelChain A F) (q : G.PeelChain B J)
    (part : (K ∪ A)ᶜ = B) (dis : Disjoint K A) (sub : R ⊆ B)
    (ka : ¬G.degenerate 3 (K ∪ A)) (kb : ¬G.degenerate 3 (K ∪ B))
    (thin : ∀ v ∈ K, G.deg (K ∪ B) v + G.deg K v ≤ 7)
    (sz : K.card = 3) (br : G.arcs B K = 9)
    (price : G.cut B + 2 = G.cut S)
    (moved : ∀ T ⊆ B \ R, G.total (B \ T) + 8*T.card ≤ G.total B)
    (highR : ∀ x ∈ R, 5 ≤ G.deg (K ∪ R) x)
    (fr : G.Frame S K A) (eq : A.card+2 = S.card) (sharp : G.sharpLayer (K ∪ A) K)
    (exR : ∀ L ⊆ R, (∀ x ∈ L, G.deg (K ∪ R) x = 5) →
      G.total L + 2*G.arcs L K ≤ 2*L.card+2*14) :
    False := by
  obtain ⟨i,hi,j,hj,z,w⟩ := G.gridCross bad p q ka kb thin
  let U := K ∪ F i
  have a := p.inside i
  have b := q.inside j
  have h : Disjoint (K ∪ A) B := by rw [← part];exact disjoint_compl_right
  have ub := h.mono_left (show U ⊆ K ∪ A from union_subset_union Subset.rfl a)
  have rb := h.mono_left (show A \ F i ⊆ K ∪ A from sdiff_subset.trans subset_union_right)
  have kr : Disjoint K R := (h.mono_left subset_union_left).mono_right sub
  have comp : Uᶜ = (A \ F i) ∪ B := by
    rw [← part]
    ext x
    have d : x ∈ K → x ∉ A := fun h => disjoint_left.mp dis h
    have k : x ∈ F i → x ∈ A := @a x
    simp only [U,mem_compl,mem_union,mem_sdiff]
    tauto
  have t := G.crossingSum reg b ub rb comp

  have y := G.transferWidth q sub moved kr highR exR hj
  have cost : ∀ T, G.feasible T → G.cut S ≤ G.cut T := by
    intro T ht
    have := o.best T ht
    have := G.scoreCut reg S
    have := G.scoreCut reg T
    omega
  rw [union_right_comm] at z
  rw [union_right_comm] at w
  have zc := cost _ (G.belowStrong reg bad z).1
  have wc := cost _ (w.elim (fun h => (G.belowStrong reg bad h).1)
    (fun h => (G.aboveStrong bad h).1))
  have uc : U.card = K.card + (F i).card := card_union_of_disjoint (dis.mono_right a)
  have count := card_union_of_disjoint (ub.mono_right b)
  change G.thresholdBelow (U ∪ J j) at z
  have zt := G.sparse z.1 (by omega)
  have u := G.balance reg (U ∪ J j)
  have r := G.arcsMono sub K
  obtain ⟨m,e⟩ := G.halfCut reg S
  obtain ⟨l,k,_⟩ := G.frameBounds reg (by omega) bad o e
  have := card_add_card_compl S
  change G.cut S ≤ G.cut (U ∪ J j) at zc
  change G.cut S ≤ G.cut (U ∪ (B \ J j)) at wc
  have tot := card_add_card_compl (K ∪ A)
  rw [part,card_union_of_disjoint dis] at tot
  have bal := G.balance reg B
  let d := m-(B.card+7)
  have size : 3 ≤ (K ∪ A)ᶜ.card := by rw [part];omega
  have defic : G.total (K ∪ A)ᶜ + 12 + 2*d = 6*(K ∪ A)ᶜ.card := by
    rw [part];unfold d;omega
  have loss := G.peelLoss p A Subset.rfl hi.le
  rw [inter_eq_right.mpr a] at loss
  obtain ⟨L,le,x,c⟩ := G.weightedPrefix reg bad o fr eq size defic sharp a loss
  change G.arcs U (A \ F i) ≤ _ at x
  let W := U ∪ (B \ J j)
  have ws : W.card = U.card + (B.card-(J j).card) := by
    rw [← card_sdiff b];exact card_union_of_disjoint (ub.mono_right sdiff_subset)
  have sum := card_add_card_compl W
  have cap (D : Finset V) : G.cut D ≤ 8*D.card := by
    have := G.balance reg D;omega
  have dw : 4 ≤ W.card ∧ 4 ≤ Wᶜ.card := by
    have := cap W
    have := cap Wᶜ
    have := G.cutSymm W
    change G.cut S ≤ G.cut W at wc
    omega
  have pen := (G.crossingPenalty reg bad w dw.1 dw.2).2
  change 2*(Wᶜ.card+5) ≤ G.cut (U ∪ (B \ J j)) at pen
  have jb := card_le_card b
  have h := lossNumerical le c
  have dfn : d+B.card+7 = m := by unfold d;omega
  exact BL.Cross.obstruction (by omega) (by omega) h (by omega) (by omega)

end BL.Graph
