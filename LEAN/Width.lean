import Grid
open Finset
namespace BL.Graph
variable {V : Type} [DecidableEq V] (G : BL.Graph V)
variable {A K P L : Finset V} {d c : ℕ}

def arcs (X Y : Finset V) := ∑ x ∈ X, G.deg Y x

omit [DecidableEq V] in
theorem arcsSwap (X Y : Finset V) : G.arcs X Y = G.arcs Y X := by
  unfold arcs deg
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => G.sym y x

theorem arcsAdd (X : Finset V) (h : Disjoint A K) :
    G.arcs X (A ∪ K) = G.arcs X A + G.arcs X K := by
  unfold arcs
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => G.degUnion h _

theorem arcsLeft (X : Finset V) (h : Disjoint A K) :
    G.arcs (A ∪ K) X = G.arcs A X + G.arcs K X := sum_union h

omit [DecidableEq V] in
theorem arcsMono {X Y : Finset V} (h : X ⊆ Y) (A : Finset V) :
    G.arcs X A ≤ G.arcs Y A :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

theorem arcsSplit (sub : P ⊆ A) :
    G.total A = G.total P + G.total (A \ P) + 2 * G.arcs P (A \ P) := by
  have t := G.unionTotal (show Disjoint P (A \ P) from disjoint_sdiff_self_right)
  rw [union_sdiff_of_subset sub] at t
  rw [G.arcsSwap]
  exact t

omit [DecidableEq V] in
theorem totalsMono {U W : Finset V} (i : U ⊆ W) : G.total U ≤ G.total W :=
  (sum_le_sum (fun x _ => G.monoDeg i x)).trans (G.arcsMono i W)

theorem incidence (sub : P ⊆ A) (dis : Disjoint K A) :
    G.arcs P (K ∪ A) = G.arcs P K + G.total P + G.arcs P (A \ P) := by
  rw [G.arcsAdd _ dis,add_assoc]
  have z := G.arcsAdd P (show Disjoint P (A \ P) from disjoint_sdiff_self_right)
  rw [union_sdiff_of_subset sub] at z
  exact congrArg (G.arcs P K + ·) z

theorem peelLoss {F : ℕ → Finset V} (p : G.PeelChain A F)
    (T : Finset V) (sub : T ⊆ A) {i : ℕ} (size : i ≤ A.card) :
    G.total T ≤ G.total (T \ F i) + 6*(T ∩ F i).card := by
  induction i with
  | zero => simp [p.start]
  | succ i ih =>
    obtain ⟨x,_,f,e,l⟩ := p.step i (by omega)
    have t := ih (by omega)
    rw [e]
    by_cases h : x ∈ T
    · have a : T \ insert x (F i) = (T \ F i).erase x := by ext; simp;tauto
      have b : T ∩ insert x (F i) = insert x (T ∩ F i) := by
        ext u;by_cases eq : u = x <;> simp [eq,h]
      have m := G.monoDeg (sdiff_subset_sdiff sub (Subset.refl (F i))) x
      have u := G.eraseTotal _ x (mem_sdiff.mpr ⟨h,f⟩)
      rw [a,b,card_insert_of_not_mem (by simp [f])]
      omega
    have a : T \ insert x (F i) = T \ F i := by
      ext u;by_cases eq : u = x <;> simp [eq,h]
    have b : T ∩ insert x (F i) = T ∩ F i := by
      ext u;by_cases eq : u = x <;> simp [eq,h]
    rwa [a,b]

theorem layerWidth (sub : P ⊆ A) (dis : Disjoint K A)
    (high : ∀ x ∈ P, 5 ≤ G.deg (K ∪ A) x)
    (loss : G.total A + 2*d ≤ G.total (A \ P) + 6*P.card)
    (ex : ∀ L ⊆ P, (∀ x ∈ L, G.deg (K ∪ A) x = 5) →
      G.total L + 2*G.arcs L K ≤ 2*L.card+2*c) :
    9*P.card + 5*d ≤ 2*G.total P + 4*G.arcs P K + c := by
  let L := P.filter (fun x => G.deg (K ∪ A) x = 5)
  have i : L ⊆ P := filter_subset _ _
  have j := i.trans sub
  have eq : ∀ x ∈ L, G.deg (K ∪ A) x = 5 := fun _ h => (mem_filter.mp h).2
  have low := ex L i eq
  have num : G.arcs L (K ∪ A) = 5*L.card := by
    unfold arcs
    rw [sum_congr (Subset.antisymm (Subset.refl L) Subset.rfl) eq]
    simp [mul_comm]
  have useL := G.incidence j dis
  have lossL := G.arcsSplit j
  have l := G.totalsMono (sdiff_subset_sdiff (Subset.refl A) i)
  have limit : 4*L.card+d ≤ 3*P.card+c := by omega
  have p := G.incidence sub dis
  have a := G.arcsSplit sub
  have b : 6*P.card ≤ G.arcs P (K ∪ A) + L.card := by
    unfold arcs L
    rw [card_filter,← sum_add_distrib]
    calc
      _ = ∑ _x ∈ P, (6:ℕ) := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        have := high x hx
        split <;> omega
  omega

theorem leftWidth {F : ℕ → Finset V} (p : G.PeelChain A F)
    (dis : Disjoint K A) (high : ∀ x ∈ A, 5 ≤ G.deg (K ∪ A) x)
    (ex : ∀ L ⊆ A, (∀ x ∈ L, G.deg (K ∪ A) x = 5) →
      G.total L + 2*G.arcs L K ≤ 2*L.card+2*c)
    {i : ℕ} (size : i ≤ A.card) :
    4*G.arcs (K ∪ F i) (A \ F i) ≤ 4*G.arcs A K + 3*(F i).card + c := by
  have loss := G.peelLoss p A Subset.rfl size
  have inc := p.inside i
  rw [inter_eq_right.mpr inc] at loss
  have w := G.layerWidth (d:=0) inc dis (fun x hx => high x (inc hx)) (by omega)
    (fun L h => ex L (h.trans inc))
  have a := G.arcsSplit inc
  have k := G.arcsLeft K (show Disjoint (F i) (A \ F i) from disjoint_sdiff_self_right)
  rw [union_sdiff_of_subset inc] at k
  rw [G.arcsLeft _ (dis.mono_right inc),G.arcsSwap K]
  omega

theorem differenceBound {X Y : Finset V} (j : P ⊆ X) (k : X ⊆ Y) :
    G.total X + G.total (Y \ P) ≤ G.total Y + G.total (X \ P) := by
  have a := G.arcsSplit j
  have b := G.arcsSplit (j.trans k)
  have f := G.arcsMono (sdiff_subset_sdiff k (Subset.refl P)) P
  rw [G.arcsSwap _ P,G.arcsSwap _ P] at f
  omega

theorem transferWidth {R : Finset V} {F : ℕ → Finset V}
    (p : G.PeelChain A F) (sub : R ⊆ A)
    (moved : ∀ T ⊆ A \ R, G.total (A \ T) + 8*T.card ≤ G.total A)
    (dis : Disjoint K R) (high : ∀ x ∈ R, 5 ≤ G.deg (K ∪ R) x)
    (ex : ∀ L ⊆ R, (∀ x ∈ L, G.deg (K ∪ R) x = 5) →
      G.total L + 2*G.arcs L K ≤ 2*L.card+2*c)
    {i : ℕ} (size : i ≤ A.card) :
    4*G.arcs (F i) (A \ F i) ≤ 4*G.arcs R K + 3*(F i).card + c := by
  let Q := F i
  let U := Q ∩ R
  let T := Q \ R
  have qr : Q ⊆ A := p.inside i
  have uq : U ⊆ Q := inter_subset_left
  have ur : U ⊆ R := inter_subset_right
  have tq : T ⊆ Q := sdiff_subset
  have tt := moved T (sdiff_subset_sdiff qr Subset.rfl)
  have r : R ⊆ A \ T := fun x h =>
    mem_sdiff.mpr ⟨sub h,fun e => (mem_sdiff.mp e).2 h⟩
  have diff := G.differenceBound ur r
  have loss := G.peelLoss p A Subset.rfl size
  rw [inter_eq_right.mpr qr] at loss
  have g : (A \ T) \ U = A \ Q := by ext; simp [T,U];tauto
  rw [g] at diff
  have du : Disjoint U T := disjoint_left.mpr fun _ h e =>
    (mem_sdiff.mp e).2 (mem_inter.mp h).2
  have ut : U ∪ T = Q := by ext;simp [U,T];tauto
  have su := card_union_of_disjoint du
  rw [ut] at su
  change G.total A ≤ G.total (A \ Q) + 6*Q.card at loss
  have bound : G.total R + 2*T.card ≤ G.total (R \ U) + 6*U.card := by omega
  have w := G.layerWidth ur dis (fun x hx => high x (ur hx)) bound (fun L h => ex L (h.trans ur))
  have a := G.peelLoss p (A \ U) sdiff_subset size
  have b : (A \ U) ∩ Q = T := by
    ext x;have : x ∈ Q → x ∈ A := @qr x
    simp only [U,T,mem_inter,mem_sdiff];tauto
  have f : (A \ U) \ Q = A \ Q := by ext;simp [U];tauto
  change G.total (A \ U) ≤ G.total ((A \ U) \ Q) + 6*((A \ U) ∩ Q).card at a
  rw [b,f] at a
  have b' := G.arcsSplit (show T ⊆ A \ U from fun x h => mem_sdiff.mpr
    ⟨qr (tq h),disjoint_right.mp du h⟩)
  have f' : (A \ U) \ T = A \ Q := by ext;simp [U,T];tauto
  rw [f'] at b'
  have j := G.arcsSplit (tq.trans qr)
  have co : A \ T = U ∪ (A \ Q) := by
    ext x;have : x ∈ Q → x ∈ A := @qr x
    simp only [U,T,mem_sdiff,mem_union,mem_inter];tauto
  have dj : Disjoint U (A \ Q) := disjoint_sdiff_self_right.mono_left uq
  have s := G.arcsAdd T dj
  rw [← co] at s
  have v := G.unionTotal du
  rw [ut] at v
  change G.total Q = G.total U + G.total T + 2 * G.arcs T U at v
  have k := G.arcsMono ur K
  have cost := G.arcsSplit qr
  change 4*G.arcs Q (A \ Q) ≤ 4*G.arcs R K + 3*Q.card + c
  omega

variable [Fintype V]
theorem cutAdd (reg : G.regular8) {X Y : Finset V} (dis : Disjoint X Y) :
    G.cut (X ∪ Y) + 2*G.arcs Y X = G.cut X + G.cut Y := by
  have a := G.balance reg (X ∪ Y)
  rw [G.unionTotal dis,card_union_of_disjoint dis] at a
  have b := G.balance reg X
  have c := G.balance reg Y
  unfold arcs
  omega

theorem crossingSum (reg : G.regular8) {B Q U R : Finset V}
    (i : Q ⊆ B) (d : Disjoint U B) (r : Disjoint R B)
    (part : Uᶜ = R ∪ B) :
    G.cut (U ∪ Q) + G.cut (U ∪ (B \ Q)) =
       G.cut B + 2*(G.arcs U R + G.arcs Q (B \ Q)) := by
  have a := G.cutAdd reg (d.mono_right i)
  have b := G.cutAdd reg (d.mono_right (show B \ Q ⊆ B from sdiff_subset))
  have j : Disjoint Q (B \ Q) := disjoint_sdiff_self_right
  have c := G.cutAdd reg j
  rw [union_sdiff_of_subset i,G.arcsSwap (B \ Q)] at c
  have x := G.arcsLeft U j
  rw [union_sdiff_of_subset i,G.arcsSwap B] at x
  have z : G.cut U = G.arcs U R + G.arcs U B := by
    change G.arcs U Uᶜ = _
    rw [part,G.arcsAdd U r]
  omega

theorem width125 (reg : G.regular8) (n : 27 ≤ Fintype.card V) (bad : ¬G.packing)
    {S : Finset V} (o : G.LeastCore S)
    {B R : Finset V} {F J : ℕ → Finset V} (p : G.PeelChain A F) (q : G.PeelChain B J)
    (part : (K ∪ A)ᶜ = B) (dis : Disjoint K A) (sub : R ⊆ B)
    (ka : ¬G.degenerate 3 (K ∪ A)) (kb : ¬G.degenerate 3 (K ∪ B))
    (thin : ∀ v ∈ K, G.deg (K ∪ B) v + G.deg K v ≤ 7)
    (sz : K.card = 3) (ar : G.arcs A K = 9) (br : G.arcs B K = 9)
    (price : G.cut B + 2 = G.cut S)
    (moved : ∀ T ⊆ B \ R, G.total (B \ T) + 8*T.card ≤ G.total B)
    (high : ∀ x ∈ A, 5 ≤ G.deg (K ∪ A) x)
    (highR : ∀ x ∈ R, 5 ≤ G.deg (K ∪ R) x)
    (exA : ∀ L ⊆ A, (∀ x ∈ L, G.deg (K ∪ A) x = 5) →
      G.total L + 2*G.arcs L K ≤ 2*L.card+2*13)
    (exR : ∀ L ⊆ R, (∀ x ∈ L, G.deg (K ∪ R) x = 5) →
      G.total L + 2*G.arcs L K ≤ 2*L.card+2*14) :
    Fintype.card V ≤ 125 := by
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
  have x := G.leftWidth p dis high exA hi.le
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
  change 4*G.arcs U (A \ F i) ≤ _ at x
  change G.cut S ≤ G.cut (U ∪ J j) at zc
  change G.cut S ≤ G.cut (U ∪ (B \ J j)) at wc
  omega

end BL.Graph
