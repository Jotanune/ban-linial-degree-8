import BanLinial
open Finset
namespace BL.Graph
universe u
variable {V : Type u} [DecidableEq V] [Fintype V] (G : BL.Graph V)

def Maximal (S : Finset V) := ∀ T : Finset V, T.card = S.card → G.total T ≤ G.total S

omit [DecidableEq V] in
theorem maxExists (S : Finset V) : ∃ T, T.card = S.card ∧ G.Maximal T := by
  obtain ⟨T,ht,best⟩ := exists_max_image (univ.filter fun T : Finset V => T.card = S.card)
    G.total ⟨S,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have t := (mem_filter.mp ht).2
  exact ⟨T,t,fun W w => best W (mem_filter.mpr ⟨mem_univ _,w.trans t⟩)⟩

theorem complementMax (h : G.regular8) {S : Finset V} (ms : G.Maximal S) :
    G.Maximal Sᶜ := by
  intro T t
  have k := card_add_card_compl T
  have l := card_add_card_compl S
  have a := ms Tᶜ (by omega)
  have b := G.balance h S
  have c := G.balance h Sᶜ
  have d := G.balance h T
  have e := G.balance h Tᶜ
  rw [← G.cutSymm] at c e
  omega

theorem grow (h : G.regular8) (hn : ¬G.packing) {S : Finset V} (ms : G.Maximal S)
    (c : G.core S) (ne : Sᶜ.Nonempty) {T : Finset V} (mt : G.Maximal T)
    (k : T.card = S.card + 1) : G.core T := by
  obtain ⟨y,hy,l⟩ := G.outside hn c Sᶜ Subset.rfl ne
  have e := G.splitDeg h S y
  have i := mt (insert y S) (by rw [card_insert_of_not_mem (mem_compl.mp hy), k])
  rw [G.insertTotal _ _ (mem_compl.mp hy)] at i
  refine ⟨card_pos.mp (by omega),fun x hx => ?_⟩
  have u := card_erase_of_mem hx
  have q := ms (T.erase x) (by omega)
  have r := G.eraseTotal T x hx
  omega

theorem noSmallMaxCore (h : G.regular8) (hn : ¬G.packing) {S : Finset V}
    (ms : G.Maximal S) (k : S.card < Sᶜ.card) : ¬G.core S := by
  intro c
  have chain : ∀ i : ℕ, ∀ T : Finset V, G.Maximal T → T.card = S.card + i + 1 →
      G.core T := by
    intro i
    induction i with
    | zero =>
      intro T mt e
      exact G.grow h hn ms c (card_pos.mp (by omega)) mt e
    | succ i ih =>
      intro T mt e
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
      obtain ⟨R,r,mr⟩ := G.maxExists (T.erase x)
      rw [card_erase_of_mem hx] at r
      have l := card_add_card_compl R
      have v := card_le_univ T
      exact G.grow h hn mr (ih R mr (by omega)) (card_pos.mp (by omega)) mt (by omega)
  exact hn ⟨S,Sᶜ,c,chain (Sᶜ.card-S.card-1) Sᶜ (G.complementMax h ms) (by omega),
    disjoint_compl_right⟩

theorem stepBound (h : G.regular8) (hn : ¬G.packing) {S T : Finset V}
    (ms : G.Maximal S) (k : T.card = S.card + 1) (half : T.card ≤ Tᶜ.card) :
    G.total T ≤ G.total S + 6 := by
  obtain ⟨R,r,mr⟩ := G.maxExists T
  have t := mr T r.symm
  have l := card_add_card_compl T
  have v := card_add_card_compl R
  have useLow : ∀ U : Finset V, U.card = T.card → ¬G.core U →
      G.total U ≤ G.total S + 6 := by
    intro U u nc
    by_contra e
    apply nc
    refine ⟨card_pos.mp (by omega),fun x hx => ?_⟩
    have a := card_erase_of_mem hx
    have b := ms (U.erase x) (by omega)
    have d := G.eraseTotal U x hx
    omega
  by_cases c : G.core R
  · have eq : R.card = Rᶜ.card := by
      have : ¬ R.card < Rᶜ.card := fun k => G.noSmallMaxCore h hn mr k c
      omega
    have a := useLow Rᶜ (by omega) (fun u => hn ⟨R,Rᶜ,c,u,disjoint_compl_right⟩)
    have b := G.balance h R
    have d := G.balance h Rᶜ
    rw [← G.cutSymm] at d
    omega
  exact t.trans (useLow R r c)

theorem largeMinFive (h : G.regular8) (hn : ¬G.packing) {S : Finset V}
    (ms : G.Maximal S) (half : S.card + 2 ≤ Sᶜ.card) :
    ∀ x ∈ Sᶜ, 5 ≤ G.deg Sᶜ x := by
  intro x hx
  have i := card_insert_of_not_mem (mem_compl.mp hx)
  have a := card_add_card_compl S
  have b := card_add_card_compl (insert x S)
  have e := G.stepBound h hn ms i (by omega)
  rw [G.insertTotal _ _ (mem_compl.mp hx)] at e
  have := G.splitDeg h S x
  omega

theorem intervalBound (h : G.regular8) (hn : ¬G.packing) {S : Finset V}
    (ms : G.Maximal S) (i : ℕ) {T : Finset V} (k : T.card = S.card + i)
    (half : T.card ≤ Tᶜ.card) : G.total T ≤ G.total S + 6*i := by
  induction i generalizing T with
  | zero => simpa using ms T (by simpa using k)
  | succ i ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨R,r,mr⟩ := G.maxExists (T.erase x)
    rw [card_erase_of_mem hx] at r
    have e := card_add_card_compl T
    have v := card_add_card_compl R
    have l := ih (T := R) (by omega) (by omega)
    have a := G.stepBound h hn mr (T := T) (by omega) half
    omega

omit [Fintype V] in
theorem unionTotal {S U : Finset V} (d : Disjoint S U) :
    G.total (S ∪ U) = G.total S + G.total U + 2 * ∑ x ∈ U, G.deg S x := by
  have c : ∑ x ∈ S, G.deg U x = ∑ x ∈ U, G.deg S x := by
    unfold deg
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => G.sym y x
  have a : ∀ x, G.deg (S ∪ U) x = G.deg S x + G.deg U x := fun x => sum_union d
  unfold total
  rw [sum_union d]
  simp_rw [a, sum_add_distrib, c]
  omega

theorem localBound (h : G.regular8) (hn : ¬G.packing) {S U : Finset V}
    (ms : G.Maximal S) (u : U ⊆ Sᶜ)
    (half : 2*(S.card + U.card) ≤ Fintype.card V) :
    G.total U + 10 * U.card ≤ 2 * ∑ x ∈ U, G.deg Sᶜ x := by
  have d : Disjoint S U := disjoint_left.mpr fun _ hs hu => mem_compl.mp (u hu) hs
  have k := card_union_of_disjoint d
  have a := card_add_card_compl (S ∪ U)
  have q := G.intervalBound h hn ms U.card k (by omega)
  rw [G.unionTotal d] at q
  have e : (∑ x ∈ U, G.deg S x) + (∑ x ∈ U, G.deg Sᶜ x) = U.card * 8 := by
    rw [← sum_add_distrib]
    simp [G.splitDeg h]
  omega
end BL.Graph
