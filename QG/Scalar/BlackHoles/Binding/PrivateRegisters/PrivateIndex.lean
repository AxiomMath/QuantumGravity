import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateRows

/-! The full private multiplicity in even addresses, with an untruncated radix quotient. -/

noncomputable section

namespace QG.Scalar.Binding.PrivateIndex

open PrivateAddress (address address_injective address_even)
open PrivateRows (Full tag rowAddress)
open private weight precedes predecessors mem_predecessors address_lt from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateAddress

private def rank (p : ℕ × ℕ) : ℕ := (predecessors p).card

private theorem address_eq_twice_rank (p : ℕ × ℕ) : address p.1 p.2 = 2 * rank p := rfl

private theorem rank_injective : Function.Injective rank := by
  intro p r h
  apply address_injective
  change address p.1 p.2 = address r.1 r.2
  rw [address_eq_twice_rank, address_eq_twice_rank, h]

private theorem rank_lt {p r : ℕ × ℕ} (h : precedes p r) : rank p < rank r := by
  have horder := address_lt h
  rw [address_eq_twice_rank, address_eq_twice_rank] at horder
  omega

private theorem rank_large (k : ℕ) : k < rank (k + 1,0) := by
  let f : ℕ ↪ ℕ × ℕ := ⟨fun i => (i,0), fun _ _ h => congrArg Prod.fst h⟩
  have hsub : (Finset.range (k + 1)).map f ⊆ predecessors (k + 1,0) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
    apply mem_predecessors.mpr
    left
    have hi' := Finset.mem_range.mp hi
    change (i + 1) * (0 + 1) < (k + 1 + 1) * (0 + 1)
    simpa only [Nat.zero_add, Nat.mul_one] using Nat.succ_lt_succ hi'
  have hcard := Finset.card_le_card hsub
  apply Nat.lt_of_succ_le
  simpa only [Finset.card_map, Finset.card_range, rank] using hcard

/-- Ranks on a predecessor set fill the initial interval of the same cardinality. -/
private theorem image_rank_predecessors (p : ℕ × ℕ) :
    (predecessors p).image rank = Finset.range (rank p) := by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (rank_lt (mem_predecessors.mp hr))
  · rw [Finset.card_image_of_injective _ rank_injective, Finset.card_range]
    exact le_rfl

private theorem rank_surjective : Function.Surjective rank := by
  intro k
  have hk : k ∈ Finset.range (rank (k + 1,0)) := Finset.mem_range.mpr (rank_large k)
  rw [← image_rank_predecessors] at hk
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hk
  exact ⟨p, hp⟩

theorem address_range :
    Set.range (fun p : ℕ × ℕ => address p.1 p.2) = {k | Even k} := by
  ext k
  constructor
  · rintro ⟨p, rfl⟩
    exact address_even p.1 p.2
  · rintro ⟨j, hj⟩
    obtain ⟨p, hp⟩ := rank_surjective j
    refine ⟨p, ?_⟩
    change address p.1 p.2 = k
    rw [address_eq_twice_rank, hp, two_mul, ← hj]

private def index : (ℕ × ℕ) ⊕ ℕ → ℕ :=
  Sum.elim (fun p => address p.1 p.2) (fun k => 2*k+1)

private theorem index_bijective : Function.Bijective index := by
  constructor
  · intro p r h
    rcases p with p | j <;> rcases r with r | k
    · exact congrArg Sum.inl (address_injective h)
    · change address p.1 p.2 = 2*k+1 at h
      obtain ⟨b, hb⟩ := address_even p.1 p.2
      omega
    · change 2*j+1 = address r.1 r.2 at h
      obtain ⟨b, hb⟩ := address_even r.1 r.2
      omega
    · change 2*j+1 = 2*k+1 at h
      exact congrArg Sum.inr (show j = k by omega)
  · intro k
    by_cases hk : Even k
    · have hs : k ∈ Set.range (fun p : ℕ × ℕ => address p.1 p.2) := by
        rw [address_range]
        exact hk
      obtain ⟨p, hp⟩ := hs
      exact ⟨Sum.inl p, hp⟩
    · refine ⟨Sum.inr (k / 2), ?_⟩
      change 2*(k / 2)+1 = k
      have hne : ∀ i : ℕ, k ≠ i + i := fun i hi => hk ⟨i,hi⟩
      have h := hne (k / 2)
      omega

/-- The address rule exhausts the even slots; the other sectors use every odd slot. -/
def multiplicity : ((ℕ × ℕ) ⊕ ℕ) ≃ ℕ :=
  Equiv.ofBijective index index_bijective

theorem multiplicity_inl (β q : ℕ) : multiplicity (Sum.inl (β,q)) = address β q := rfl

theorem multiplicity_inr (k : ℕ) : multiplicity (Sum.inr k) = 2*k+1 := rfl

theorem multiplicity_symm_address (β q : ℕ) :
    multiplicity.symm (address β q) = Sum.inl (β,q) :=
  multiplicity.symm_apply_apply (Sum.inl (β,q))

theorem multiplicity_symm_odd (k : ℕ) :
    multiplicity.symm (2*k+1) = Sum.inr k :=
  multiplicity.symm_apply_apply (Sum.inr k)

/-- The digit comes first and the unbounded quotient comes second, as in the spin axes. -/
def radixCoordinates {N : ℕ} (hN : 0 < N) : ℕ ≃ Fin N × ℕ :=
  letI : NeZero N := ⟨hN.ne'⟩
  (Nat.divModEquiv N).trans (Equiv.prodComm ℕ (Fin N))

theorem radixCoordinates_apply {N : ℕ} (hN : 0 < N) (k : ℕ) :
    radixCoordinates hN k = (⟨k % N, Nat.mod_lt k hN⟩,k / N) := rfl

theorem radixCoordinates_symm_apply {N : ℕ} (hN : 0 < N) (a : Fin N) (r : ℕ) :
    (radixCoordinates hN).symm (a,r) = a.val + N*r := by
  change r*N + a.val = a.val + N*r
  rw [Nat.add_comm, Nat.mul_comm r N]

theorem radixCoordinates_of_lt {N k : ℕ} (hN : 0 < N) (hk : k < N) :
    radixCoordinates hN k = (⟨k,hk⟩,0) := by
  rw [radixCoordinates_apply]
  exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt hk)) (Nat.div_eq_of_lt hk)

/-- The full multiplicity labels viewed in digit–quotient order. -/
def coordinates {N : ℕ} (hN : 0 < N) : ((ℕ × ℕ) ⊕ ℕ) ≃ Fin N × ℕ :=
  multiplicity.trans (radixCoordinates hN)

theorem coordinates_apply {N : ℕ} (hN : 0 < N) (x : (ℕ × ℕ) ⊕ ℕ) :
    coordinates hN x = (⟨multiplicity x % N, Nat.mod_lt (multiplicity x) hN⟩,multiplicity x / N) :=
  radixCoordinates_apply hN (multiplicity x)

theorem coordinates_symm_apply {N : ℕ} (hN : 0 < N) (a : Fin N) (r : ℕ) :
    (coordinates hN).symm (a,r) = multiplicity.symm (a.val + N*r) := by
  change multiplicity.symm ((radixCoordinates hN).symm (a,r)) = _
  rw [radixCoordinates_symm_apply]

theorem coordinates_symm_inl_iff {N : ℕ} (hN : 0 < N) (a : Fin N) (r β q : ℕ) :
    (coordinates hN).symm (a,r) = Sum.inl (β,q) ↔ address β q = a.val + N*r := by
  rw [coordinates_symm_apply, Equiv.symm_apply_eq, multiplicity_inl, eq_comm]

theorem coordinates_symm_inr_iff {N : ℕ} (hN : 0 < N) (a : Fin N) (r k : ℕ) :
    (coordinates hN).symm (a,r) = Sum.inr k ↔ 2*k+1 = a.val + N*r := by
  rw [coordinates_symm_apply, Equiv.symm_apply_eq, multiplicity_inr, eq_comm]

theorem coordinates_full_row {N d β : ℕ} (hN : 0 < N) (σ : Fin 8)
    (h : Full N d σ β) (i : Fin d) :
    coordinates hN (Sum.inl (β,tag σ i)) = (rowAddress σ h i,0) :=
  radixCoordinates_of_lt hN (h i)

theorem coordinates_symm_full_row {N d β : ℕ} (hN : 0 < N) (σ : Fin 8)
    (h : Full N d σ β) (i : Fin d) :
    (coordinates hN).symm (rowAddress σ h i,0) = Sum.inl (β,tag σ i) :=
  (coordinates hN).symm_apply_eq.mpr (coordinates_full_row hN σ h i).symm

theorem full_iff_quotient_zero {N d β : ℕ} (hN : 0 < N) (σ : Fin 8) :
    Full N d σ β ↔ ∀ i : Fin d, (coordinates hN (Sum.inl (β,tag σ i))).2 = 0 := by
  change (∀ i : Fin d, address β (tag σ i) < N) ↔
    ∀ i : Fin d, address β (tag σ i) / N = 0
  simp only [Nat.div_eq_zero_iff_lt hN]

private def quotientExchange (N d : ℕ) (σ : Fin 8) :
    (Fin N × ℕ) × Fin d → (Fin N × ℕ) × Fin d
  | ((a,0),j) =>
      let t := PrivateRows.permutation N d σ (a,j)
      ((t.1,0),t.2)
  | ((a,r+1),j) => ((a,r+1),j)

private theorem quotientExchange_involutive (N d : ℕ) (σ : Fin 8) :
    Function.Involutive (quotientExchange N d σ) := by
  rintro ⟨⟨a, _ | r⟩,j⟩
  · have he := PrivateRows.permutation_involutive N d σ (a,j)
    exact congrArg (fun t : Fin N × Fin d => ((t.1,0),t.2)) he
  · rfl

/-- The finite exchange on quotient zero, extended by the identity to the whole quotient. -/
def quotientPermutation (N d : ℕ) (σ : Fin 8) : Equiv.Perm ((Fin N × ℕ) × Fin d) :=
  (quotientExchange_involutive N d σ).toPerm (quotientExchange N d σ)

theorem quotientPermutation_involutive (N d : ℕ) (σ : Fin 8) :
    Function.Involutive (quotientPermutation N d σ) :=
  quotientExchange_involutive N d σ

theorem quotientPermutation_zero {N d : ℕ} (σ : Fin 8) (a : Fin N) (j : Fin d) :
    let t := PrivateRows.permutation N d σ (a,j)
    quotientPermutation N d σ ((a,0),j) = ((t.1,0),t.2) := rfl

theorem quotientPermutation_positive {N d : ℕ} (σ : Fin 8)
    (a : Fin N) {r : ℕ} (hr : 0 < r) (j : Fin d) :
    quotientPermutation N d σ ((a,r),j) = ((a,r),j) := by
  cases r with
  | zero => exact (Nat.lt_irrefl _ hr).elim
  | succ r => rfl

theorem quotientPermutation_row {N d β : ℕ} (σ : Fin 8)
    (h : Full N d σ β) (i j : Fin d) :
    quotientPermutation N d σ ((rowAddress σ h i,0),j) = ((rowAddress σ h j,0),i) := by
  rw [quotientPermutation_zero, PrivateRows.permutation_row]

/-- The same exchange transported to the full multiplicity labels and the auxiliary letter. -/
def indexPermutation {N d : ℕ} (hN : 0 < N) (σ : Fin 8) :
    Equiv.Perm (((ℕ × ℕ) ⊕ ℕ) × Fin d) :=
  let e := (coordinates hN).prodCongr (Equiv.refl (Fin d))
  e.trans ((quotientPermutation N d σ).trans e.symm)

theorem indexPermutation_coordinates {N d : ℕ} (hN : 0 < N) (σ : Fin 8)
    (x : (ℕ × ℕ) ⊕ ℕ) (j : Fin d) :
    let y := indexPermutation hN σ (x,j)
    (coordinates hN y.1,y.2) = quotientPermutation N d σ (coordinates hN x,j) := by
  exact ((coordinates hN).prodCongr (Equiv.refl (Fin d))).apply_symm_apply _

theorem indexPermutation_row {N d β : ℕ} (hN : 0 < N) (σ : Fin 8)
    (h : Full N d σ β) (i j : Fin d) :
    indexPermutation hN σ (Sum.inl (β,tag σ i),j) = (Sum.inl (β,tag σ j),i) := by
  apply ((coordinates hN).prodCongr (Equiv.refl (Fin d))).injective
  change (coordinates hN (indexPermutation hN σ (Sum.inl (β,tag σ i),j)).1,
    (indexPermutation hN σ (Sum.inl (β,tag σ i),j)).2) =
      (coordinates hN (Sum.inl (β,tag σ j)),i)
  rw [indexPermutation_coordinates, coordinates_full_row hN σ h i,
    coordinates_full_row hN σ h j, quotientPermutation_row]

theorem indexPermutation_unused {N d : ℕ} (hN : 0 < N) (σ : Fin 8) (k : ℕ) (j : Fin d) :
    indexPermutation hN σ (Sum.inr k,j) = (Sum.inr k,j) := by
  apply ((coordinates hN).prodCongr (Equiv.refl (Fin d))).injective
  change (coordinates hN (indexPermutation hN σ (Sum.inr k,j)).1,
    (indexPermutation hN σ (Sum.inr k,j)).2) = (coordinates hN (Sum.inr k),j)
  rw [indexPermutation_coordinates]
  generalize hc : coordinates hN (Sum.inr k) = p
  rcases p with ⟨a, _ | r⟩
  · have ha := (coordinates_symm_inr_iff hN a 0 k).mp
      ((coordinates hN).symm_apply_eq.mpr hc.symm)
    simp only [Nat.mul_zero, Nat.add_zero] at ha
    have hout : ∀ β (hβ : Full N d σ β) (i : Fin d), rowAddress σ hβ i ≠ a := by
      intro β hβ i he
      have hd : address β (tag σ i) = a.val := congrArg Fin.val he
      obtain ⟨n, hn⟩ := address_even β (tag σ i)
      omega
    rw [quotientPermutation_zero, PrivateRows.permutation_fixed σ (a,j) hout]
  · exact quotientPermutation_positive σ a (Nat.succ_pos r) j


end QG.Scalar.Binding.PrivateIndex
