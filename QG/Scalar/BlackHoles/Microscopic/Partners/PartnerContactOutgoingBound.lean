import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerVacuumBound

/-! The outgoing block of the original and transmitted reciprocal
contacts, on their common normalized outgoing directions. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QG.Scalar.Microscopic

open private difference vacuumInclusion vacuumColumn stack reciprocalWeight
  from QG.Scalar.BlackHoles.Microscopic.Residence.ContactReflection
open private ordinaryResidual_bounds from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerGates
open private norm_le_one_of_unitary norm_le_one_of_gram norm_matrix_conj_le
  leftAxis rightAxis leftAxis_gram rightAxis_gram
  from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerVacuumBound

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private def directions (c : ι → ℝ) (A : Matrix κ ι ℂ) : Matrix κ ι ℂ :=
  A * Matrix.diagonal (fun i => (((Real.sqrt (1 - c i ^ 2))⁻¹ : ℝ) : ℂ))

omit [Fintype κ] [DecidableEq κ] in
private theorem directions_read (c : ι → ℝ) (A : Matrix κ ι ℂ) (i : κ) (j : ι) :
    directions c A i j = A i j * ((Real.sqrt (1 - c j ^ 2))⁻¹ : ℝ) :=
  Matrix.mul_diagonal _ _ _ _

omit [Fintype κ] [DecidableEq κ] in
private theorem directions_real {c : ι → ℝ} {A : Matrix κ ι ℂ}
    (hreal : ∀ i j, conj (A i j) = A i j) :
    (directions c A)ᴴ = (directions c A)ᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, directions_read, hreal]

omit [DecidableEq κ] in
private theorem directions_gram {c : ι → ℝ} {A : Matrix κ ι ℂ}
    (hc : ∀ i, c i ∈ Set.Icc 0 1)
    (hA : Aᵀ * A = Matrix.diagonal fun i => 1 - (c i : ℂ) ^ 2) :
    (directions c A)ᵀ * directions c A = Matrix.diagonal (fun i => if c i = 1 then 0 else 1) := by
  unfold directions
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Aᵀ, hA, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  obtain ⟨hi₀, hi₁⟩ := hc i
  by_cases hi : c i = 1
  · simp [hi]
  · have hs : 0 < 1 - c i ^ 2 := by
      have h := lt_of_le_of_ne hi₁ hi
      nlinarith [mul_nonneg hi₀ (sub_nonneg.mpr hi₁)]
    have hsqrt := Real.sq_sqrt hs.le
    have hne : Real.sqrt (1 - c i ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    simp only [hi, ite_false, ← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      ← Complex.ofReal_mul]
    congr 1
    field_simp
    linear_combination -hsqrt

omit [DecidableEq κ] in
private theorem directions_norm_le {c : ι → ℝ} {A : Matrix κ ι ℂ}
    (hc : ∀ i, c i ∈ Set.Icc 0 1) (hreal : ∀ i j, conj (A i j) = A i j)
    (hA : Aᵀ * A = Matrix.diagonal fun i => 1 - (c i : ℂ) ^ 2) :
    ‖directions c A‖ ≤ 1 := by
  have hd := Matrix.l2_opNorm_conjTranspose_mul_self (directions c A)
  rw [directions_real hreal, directions_gram hc hA, Matrix.l2_opNorm_diagonal] at hd
  have hb : ‖(fun i : ι => if c i = 1 then (0 : ℂ) else 1)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    split <;> simp
  nlinarith [norm_nonneg (directions c A)]

private theorem outgoing_scalar {c τ : ℝ} (hc : c ∈ Set.Icc 0 1)
    (hτ : τ ∈ Set.Icc 0 1) (hτpos : 0 < τ) (hcne : c ≠ 1) :
    (Real.sqrt τ)^2 * (1 - partnerResidual c τ)⁻¹ =
      (Real.sqrt (1 - c^2))⁻¹ * (1 + partnerResidual c τ) * (Real.sqrt (1 - c^2))⁻¹ := by
  have hc₂ : 0 < 1 - c ^ 2 := by
    have h := lt_of_le_of_ne hc.2 hcne
    nlinarith [mul_nonneg hc.1 (sub_nonneg.mpr hc.2)]
  have hd := partnerResidual_sq c hτ
  have hproduct : 0 < τ * (1 - c ^ 2) := mul_pos hτpos hc₂
  have hne : 1 - partnerResidual c τ ≠ 0 := by
    intro h
    have hd₁ : partnerResidual c τ = 1 := by linarith
    rw [hd₁] at hd
    nlinarith
  have hs : Real.sqrt (1 - c ^ 2) ≠ 0 := (Real.sqrt_pos.2 hc₂).ne'
  rw [Real.sq_sqrt hτ.1]
  field_simp
  linear_combination hd + τ * Real.sq_sqrt hc₂.le

omit [Fintype κ] in
private theorem reflected_outgoing {c : ι → ℝ} {A : Matrix κ ι ℂ}
    (hc : ∀ i, c i ∈ Set.Icc 0 1) (hz : ∀ i, c i = 1 → ∀ k, A k i = 0)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) (hτpos : 0 < τ) :
    (reciprocalContact (fun i => partnerResidual (c i) τ)
      ((Real.sqrt τ : ℂ) • A)).toBlocks₂₂ =
        1 - directions c A * Matrix.diagonal (fun i => (1 + partnerResidual (c i) τ : ℂ)) *
          (directions c A)ᵀ := by
  ext i j
  let b : ι → ℝ := fun a => partnerResidual (c a) τ
  let M : Matrix κ ι ℂ := (Real.sqrt τ : ℂ) • A
  have hleft :
      (difference b M * reciprocalWeight b * (difference b M)ᵀ) (.inr i) (.inr j) =
        ∑ k, M i k * (1 - (b k : ℂ))⁻¹ * M j k := by
    rw [Matrix.mul_apply]
    have hread (k : ι) : (difference b M * reciprocalWeight b) (.inr i) k =
        -(M i k) * (1 - (b k : ℂ))⁻¹ := by
      rw [reciprocalWeight, Matrix.mul_diagonal]
      simp [difference, vacuumInclusion, vacuumColumn, stack]
    apply Finset.sum_congr rfl
    intro k _
    rw [hread, Matrix.transpose_apply]
    change -M i k * (1 - (b k : ℂ))⁻¹ * (0 - M j k) = _
    ring
  have hright :
      (directions c A * Matrix.diagonal (fun a => (1 + b a : ℂ)) * (directions c A)ᵀ) i j =
        ∑ k, directions c A i k * (1 + (b k : ℂ)) * directions c A j k := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  change (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (.inr i) (.inr j) -
    (difference b M * reciprocalWeight b * (difference b M)ᵀ) (.inr i) (.inr j) =
    (1 : Matrix κ κ ℂ) i j -
      (directions c A * Matrix.diagonal (fun a => (1 + b a : ℂ)) * (directions c A)ᵀ) i j
  simp only [Matrix.one_apply, Sum.inr.injEq, hleft, hright]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : c k = 1
  · simp [M, directions_read, hz k hk i, hz k hk j]
  · have h := outgoing_scalar (hc k) hτ hτpos hk
    have h' :
        (Real.sqrt τ : ℂ)^2 * (1 - (b k : ℂ))⁻¹ =
          ((Real.sqrt (1 - c k^2))⁻¹ : ℝ) * (1 + (b k : ℂ)) *
            ((Real.sqrt (1 - c k^2))⁻¹ : ℝ) := by
      exact_mod_cast h
    simp only [M, Matrix.smul_apply, smul_eq_mul, directions_read]
    calc
      _ = A i k * A j k * ((Real.sqrt τ : ℂ)^2 * (1 - (b k : ℂ))⁻¹) := by ring
      _ = _ := by rw [h']; ring

private theorem partnerResidual_one {c : ℝ} (hc : 0 ≤ c) : partnerResidual c 1 = c := by
  simp [partnerResidual, Real.sqrt_sq hc]

private theorem reflected_outgoing_sub_norm {c : ι → ℝ} {A : Matrix κ ι ℂ}
    (hc : ∀ i, c i ∈ Set.Icc 0 1) (hreal : ∀ i j, conj (A i j) = A i j)
    (hA : Aᵀ * A = Matrix.diagonal fun i => 1 - (c i : ℂ)^2)
    (hz : ∀ i, c i = 1 → ∀ k, A k i = 0)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) (hτpos : 0 < τ) :
    ‖(reciprocalContact (fun i => partnerResidual (c i) τ) ((Real.sqrt τ : ℂ) • A)).toBlocks₂₂ -
        (reciprocalContact c A).toBlocks₂₂‖ ≤ Real.sqrt (1 - τ) := by
  let N := directions c A
  have h₁ := reflected_outgoing hc hz (τ := 1) (by simp) zero_lt_one
  simp only [partnerResidual_one (hc _).1, Real.sqrt_one, Complex.ofReal_one, one_smul] at h₁
  rw [reflected_outgoing hc hz hτ hτpos, h₁]
  have h :
      (1 - N * Matrix.diagonal (fun i => (1 + (partnerResidual (c i) τ : ℂ))) * Nᵀ) -
        (1 - N * Matrix.diagonal (fun i => (1 + (c i : ℂ))) * Nᵀ) =
        N * Matrix.diagonal (fun i => ((c i : ℂ) - (partnerResidual (c i) τ : ℂ))) * Nᵀ := by
    have hdiag : Matrix.diagonal (fun i => ((c i : ℂ) - (partnerResidual (c i) τ : ℂ))) =
        Matrix.diagonal (fun i => 1 + (c i : ℂ)) -
          Matrix.diagonal (fun i => 1 + (partnerResidual (c i) τ : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
        ring
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul]
    abel
  change ‖(1 - N * _ * Nᵀ) - (1 - N * _ * Nᵀ)‖ ≤ _
  rw [h]
  have hN : ‖N‖ ≤ 1 := directions_norm_le hc hreal hA
  have hN' : ‖Nᵀ‖ ≤ 1 := by rw [← directions_real hreal, Matrix.l2_opNorm_conjTranspose]; exact hN
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (c i : ℂ) - (partnerResidual (c i) τ : ℂ))
  have hD : ‖D‖ ≤ Real.sqrt (1 - τ) := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    obtain ⟨hi, hh⟩ := partnerResidual_bounds (hc i) hτ
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hi),
      neg_sub]
    exact hh
  calc
    ‖N * D * Nᵀ‖ ≤ ‖N * D‖ * ‖Nᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖N * D‖ := mul_le_of_le_one_right (norm_nonneg _) hN'
    _ ≤ ‖N‖ * ‖D‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖D‖ := mul_le_of_le_one_left (norm_nonneg _) hN
    _ ≤ _ := hD

private theorem mixed_outgoing (c : ι → ℝ) (A : Matrix κ ι ℂ)
    (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) :
    (mixedReciprocalContact c A U V).toBlocks₂₂ = Vᵀ * (reciprocalContact c A).toBlocks₂₂ * V := by
  dsimp only [mixedReciprocalContact]
  generalize he : reciprocalContact c A = M
  rw [← Matrix.fromBlocks_toBlocks M, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- The reciprocal completion controls the whole outgoing-to-outgoing
block under positive thinning, using the same normalized directions
and independent of the number of axes or any inverse survival gap. -/
theorem partnerThinnedContact_outgoing_norm_le {c : ι → ℝ} {A : Matrix κ ι ℂ}
    (hc : ∀ i, c i ∈ Set.Icc 0 1) (hreal : ∀ i j, conj (A i j) = A i j)
    (hA : Aᵀ * A = Matrix.diagonal fun i => 1 - (c i : ℂ)^2)
    (hz : ∀ i, c i = 1 → ∀ k, A k i = 0)
    (U : Matrix ι ι ℂ) {V : Matrix κ κ ℂ} (hV : V ∈ Matrix.unitaryGroup κ ℂ)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) (hτpos : 0 < τ) :
    ‖(partnerThinnedContact c A U V τ).toBlocks₂₂ -
        (mixedReciprocalContact c A U V).toBlocks₂₂‖ ≤ Real.sqrt (1 - τ) := by
  simp only [partnerThinnedContact, mixed_outgoing, ← Matrix.sub_mul, ← Matrix.mul_sub]
  refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (norm_le_one_of_unitary V hV)).trans ((Matrix.l2_opNorm_mul _ _).trans ?_))
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (norm_le_one_of_unitary Vᵀ (Matrix.transpose_mem_unitaryGroup_iff.mpr hV))).trans
    (reflected_outgoing_sub_norm hc hreal hA hz hτ hτpos)

private theorem transpose_norm_le (M : Matrix κ ι ℂ) : ‖Mᵀ‖ ≤ ‖M‖ := by
  have h : Mᵀ = Mᴴ.map conj := by ext i j; simp
  rw [h]
  exact (norm_matrix_conj_le _).trans_eq (Matrix.l2_opNorm_conjTranspose M)

/-- The entire symmetric contact difference is controlled by its
vacuum-input columns and the outgoing-to-outgoing block. -/
theorem symmetric_contact_norm_le (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (hM : Mᵀ = M) :
    ‖M‖ ≤ 2 * ‖stationaryVacuumColumns M‖ + ‖M.toBlocks₂₂‖ := by
  let L : Matrix (ι ⊕ κ) ι ℂ := leftAxis
  let R : Matrix (ι ⊕ κ) κ ℂ := rightAxis
  let A := stationaryVacuumColumns M
  let E : Matrix (ι ⊕ κ) κ ℂ := M.submatrix id Sum.inr
  have hL : ‖L‖ ≤ 1 := norm_le_one_of_gram L leftAxis_gram
  have hR : ‖R‖ ≤ 1 := norm_le_one_of_gram R rightAxis_gram
  have hL' : ‖Lᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hR' : ‖Rᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hbottom : M.toBlocks₂₁ = Rᴴ * A := by
    ext i j
    simp [R, A, rightAxis, stationaryVacuumColumns, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₁]
  have htop : M.toBlocks₁₂ = M.toBlocks₂₁ᵀ := by
    ext i j
    exact (congrArg (fun N : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ => N (.inl i) (.inr j)) hM).symm
  have ht : ‖M.toBlocks₁₂‖ ≤ ‖A‖ := by
    rw [htop]
    exact (transpose_norm_le _).trans (by
      rw [hbottom]
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hR'))
  have he : E = L * M.toBlocks₁₂ + R * M.toBlocks₂₂ := by
    ext (i | i) j <;>
      simp [E, L, R, leftAxis, rightAxis, Matrix.mul_apply, Matrix.one_apply, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂]
  have hE : ‖E‖ ≤ ‖A‖ + ‖M.toBlocks₂₂‖ := by
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hL).trans ht)
    · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hR)
  have hsplit : M = A * Lᴴ + E * Rᴴ := by
    ext i (j | j) <;>
      simp [A, E, L, R, leftAxis, rightAxis, stationaryVacuumColumns, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  calc
    ‖M‖ = ‖A * Lᴴ + E * Rᴴ‖ := congrArg norm hsplit
    _ ≤ ‖A * Lᴴ‖ + ‖E * Rᴴ‖ := norm_add_le _ _
    _ ≤ ‖A‖ + ‖E‖ := add_le_add
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hL'))
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hR'))
    _ ≤ _ := by linarith

private theorem submatrix_opNorm_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ↪ κ) (M : Matrix κ κ ℂ) :
    ‖M.submatrix e e‖ ≤ ‖M‖ := by
  let I : Matrix κ ι ℂ := fun i j => if i = e j then 1 else 0
  have hread (i : κ) (j : ι) : I i j = if i = e j then 1 else 0 := rfl
  have hread' (j : ι) (i : κ) : Iᴴ j i = if i = e j then 1 else 0 := by
    rw [Matrix.conjTranspose_apply, hread]
    split <;> simp
  have hgram : Iᴴ * I = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
    · rw [hread', ite_eq_left rfl, one_mul, hread, Matrix.one_apply]
      simp only [e.injective.eq_iff]
    · intro b _ hb
      rw [hread', ite_eq_right hb, zero_mul]
    · simp
  have hI : ‖I‖ ≤ 1 := norm_le_one_of_gram I hgram
  have hI' : ‖Iᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hcomp : M.submatrix e e = Iᴴ * (M * I) := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
    · rw [hread', ite_eq_left rfl, one_mul, Matrix.mul_apply, Finset.sum_eq_single (e j)]
      · simp [hread]
      · intro b _ hb
        simp [hread, hb]
      · simp
    · intro b _ hb
      rw [hread', ite_eq_right hb, zero_mul]
    · simp
  rw [hcomp]
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hI').trans
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hI)))

section Stationary

open scoped Kronecker
open private realColumns rowPhase rowDiagonal_unitary realColumns_gram realColumns_zero
  from QG.Scalar.BlackHoles.Microscopic.Residence.ContactPhases
open private physicalColumns physicalColumns_rows physicalColumns_mass
  from QG.Scalar.BlackHoles.Microscopic.Residence.OrdinaryContact
open private ordinary_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private norm_kronecker_one_le stationaryLabeledContact_sub
  from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerVacuumBound

variable {s : IdleLaw.Setting} {d : Mesh s}
variable (G : StationaryContactData d) (A : Allocation d) (F : Barrier)

/-- The full reduced crossing contact, with both the original vacuum
and nonempty axes, has a dimension-independent comparison bound. -/
theorem stationaryPartner_contact_norm_le {m : ℕ} (hm : main d m ∨ lowRange d m)
    {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 1) :
    ‖stationaryThinnedOrdinaryReduced G A F m τ - stationaryOrdinaryReduced G A F m‖ ≤
      5 * Real.sqrt (1 - τ) := by
  let Δ := stationaryThinnedOrdinaryReduced G A F m τ - stationaryOrdinaryReduced G A F m
  have hτ' : τ ∈ Set.Icc 0 1 := ⟨hτ.1.le, hτ.2⟩
  have hs : Δᵀ = Δ := by
    dsimp only [Δ]
    rw [Matrix.transpose_sub, (stationaryThinnedOrdinaryReduced_unitary G A F hm hτ').2,
      (stationaryOrdinaryReduced_unitary G A F hm).2]
  have hb : ‖Δ.toBlocks₂₂‖ ≤ Real.sqrt (1 - τ) := by
    let e : StationaryActiveOutgoing G A F m ↪ OrdinaryOutgoing A m :=
      ⟨Subtype.val, Subtype.val_injective⟩
    let M := stationaryThinnedOrdinary G A F m τ - ordinaryContact A F m (G.mix m)
    change ‖M.toBlocks₂₂.submatrix e e‖ ≤ _
    refine (submatrix_opNorm_le e _).trans ?_
    let V := physicalColumns A F m
    exact partnerThinnedContact_outgoing_norm_le (ordinaryResidual_bounds A F m)
      (by intro k j; simp [realColumns])
      (realColumns_gram V (physicalColumns_rows A F m)
        (physicalColumns_mass A F G.spacing_pos (ordinary_pos G hm)))
      (realColumns_zero V) (G.mix m) (rowDiagonal_unitary V) hτ' hτ.1
  have hv := (stationaryPartnerVacuum_bound G A F hm hτ').1
  refine (symmetric_contact_norm_le Δ hs).trans ?_
  change ‖stationaryVacuumColumns Δ‖ ≤ 2 * Real.sqrt (1 - τ) at hv
  linarith

/-- Auxiliary partner labels do not enlarge the full contact estimate. -/
theorem stationaryLabeledPartner_contact_norm_le {m : ℕ} (hm : main d m ∨ lowRange d m)
    {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 1) (Λ : Type*) [Fintype Λ] [DecidableEq Λ] :
    ‖stationaryLabeledContact Λ (stationaryThinnedOrdinaryReduced G A F m τ) -
        stationaryLabeledContact Λ (stationaryOrdinaryReduced G A F m)‖ ≤
      5 * Real.sqrt (1 - τ) := by
  rw [← stationaryLabeledContact_sub]
  exact (norm_kronecker_one_le _).trans (stationaryPartner_contact_norm_le G A F hm hτ)

end Stationary

end QG.Scalar.Microscopic
