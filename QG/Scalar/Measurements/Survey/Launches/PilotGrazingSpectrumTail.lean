import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumRepair

/-! The energy tail of the unsymmetrized grazing spectrum outside the central annulus. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open Filter MeasureTheory Set
open scoped SchwartzMap

open private spectrumRepair_energy spectrumRepair_norm_sq from
  QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumRepair
open private slotTail_decay slotTail_separation slotTailBranch slotTailBranch_bound from
  QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSlotTail
open private exteriorDensity exteriorDensity_sq_shift_integrable exteriorDensity_sq_integral from
  QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalExterior

set_option autoImplicit false

/-- A cutoff equal to one on the central scaled annulus discards a rapidly
decaying energy tail, uniformly for compact Fourier envelope families. -/
theorem pilotGrazingSpectrumTail (c : Constants) {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U)
    (q d : ℕ) (χ : Space3 → ℝ) (hχ : Continuous χ)
    (hχ₀ : ∀ k, χ k ∈ Icc (0:ℝ) 1) (hχ₁ : ∀ k, ‖k‖ ∈ Icc (1/4:ℝ) 4 → χ k = 1) :
    ∀ᶠ N : ℕ in atTop, ∀ {K : ℝ}, (N:ℝ)^2 ≤ K →
    ∀ (y p : Space3), 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    ∀ (H : Axis → Axis → 𝓢(Space3, ℂ)), (∀ i j, H i j ∈ U) →
    let A := toEnergy c (pilotGrazingSpectrum N q K y p H)
    let B := weightedAmp A (fun k => χ (K⁻¹ • k))
    (∀ a, MemLp (fun k => A k a) 2 volume) ∧
    (∀ a, MemLp (fun k => B k a) 2 volume) ∧ normAmp (A - B) ≤ ((N:ℝ)⁻¹)^d := by
  let m := q + d + 1
  obtain ⟨D, hD, hDecay⟩ := slotTail_decay hU (m + 3)
  obtain ⟨_, _, hEnergy⟩ := spectrumRepair_energy c hU
  let I := ∫ x, exteriorDensity x^2
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  let C₀ := Real.sqrt c.hbar * (2*4^m*D)
  let C := Real.sqrt ((Fintype.card Component : ℝ) * I * C₀^2)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max 1 C)
  filter_upwards [eventually_ge_atTop n₀] with N hN
  intro K hK y p hp₁ hp₂ H hH A B
  let l := Real.sqrt K
  have hn : max 1 C ≤ (N:ℝ) := hn₀.le.trans (Nat.cast_le.mpr hN)
  have hn₁ : 1 ≤ (N:ℝ) := (le_max_left _ _).trans hn
  have hnpos : 0 < (N:ℝ) := zero_lt_one.trans_le hn₁
  have hKpos : 0 < K := (sq_pos_of_pos hnpos).trans_le hK
  have hnL : (N:ℝ) ≤ l := by
    rw [← Real.sqrt_sq hnpos.le]
    exact Real.sqrt_le_sqrt hK
  have hl : 1 ≤ l := hn₁.trans hnL
  have hlpos : 0 < l := zero_lt_one.trans_le hl
  have hA (a : Component) : MemLp (fun k => A k a) 2 volume := by
    simpa only [A, one_smul] using (hEnergy N q hl y p hp₂ H hH (1 : ℂ)).1 a
  have hB (a : Component) : MemLp (fun k => B k a) 2 volume := by
    change MemLp (fun k => (χ (K⁻¹ • k) : ℂ) * A k a) 2 volume
    have hCut := Complex.continuous_ofReal.comp (hχ.comp (continuous_id.const_smul K⁻¹))
    refine (hA a).mono (hCut.aestronglyMeasurable.mul (hA a).aestronglyMeasurable) (.of_forall fun k => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ₀ (K⁻¹ • k)).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ₀ (K⁻¹ • k)).2
  refine ⟨hA, hB, ?_⟩
  let b (k : Space3) := 1 - χ (K⁻¹ • k)
  have hb (k : Space3) : b k ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (hχ₀ _).2, sub_le_self _ (hχ₀ _).1⟩
  let ξ := K • p
  have hξ : ‖ξ‖ ≤ 2*l^2 := by
    dsimp only [ξ, l]
    rw [norm_smul, Real.norm_of_nonneg hKpos.le, Real.sq_sqrt hKpos.le, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hp₂ hKpos.le
  have hSep (k : Space3) (hk : b k ≠ 0) : l/4 ≤ ‖l⁻¹ • (k-ξ)‖ :=
    slotTail_separation hKpos hp₁ hp₂
      (fun h => hk (by dsimp only [b]; rw [hχ₁ _ h, sub_self]))
  have hDifference : A - B = weightedAmp A b := by
    funext k
    simp only [B, b, weightedAmp, Pi.sub_apply, sub_smul, one_smul]
  have hApply (k : Space3) (i j : Axis) : (A-B) k (tt i j) =
      (Real.sqrt c.hbar : ℂ) * (((b k * Real.sqrt ‖k‖ : ℝ) : ℂ) *
        slotTailBranch l N q y ξ (H i j) k) := by
    rw [hDifference]
    simp only [A, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul, pilotGrazingSpectrum,
      tt, Sum.elim_inl, Real.sqrt_mul c.quantum.le, Complex.ofReal_mul, slotTailBranch, l, ξ]
    ring
  let T := (N:ℝ)^q / l^m
  let M := C₀ * T * l⁻¹^2
  let r (k : Space3) := exteriorDensity (l⁻¹ • (k-ξ))
  let P (k : Space3) := M^2 * r k^2
  have hP : Integrable P :=
    (exteriorDensity_sq_shift_integrable ξ (inv_pos.mpr hlpos)).const_mul _
  have hNorm (k : Space3) (a : Component) : ‖(A-B) k a‖^2 ≤ P k := by
    rcases a with ⟨i, j⟩ | ⟨⟩
    · have hBound := slotTailBranch_bound hl hD (hb k).1 (hb k).2 N q m y ξ k hξ
        (H i j) (hDecay _ (hH i j))
        (fun hk => pow_le_pow_left₀ (by positivity) ((hSep k hk).trans (le_add_of_nonneg_left zero_le_one)) m)
      have hPoint : ‖(A-B) k (tt i j)‖ ≤ M * r k := by
        rw [hApply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg c.hbar),
          Real.norm_of_nonneg (mul_nonneg (hb k).1 (Real.sqrt_nonneg _))]
        exact (mul_le_mul_of_nonneg_left hBound (Real.sqrt_nonneg _)).trans_eq
          (by dsimp only [M, C₀, T, r]; ring)
      exact (pow_le_pow_left₀ (norm_nonneg _) hPoint 2).trans_eq (mul_pow _ _ _)
    · change ‖(A-B) k sc‖^2 ≤ P k
      rw [hDifference]
      simp only [A, toEnergy, weightedAmp, Pi.smul_apply, pilotGrazingSpectrum, sc,
        Sum.elim_inr, smul_zero, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
      dsimp only [P]
      positivity
  have hMass : (∫ k, P k) ≤ I*C₀^2*T^2 := by
    dsimp only [P, r]
    rw [integral_const_mul, exteriorDensity_sq_integral ξ (inv_pos.mpr hlpos)]
    change M^2 * (((l⁻¹)^3)⁻¹ * I) ≤ _
    have hEq : M^2 * (((l⁻¹)^3)⁻¹ * I) = (I*C₀^2*T^2) * l⁻¹ := by
      dsimp only [M]
      field_simp
    rw [hEq]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hl)
  have hTail : normAmp (A-B) ≤ C*T := by
    apply le_of_sq_le_sq _ (by dsimp only [C, T]; positivity)
    rw [spectrumRepair_norm_sq, mul_pow]
    change (∫ k, ScalarModel.sq (A-B) k) ≤ C^2*T^2
    rw [show C^2 = (Fintype.card Component : ℝ) * I * C₀^2 from Real.sq_sqrt (by positivity)]
    have hInt (a : Component) : Integrable (fun k => ‖(A-B) k a‖^2) :=
      ((hA a).sub (hB a)).integrable_norm_pow (by decide)
    calc
      _ = ∑ a : Component, ∫ k, ‖(A-B) k a‖^2 := integral_finsetSum _ fun a _ => hInt a
      _ ≤ ∑ _ : Component, I*C₀^2*T^2 :=
        Finset.sum_le_sum fun a _ => (integral_mono (hInt a) hP (fun k => hNorm k a)).trans hMass
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  refine hTail.trans ?_
  calc
    _ ≤ (N:ℝ) * ((N:ℝ)^q / (N:ℝ)^m) :=
      mul_le_mul ((le_max_right _ _).trans hn)
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hnpos _) (pow_le_pow_left₀ hnpos.le hnL _))
        (by positivity) (Nat.cast_nonneg N)
    _ = _ := by
      dsimp only [m]
      rw [pow_add, pow_add, pow_one, inv_pow]
      field_simp

end QG.Scalar.Measurements.Stations
