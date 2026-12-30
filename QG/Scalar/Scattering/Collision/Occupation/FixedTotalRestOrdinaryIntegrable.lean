import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryCoeff

/-! Absolute integrability of individual physical ordinary Wick terms. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

local notation "RestSector" n => fixedTotalOccupation n (1,0) unitOccupationTotal_future
local notation "μ[" a "," b "," n "]" => fixedTotalSpectatorMeasure a b n (1,0)

theorem integrable_fixedTotalOrdinaryCoeff (A : CollisionData) (c : Constants)
    (S : Set ℕ) (a b n : ℕ) (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
    (l : Spins (2+(a+n))) (r : Spins (2+(b+n)))
    (u : RestSector (a+n)) (v : RestSector (b+n)) {B D : ℝ} (hB : 0 ≤ B)
    (hpoint : ∀ p q, total p = total q → (total p).1 ≤ D →
      ‖energyNormalizedOrdinary A c p q i j‖ * invariantMass (total p) ^ (a+b) ≤ B)
    {P : Four} (hP : P ∈ futureCone) (hPD : P.1 ≤ D) :
    Integrable (fun z => conj (fixedTotalOccupationWave v z.2 r) *
      fixedTotalOrdinaryCoeff A c S a b n i j k l r P z *
      fixedTotalOccupationWave u z.1 l) (μ[a,b,n]) := by
  let ξ (z : SpectatorShells a b n) :=
    (spectatorActiveShell a n z.1, spectatorActiveShell b n z.2)
  let σ (z : SpectatorShells a b n) := ordinaryMassBalance a b (ξ z)
  let C := B * Real.sqrt (D^(2+a)) * Real.sqrt (D^(2+b))
  let J (z : SpectatorShells a b n) := fixedTotalOrdinaryEnvelope a b C (ξ z)
  let U (z : SpectatorShells a b n) := fixedTotalOccupationWave u z.1 l
  let V (z : SpectatorShells a b n) := fixedTotalOccupationWave v z.2 r
  let M := fixedTotalOrdinaryCoeff A c S a b n i j k l r P
  let X (z : SpectatorShells a b n) := ENNReal.ofReal (Real.sqrt (J z * σ z)) * ‖U z‖ₑ
  let Y (z : SpectatorShells a b n) := ENNReal.ofReal (Real.sqrt (J z * (σ z)⁻¹)) * ‖V z‖ₑ
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hB (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hσ (z) : 0 < σ z := positive_ordinaryMassBalance a b (ξ z)
  have hJ (z) : 0 ≤ J z := div_nonneg hC (pow_nonneg (Real.sqrt_nonneg _) _)
  have hm := measurable_fixedTotalOrdinaryCoeff A c S a b n i j k l r hP
  have hξ : Measurable ξ :=
    ((measurable_spectatorActiveShell a n).comp measurable_fst).prodMk
      ((measurable_spectatorActiveShell b n).comp measurable_snd)
  have hσm : Measurable σ := (measurable_ordinaryMassBalance a b).comp hξ
  have hJm : Measurable J := (measurable_fixedTotalOrdinaryEnvelope a b C).comp hξ
  have hU : Measurable U := (measurable_fixedTotalOccupationWave u l).comp measurable_fst
  have hV : Measurable V := (measurable_fixedTotalOccupationWave v r).comp measurable_snd
  have hX : Measurable X := ((hJm.mul hσm).sqrt.ennreal_ofReal).mul hU.enorm
  have hY : Measurable Y := ((hJm.mul hσm.inv).sqrt.ennreal_ofReal).mul hV.enorm
  have hf : Measurable (fun z => conj (V z) * M z * U z) :=
    ((Complex.continuous_conj.measurable.comp hV).mul hm).mul hU
  refine ⟨hf.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have hprod : (fun z => ‖conj (V z) * M z * U z‖ₑ) ≤ᵐ[μ[a,b,n]] (fun z => X z * Y z) := by
    filter_upwards [ae_fixedTotalOrdinaryCoeff_bound A c S a b n i j k l r hB hpoint] with z hz
    have he : ENNReal.ofReal (Real.sqrt (J z * σ z)) *
        ENNReal.ofReal (Real.sqrt (J z * (σ z)⁻¹)) = ENNReal.ofReal (J z) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (mul_nonneg (hJ z) (hσ z).le),
        show J z * σ z * (J z * (σ z)⁻¹) = (J z)^2 from by field_simp [(hσ z).ne'],
        Real.sqrt_sq (hJ z)]
    have hMz : ‖M z‖ₑ ≤ ENNReal.ofReal (J z) := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hz P hP hPD)
    rw [enorm_mul, enorm_mul, RCLike.enorm_conj]
    calc
      _ ≤ ‖V z‖ₑ * ENNReal.ofReal (J z) * ‖U z‖ₑ :=
        mul_le_mul' (mul_le_mul' le_rfl hMz) le_rfl
      _ = _ := by rw [← he]; dsimp only [X, Y]; ac_rfl
  refine lt_of_le_of_lt (lintegral_mono_ae hprod) ?_
  have hHolder : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (μ[a,b,n]) hHolder hX.aemeasurable hY.aemeasurable)
    |>.trans_lt ?_
  apply lt_top_iff_ne_top.mpr
  apply ENNReal.mul_ne_top <;> apply ENNReal.rpow_ne_top_of_nonneg (by norm_num)
  · have hx : (∫⁻ z, X z ^ (2 : ℝ) ∂μ[a,b,n]) ≤
        (ENNReal.ofReal C * occupationRestMeasure b univ) * ENNReal.ofReal (‖u‖ ^ 2) := by
      simp only [ENNReal.rpow_two, X, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_nonneg (hJ _) (hσ _).le), J, σ, U]
      exact (fixedTotalRestOrdinaryEnvelope_moments a b n hC u v l r).1
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ENNReal.ofReal_ne_top) hx
  · have hy : (∫⁻ z, Y z ^ (2 : ℝ) ∂μ[a,b,n]) ≤
        (ENNReal.ofReal C * occupationRestMeasure a univ) * ENNReal.ofReal (‖v‖ ^ 2) := by
      simp only [ENNReal.rpow_two, Y, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_nonneg (hJ _) (inv_nonneg.mpr (hσ _).le)), J, σ, V]
      exact (fixedTotalRestOrdinaryEnvelope_moments a b n hC u v l r).2
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ENNReal.ofReal_ne_top) hy

end QG.Scalar.Scattering
