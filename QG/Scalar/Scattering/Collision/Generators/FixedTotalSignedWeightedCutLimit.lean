import QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedGeneratorCutSecant
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrbitContinuity

/-! Count removal in the weighted signed secant at fixed log masses. -/

noncomputable section
open Filter MeasureTheory NormedSpace Set
open scoped Interval Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private signedDuHamel_reverse_mem from QG.Scalar.Scattering.Collision.Mixed.WeightedSignedDuhamel

variable {P : Four} {hP : P ∈ futureCone}

local notation "H" => fixedTotalOccupationSumHilbert P hP
local notation "Fibre" => FixedTotalOccupationSum P hP

local instance : NormedSpace ℝ (Op H) := NormedSpace.restrictScalars ℝ ℂ _
local instance : ContinuousSMul ℝ (Op H) :=
  ⟨show Continuous (fun p : ℝ × Op H => (p.1 : ℂ) • p.2) from
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩

set_option maxHeartbeats 1500000 in
/-- Exact signed finite-cut slopes pass to the realized weighted group
along the original signed interval. The finite-cut generator secants
are the encoded differences of the physical cutoff operators. -/
theorem fixedTotalSignedWeightedGroup_cutSlope_limit
    (α γ β η : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (T : ℕ → ℝ → Op H)
    (hT : ∀ N y (u : Fibre), fixedTotalOccupationCut N (T N y u) = T N y u)
    (L R : ℕ → ℝ → Op H) (L₀ R₀ : ℝ → Op H) (B₀ : Op H)
    (F : ℕ → ℝ → Fibre) (F₀ : ℝ → Fibre) (x y t : ℝ) (u : Fibre)
    {Cₗ Cᵣ Cᵦ : ℝ} (hCₗ : 0 ≤ Cₗ) (hCᵦ : 0 ≤ Cᵦ)
    (hL : ∀ N, ∀ s ∈ uIcc 0 t, ∀ v, fixedTotalWeightDecode η hη (L N s v) =
      exp (s • (Complex.I • T N x)) (fixedTotalWeightDecode β hβ v))
    (hR : ∀ N, ∀ s ∈ uIcc 0 t, ∀ v, fixedTotalWeightDecode γ hγ (R N s v) =
      exp (s • (Complex.I • T N y)) (fixedTotalWeightDecode α hα v))
    (hF : ∀ N z, fixedTotalWeightDecode η hη (F N z) =
      exp (t • (Complex.I • T N z)) (fixedTotalWeightDecode α hα u))
    (hLb : ∀ N, ∀ s ∈ uIcc 0 t, ‖L N s‖ ≤ Cₗ) (hRb : ∀ N, ∀ s ∈ uIcc 0 t, ‖R N s‖ ≤ Cᵣ)
    (hLc : ∀ N v, ContinuousOn (fun s => L N s v) (uIcc 0 t))
    (hRc : ∀ N, ContinuousOn (fun s => R N s u) (uIcc 0 t))
    (hLt : ∀ s ∈ uIcc 0 t, ∀ v, Tendsto (fun N => L N s v) atTop (𝓝 (L₀ s v)))
    (hRt : ∀ s ∈ uIcc 0 t, ∀ v, Tendsto (fun N => R N s v) atTop (𝓝 (R₀ s v)))
    (hFx : Tendsto (fun N => F N x) atTop (𝓝 (F₀ x)))
    (hFy : Tendsto (fun N => F N y) atTop (𝓝 (F₀ y))) :
    let B (N : ℕ) := slope (fun z => fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T N z)) x y
    (∀ N, ‖B N‖ ≤ Cᵦ) →
    Tendsto B atTop (𝓝 B₀) →
    slope F₀ x y = ∫ s in 0..t, L₀ (t-s) (B₀ (R₀ s u)) := by
  intro B hBb hBt
  have hFlim : Tendsto (fun N => slope (F N) x y) atTop (𝓝 (slope F₀ x y)) := by
    simpa only [slope_def_module] using (hFy.sub hFx).const_smul (y-x)⁻¹
  have hM (N : ℕ) :
      AEStronglyMeasurable (fun s => L N (t-s) (B N (R N s u))) (volume.restrict (uIoc 0 t)) :=
    aeStronglyMeasurable_fixedTotalWeightedDuhamel_integrand t u (L N) (R N) (B N) Cₗ
      (hLc N) (hRc N) (hLb N)
  have heq (N : ℕ) : slope (F N) x y = ∫ s in 0..t, L N (t-s) (B N (R N s u)) := by
    let D := fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T N y) -
      fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T N x)
    have hD : AEStronglyMeasurable (fun s => L N (t-s) (D (R N s u))) (volume.restrict (uIoc 0 t)) :=
      aeStronglyMeasurable_fixedTotalWeightedDuhamel_integrand t u (L N) (R N) D Cₗ
        (hLc N) (hRc N) (hLb N)
    have hDnorm : ∀ᵐ s ∂volume.restrict (uIoc 0 t),
        ‖L N (t-s) (D (R N s u))‖ ≤ Cₗ * (‖D‖ * (Cᵣ * ‖u‖)) := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      have hs' := uIoc_subset_uIcc hs
      have hrs := signedDuHamel_reverse_mem hs'
      exact ((L N (t-s)).le_of_opNorm_le (hLb N (t-s) hrs) _).trans
        (mul_le_mul_of_nonneg_left ((D.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((R N s).le_of_opNorm_le (hRb N s hs') _) (norm_nonneg D))) hCₗ)
    have hmajor : Continuous (fun _ : ℝ => Cₗ * (‖D‖ * (Cᵣ * ‖u‖))) := continuous_const
    have hCᵣ : 0 ≤ Cᵣ := (norm_nonneg (R N 0)).trans (hRb N 0 (left_mem_uIcc ..))
    have hi := (hmajor.intervalIntegrable (μ := volume) 0 t).mono_fun hD
      (by simpa only [Filter.EventuallyLE, Real.norm_of_nonneg (by positivity : 0 ≤ Cₗ * (‖D‖ * (Cᵣ * ‖u‖)))] using hDnorm)
    exact fixedTotalSignedWeightedGroup_cut_slope α γ β η hα hγ hβ hη N (T N) (hT N)
      (L N) (R N) (F N) x y t u (hL N) (hR N) (hF N) hi
  have hI := tendsto_weighted_signed_duhamel t u L R B L₀ R₀ B₀
    hCₗ hCᵦ hLb hRb hBb hLt hRt (fun v => (ContinuousLinearMap.apply ℂ Fibre v).continuous.tendsto _ |>.comp hBt) hM
  exact tendsto_nhds_unique hFlim (hI.congr' (Eventually.of_forall fun N => (heq N).symm))

end QG.Scalar.Scattering
