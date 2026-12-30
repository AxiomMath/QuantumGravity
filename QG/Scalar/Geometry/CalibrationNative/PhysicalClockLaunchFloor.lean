import QG.Scalar.Geometry.CalibrationNative.PhysicalClockReferenceBounds
import QG.Scalar.Geometry.Flow.WordNorm

/-! The common fitted centre remains above the low dyadic threshold. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry

open ScalarModel Boson
open ScalarModel.BH (units e₀ activation Schedule)
open QG.Canonical.BH
open QG.Canonical.ClockMargins (referencePath)
open NativeFractionFit (launchCentres)
open private smooth_amplitude from QG.Scalar.Geometry.CalibrationNative.NativePreparedScalarCurrent

/-- The fitted and reference centres share a strictly positive
Fourier energy floor over the complete activation slab.
This uses only the certified order-zero energy accuracy. -/
theorem launchCentres_clock_energy_floor {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {s : Schedule} (P : FittedPath s a) :
    ∃ b > (0 : ℝ), ∀ᶠ R in atTop, ∀ y ∈ launchCentres P R,
      Amplitude y ∧ Amplitude (toAmp units y) ∧ b ≤ e₀ y := by
  have hOne (i : Bool) := continuation_clock_energy_floor (a.ref i).evolution ((a.ref i).evolution.launch 8)
  choose b hb hFloor using hOne
  let q := min (b false) (b true)
  have hq : 0 < q := lt_min (hb false) (hb true)
  have hSqrt := Real.sqrt_pos.mpr hq
  have hqle (i : Bool) : q ≤ b i := by cases i <;> first | exact min_le_left _ _ | exact min_le_right _ _
  refine ⟨q/4, by positivity, ?_⟩
  filter_upwards [P.follows false, P.follows true, P.accuracy false 0 1, P.accuracy true 0 1,
    eventually_ge_atTop (2 / Real.sqrt q)] with R hf ht hAf hAt hR
  rintro y ⟨i,t,ht',hy⟩
  have hR₀ : 0 < R := (by positivity : 0 < 2 / Real.sqrt q).trans_le hR
  have hInv : R⁻¹ ≤ Real.sqrt q / 2 := by
    rw [← inv_div]
    exact inv_anti₀ (by positivity) hR
  let A := (a.ref i).evolution
  let z := referencePath a i t
  have hz : SmoothEnergy z := (A.lift _).2.1
  have hz₀ : Amplitude z := smooth_amplitude hz
  have hRef : q ≤ e₀ z := (hqle i).trans
    (hFloor i (A.launch 8 + t) (le_add_of_nonneg_right ht'.1))
  rcases hy with rfl | rfl
  · have hFit : motion s P.symbols R (P.z i R) t := by cases i <;> first | exact hf t ht' | exact ht t ht'
    have hy₀ := smooth_amplitude hFit.1
    have hErr : normAmp (P.z i R t - z) ≤ R⁻¹ := by
      rw [← Dirichlet.xNorm_zero_eq_normAmp]
      cases i
      · simpa only [z,referencePath,pow_one] using hAf t ht'
      · simpa only [z,referencePath,pow_one] using hAt t ht'
    have hDiff : normAmp z - normAmp (P.z i R t) ≤ R⁻¹ := by
      apply le_trans _ hErr
      rw [← ampLp_norm hz₀, ← ampLp_norm hy₀, ← ampLp_norm (amplitude_sub hy₀ hz₀), ampLp_sub hy₀ hz₀]
      calc
        _ ≤ |‖ampLp (P.z i R t)‖ - ‖ampLp z‖| := by
          rw [show ‖ampLp z‖ - ‖ampLp (P.z i R t)‖ =
            -(‖ampLp (P.z i R t)‖ - ‖ampLp z‖) by ring]
          exact neg_le_abs _
        _ ≤ _ := abs_norm_sub_norm_le _ _
    have hRefLow : Real.sqrt q ≤ normAmp z := by
      exact (Real.sqrt_le_sqrt hRef).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _))
    have hyLow : Real.sqrt q / 2 ≤ normAmp (P.z i R t) := by linarith only [hInv,hDiff,hRefLow]
    refine ⟨hy₀,hFit.2.1,?_⟩
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt q / 2) hyLow 2
    rw [div_pow, Real.sq_sqrt hq.le] at h
    simpa only [e₀, show (2 : ℝ)^2 = 4 by norm_num] using h
  · exact ⟨hz₀,(A.lift _).2.2.1,(by linarith only [hq] : q / 4 ≤ q).trans hRef⟩

end QG.Scalar.Geometry
