import QG.Scalar.Measurements.Survey.Estimation.StationForceClip
import QG.Scalar.Measurements.Survey.Estimation.StationForceLaw
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

/-! The stationary rim command satisfies the force graph test at every order. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations
open QG.ScalarModel.Stations (Record)
open scoped Interval

namespace QG.Scalar.Measurements.Stations

open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

/-- The force's total absolute integral controls the mean of each reached
coherent column. The same saturation constant bounds clipping on every rim arm. -/
theorem stationForceRim (D : Canonical.PilotSettings.Design) :
    ∃ B ≥ (0:ℝ), ∀ {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {b : ℝ} {χ : Test} {P : Prior e χ b Barriers.modes} {N : ℕ} {L C : ℝ}
    {S : History → Tangent},
    ∀ (T : PilotPlan w P N L C), T.design = D →
    ∀ (β : P.box) (F : Sectors x.H), x.F = F.fock c.hbar →
    ∀ (i : Fin 6) (r : Record), (∃ f y p, T.sites i r = .rim f y p) →
    let a := T.arms i r
    let g := returnedAxis S P a β.val
    Continuous (stationForceVector g a.h) →
    ∀ A ≥ (0:ℝ), (∀ t ∈ tsupport a.h, normAmp (g t) ≤ A) →
    2*A^2*(∫ t in a.start..a.stop, |a.h t|) ≤ D.saturationRadius - 1 →
    ∀ j : ℕ, StationForceTest S T β F i r
      (B * pilotGaussianJet (j+1) * A^(j+1) / (Real.sqrt a.P)^j) := by
  obtain ⟨B, hB, hClip⟩ := stationForceClip D
  refine ⟨B, hB, ?_⟩
  intro c x w e b χ P N L C S T hDesign β F hF i r hSite a g hContinuous A hA hAxis hRadius j
  obtain ⟨f, y, p, hRim⟩ := hSite
  let d := stationForceDisplacement S P β a
  let δ : ℝ := Real.sqrt a.P
  let M := ∫ t in a.start..a.stop, |a.h t|
  have hδ : 1 ≤ δ := Real.one_le_sqrt.mpr (by exact_mod_cast a.levels_positive)
  have hg (t : ℝ) : Amplitude (g t) :=
    Geometry.DifferenceProof.mapValid (S [(P.z β.val, t)]).continuous.2 (a.valid.2.2 t)
  have hStone (t : ℝ) : Stone (w.freeΦ (g t)) (fun s : ℝ => F.displacement (s • g t)) := by
    have h := w.ordinary (g t) (hg t)
    rw [hF] at h
    exact h
  obtain ⟨hPath, _, _⟩ := stationForceIntegral g a.h a.forward.le hg a.valid.2.1 hContinuous
  have hd (t : ℝ) : Amplitude (d t) := (hPath t).1
  have hForceBound (s : ℝ) : ‖stationForceVector g a.h s‖ ≤ A * |a.h s| := by
    by_cases hs : s ∈ tsupport a.h
    · rw [stationForceVector, norm_smul, Complex.norm_real, ampLp_norm (hg s),
        Real.norm_eq_abs, mul_comm (|a.h s|)]
      exact mul_le_mul_of_nonneg_right (hAxis s hs) (abs_nonneg _)
    · have hz : a.h s = 0 := image_eq_zero_of_notMem_tsupport hs
      simp [stationForceVector, hz]
  have hAbs : Continuous (fun s => |a.h s|) := (a.valid.1 0).continuous.abs
  have hPrefixBound (t : ℝ) (ht : t ∈ Set.Icc a.start a.stop) : normAmp (d t) ≤ A * M := by
    rw [← ampLp_norm (hd t), show ampLp (d t) = stationForcePrefix g a.h a.start t from (hPath t).2.1]
    calc
      _ ≤ ∫ s in a.start..t, ‖stationForceVector g a.h s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in a.start..t, A * |a.h s| :=
        intervalIntegral.integral_mono_on ht.1 (hContinuous.norm.intervalIntegrable _ _)
          ((continuous_const.mul hAbs).intervalIntegrable _ _) (fun s _ => hForceBound s)
      _ = A * (∫ s in a.start..t, |a.h s|) := intervalIntegral.integral_const_mul A _
      _ ≤ A * M := mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (ae_of_all _ fun s => abs_nonneg (a.h s)) (hAbs.intervalIntegrable _ _)) hA
  unfold StationForceTest
  rw [hRim, hDesign]
  change ∀ l : Fin a.P, ∀ t ∈ tsupport a.h,
    let v := F.displacement (Real.sqrt l.val • d t) F.vac
    ∀ z, Graph (w.freeΦ (g t)).operator v z →
      ‖z - stationRimField D w δ (g t) v‖ ≤ B * pilotGaussianJet (j + 1) * A ^ (j + 1) / δ ^ j
  intro l t ht v z hz
  let f₀ := Real.sqrt l.val • d t
  have hf₀ : Amplitude f₀ := amplitude_smul (Real.sqrt l.val : ℂ) (hd t)
  have hFBound : normAmp f₀ ≤ δ * (A * M) := by
    rw [show normAmp f₀ = |Real.sqrt l.val| * normAmp (d t) from normAmp_real_smul _ (hd t),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr l.isLt.le))
      (hPrefixBound t (a.valid.2.1 ht)) (Real.sqrt_nonneg _) (zero_le_one.trans hδ)
  have hMean : |2 * (pairAmp f₀ (g t)).im| ≤ (D.saturationRadius - 1) * δ := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ 2 * (normAmp f₀ * normAmp (g t)) := mul_le_mul_of_nonneg_left
        ((Complex.abs_im_le_norm _).trans (pair_bound hf₀ (hg t))) zero_le_two
      _ ≤ 2 * ((δ * (A * M)) * A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hFBound (hAxis t ht)
          (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hFBound)) zero_le_two
      _ = (2 * A ^ 2 * M) * δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hRadius (zero_le_one.trans hδ)
  have hErr := hClip w F (hg t) hf₀ (hStone t) hδ hMean j z hz
  apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le hδ) j)).mpr
  rw [mul_comm]
  exact hErr.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hAxis t ht) _)
    (mul_nonneg hB (Real.sqrt_nonneg _)))

end QG.Scalar.Measurements.Stations
