import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadLabelPrice
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadImpulseInput
import QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability

/-! A low-band norm identity and a high-band comparison pay the full label price. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Einstein
open QG.Scalar.Geometry.Dirichlet (normAmp_sub_le_add)
open private annulus_indicator_valid annulus_indicator_contracts
  from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private normAmp_add_bound weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Below the cutoff the annular profile vanishes. Above it the comparison
through the third sequence gives the quadratic price. -/
theorem broad_restricted_price {L b A : ℕ → ℝ} {x y z : ℕ → Amp} {u : Amp}
    (hL : Tendsto L atTop atTop) (hA : ∀ n, 1 ≤ A n)
    (hu : Annular u)
    (hx : MiddleInput (fun n => A n * (b n)^2) (fun n => x n - b n • u))
    (hy : MiddleInput (fun n => |b n|) (fun n => y n - x n))
    (hz : MiddleInput (fun n => A n * (b n)^2) (fun n => z n - x n))
    (hLow : ∀ᶠ n in atTop, let V := {k : Space3 | ‖k‖ < (L n)^(-1/16:ℝ)}
      normAmp (V.indicator (weightAmp (labelWeight 0) (y n))) =
        normAmp (V.indicator (weightAmp (labelWeight 0) (x n))))
    (hHigh : ∀ᶠ n in atTop, let V := {k : Space3 | ‖k‖ < (L n)^(-1/16:ℝ)}
      normAmp (Vᶜ.indicator (weightAmp (labelWeight 0) (y n - z n))) ≤ (b n)^2) :
    ∃ K ≥ (0:ℝ), ∀ᶠ n in atTop,
      normAmp (weightAmp (labelWeight 0) (y n - x n)) ≤ K * (A n * (b n)^2) := by
  let R (n : ℕ) := A n * (b n)^2
  have hR (n : ℕ) : 0 ≤ R n := mul_nonneg (zero_le_one.trans (hA n)) (sq_nonneg _)
  have hScale : ∀ᶠ n in atTop, R n ≤ R n + |b n| :=
    .of_forall fun _ => le_add_of_nonneg_right (abs_nonneg _)
  have hLinear : ∀ᶠ n in atTop, |b n| ≤ R n + |b n| :=
    .of_forall fun n => le_add_of_nonneg_left (hR n)
  have hX : MiddleInput (fun n => R n + |b n|) x := by
    simpa only [sub_add_cancel] using broad_input_add (broad_input_mono hx hScale)
      (broad_input_mono (broad_input_annular hu b) hLinear)
  have hY : MiddleInput (fun n => R n + |b n|) y := by
    simpa only [sub_add_cancel] using broad_input_add (broad_input_mono hy hLinear) hX
  obtain ⟨a, c, ha, _, hSupport⟩ := hu.2.2
  have hCut : ∀ᶠ n in atTop, (L n)^(-1/16:ℝ) ≤ a := by
    simpa only [Function.comp_apply, neg_div] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/16)).comp hL).eventually_le_const ha
  obtain ⟨Kx, hKx, hxSize⟩ := hx.size 0
  obtain ⟨Kz, hKz, hzSize⟩ := hz.size 0
  refine ⟨Kx + Kx + (1 + Kz), by positivity, ?_⟩
  filter_upwards [hCut, hLow, hHigh, hxSize, hzSize] with n hCut hLow hHigh hxSize hzSize
  let V : Set Space3 := {k | ‖k‖ < (L n)^(-1/16:ℝ)}
  have hV : MeasurableSet V := measurableSet_lt measurable_norm measurable_const
  let W := weightAmp (labelWeight 0)
  let w := W (y n - x n)
  have hw : Amplitude w := hy.weighted n 0
  have hXLowEq : V.indicator (W (x n)) = V.indicator (W (x n - b n • u)) := by
    funext k
    by_cases hk : k ∈ V
    · have hku : u k = 0 := hSupport k fun h =>
        (not_lt_of_ge h.1) ((show ‖k‖ < (L n)^(-1/16:ℝ) from hk).trans_le hCut)
      simp only [indicator_of_mem hk, W, weightAmp, Pi.sub_apply, Pi.smul_apply,
        hku, smul_zero, sub_zero]
    · simp only [indicator_of_notMem hk]
  have hXLow : normAmp (V.indicator (W (x n))) ≤ Kx * R n := by
    rw [hXLowEq]
    exact (annulus_indicator_contracts hV (hx.weighted n 0)).trans hxSize
  have hYLow : normAmp (V.indicator (W (y n))) ≤ Kx * R n :=
    hLow.trans_le hXLow
  have hLowDiff : normAmp (V.indicator w) ≤ (Kx + Kx) * R n := calc
    _ = normAmp (V.indicator (W (y n)) - V.indicator (W (x n))) := by
      simp only [w, W, weightAmp_sub, indicator_sub']
    _ ≤ normAmp (V.indicator (W (y n))) + normAmp (V.indicator (W (x n))) :=
      normAmp_sub_le_add (annulus_indicator_valid hV (hY.weighted n 0))
        (annulus_indicator_valid hV (hX.weighted n 0))
    _ ≤ _ := by rw [add_mul]; exact add_le_add hYLow hXLow
  have hYZ : Amplitude (W (y n - z n)) := by
    have he : y n - z n = (y n - x n) - (z n - x n) := by abel
    change Amplitude (weightAmp (labelWeight 0) (y n - z n))
    rw [he, weightAmp_sub]
    exact amplitude_sub (hy.weighted n 0) (hz.weighted n 0)
  have hHighDiff : normAmp (Vᶜ.indicator w) ≤ (1 + Kz) * R n := calc
    _ = normAmp (Vᶜ.indicator (W (y n - z n)) + Vᶜ.indicator (W (z n - x n))) := by
      change normAmp (Vᶜ.indicator (weightAmp (labelWeight 0) (y n - x n))) = _
      rw [← sub_add_sub_cancel (y n) (z n) (x n), weighted_amp_add, indicator_add']
    _ ≤ normAmp (Vᶜ.indicator (W (y n - z n))) + normAmp (Vᶜ.indicator (W (z n - x n))) :=
      normAmp_add_bound (annulus_indicator_valid hV.compl hYZ)
        (annulus_indicator_valid hV.compl (hz.weighted n 0))
    _ ≤ _ := by
      rw [add_mul, one_mul]
      exact add_le_add (hHigh.trans (le_mul_of_one_le_left (sq_nonneg _) (hA n)))
        ((annulus_indicator_contracts hV.compl (hz.weighted n 0)).trans hzSize)
  calc
    normAmp w = normAmp (Vᶜ.indicator w + V.indicator w) := by rw [V.indicator_compl_add_self]
    _ ≤ normAmp (Vᶜ.indicator w) + normAmp (V.indicator w) :=
      normAmp_add_bound (annulus_indicator_valid hV.compl hw) (annulus_indicator_valid hV hw)
    _ = normAmp (V.indicator w) + normAmp (Vᶜ.indicator w) := add_comm _ _
    _ ≤ (Kx + Kx + (1 + Kz)) * R n := by rw [add_mul]; exact add_le_add hLowDiff hHighDiff

end QG.Scalar.Dynamics.Radiation
