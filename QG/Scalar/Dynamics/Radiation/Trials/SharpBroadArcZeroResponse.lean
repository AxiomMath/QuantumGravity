import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadArcPrices
import QG.Scalar.Fields.Newton.Evolution.HighInactiveResponse
import QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareRate
import QG.Scalar.Geometry.Dirichlet.Agreement

/-! The signed arc gives zero normalized response at a null first amplitude. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Scalar.Dynamics.Einstein
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (coordinates_norm_le_xNorm coordinates_zero x_smul xNorm_smul)
open private high_zero_source high_zero_energy from QG.Scalar.Fields.Newton.Evolution.HighInactiveResponse
open private inactive_flight_ae_zero inactive_drift_ae_zero from QG.Scalar.Fields.Newton.Evolution.HighInactivePulse
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private tangent_coordinates_congr from QG.Scalar.Geometry.Flow.TangentLaws

set_option autoImplicit false

/-- The normalized response at a null first profile with a valid order-three label. -/
theorem broad_arc_zero_response_weighted {c : Constants} {Y : Realized c} (e : Canonical.Background Y)
    {T : ℝ} {F v G : ℕ → ℝ → Amp} {L b : ℕ → ℝ} {z : ℕ → Amp} {u : Amp}
    {W : Canonical.RadialDelay.Windows} {δ a : ℝ}
    (hs : SmallSignal L b) (hδ : 0 < δ) (ha : 0 < a) (hu : Amplitude u)
    (hw : Amplitude (weightAmp (labelWeight 3) u)) (he : u =ᵐ[volume] 0)
    (hF : ∀ᶠ n in atTop, ∀ s, Amplitude (F n s))
    (hz : ∀ᶠ n in atTop, z n =ᵐ[volume] F n T - F n 0)
    (hd : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T,
      Amplitude (v n s) ∧ HasDerivAt (fun r => ampLp (F n r)) (ampLp (v n s)) s ∧
        toEnergy c (v n s) =ᵐ[volume] vectorField (G n s))
    (hB : ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T,
      X 1 (G n s) ∧ xNorm 1 (G n s) ≤ C * (broadShareCost W δ a L b n * (b n)^2)^2) :
    Tendsto (fun n => coordinates 0 (toEnergy c (((b n)^2)⁻¹ • z n)) -
      (1 - broadShare W δ a (L n) (b n)) •
        (responseFlightSource e u T - responseDriftPart c (L n) u T)) atTop (𝓝 0) := by
  obtain ⟨C, _, hB⟩ := hB
  let cost := broadShareCost W δ a L b
  have hRate : Tendsto (fun n => cost n ^ 2 * |b n|) atTop (𝓝 0) :=
    broad_share_rate (W := W) hδ ha hs
  have hSmall : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using (tendsto_nhds_of_tendsto_nhdsWithin hs.2).abs
  have hBound : Tendsto (fun n => (3*C*|T|) * (cost n^2 * |b n|) * |b n|) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hRate.const_mul (3*C*|T|)).mul hSmall
  have hb : ∀ᶠ n in atTop, b n ≠ 0 := hs.2.eventually self_mem_nhdsWithin
  have hLimit : Tendsto (fun n => coordinates 0 (toEnergy c (((b n)^2)⁻¹ • z n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hBound
    filter_upwards [hF, hz, hd, hB, hb] with n hFn hzn hdn hBn hbn
    let y := toEnergy c (F n T - F n 0)
    let β := (b n)^2
    have hβ : 0 ≤ β := sq_nonneg _
    have hEnergy := (broad_arc_prices hFn
      (fun s hs => (hdn s hs).1) (fun s hs => (hdn s hs).2.1) (fun s hs => (hdn s hs).2.2)
      0 (B := C * (cost n * β)^2) hBn).1
    have hCoordinates : coordinates 0 (toEnergy c (β⁻¹ • z n)) =
        coordinates 0 (β⁻¹ • y) := by
      apply tangent_coordinates_congr
      filter_upwards [hzn] with k hk
      simp only [y, toEnergy, weightedAmp, Pi.smul_apply, hk]
      exact smul_comm (Real.sqrt (c.hbar * ‖k‖)) β⁻¹ ((F n T - F n 0) k)
    change ‖coordinates 0 (toEnergy c (β⁻¹ • z n))‖ ≤ _
    rw [hCoordinates]
    calc
      _ ≤ xNorm 0 (β⁻¹ • y) := coordinates_norm_le_xNorm (x_smul _ hEnergy.1)
      _ = β⁻¹ * xNorm 0 y := by rw [xNorm_smul _ hEnergy.1, abs_of_nonneg (inv_nonneg.mpr hβ)]
      _ ≤ β⁻¹ * ((3 * (C * (cost n * β)^2)) * |T|) :=
        mul_le_mul_of_nonneg_left hEnergy.2 (inv_nonneg.mpr hβ)
      _ = (3*C*|T|) * (cost n^2 * |b n|) * |b n| := by
        rw [show (3*C*|T|) * (cost n^2 * |b n|) * |b n| =
          (3*C*|T|) * (cost n^2 * |b n|^2) by ring, sq_abs]
        dsimp only [β]
        field_simp [hbn]
  have hSource := high_zero_source e hu hw he T
  have hDrift (l : ℝ) (hl : 1 ≤ l) : responseDriftPart c l u T = 0 := by
    have hIn := inactive_flight_ae_zero T (inactive_drift_ae_zero (lateShear c) hl hu he)
    have hOut := inactive_drift_ae_zero (lateShear c) hl (freeFlight_valid T hu)
      (inactive_flight_ae_zero T he)
    have hDiff := hIn.sub hOut
    rw [sub_zero] at hDiff
    exact (tangent_coordinates_congr 0 (high_zero_energy c hDiff)).trans (coordinates_zero _)
  apply hLimit.congr'
  filter_upwards [hs.1.eventually_ge_atTop (1:ℝ)] with n hn
  rw [hSource, hDrift _ hn, sub_self, smul_zero, sub_zero]

theorem broad_arc_zero_response {c : Constants} {Y : Realized c} (e : Canonical.Background Y)
    {T : ℝ} {F v G : ℕ → ℝ → Amp} {L b : ℕ → ℝ} {z : ℕ → Amp} {u : Amp}
    {W : Canonical.RadialDelay.Windows} {δ a : ℝ}
    (hs : SmallSignal L b) (hδ : 0 < δ) (ha : 0 < a) (hu : Annular u) (he : u =ᵐ[volume] 0)
    (hF : ∀ᶠ n in atTop, ∀ s, Amplitude (F n s))
    (hz : ∀ᶠ n in atTop, z n =ᵐ[volume] F n T - F n 0)
    (hd : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T,
      Amplitude (v n s) ∧ HasDerivAt (fun r => ampLp (F n r)) (ampLp (v n s)) s ∧
        toEnergy c (v n s) =ᵐ[volume] vectorField (G n s))
    (hB : ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T,
      X 1 (G n s) ∧ xNorm 1 (G n s) ≤ C * (broadShareCost W δ a L b n * (b n)^2)^2) :
    Tendsto (fun n => coordinates 0 (toEnergy c (((b n)^2)⁻¹ • z n)) -
      (1 - broadShare W δ a (L n) (b n)) •
        (responseFlightSource e u T - responseDriftPart c (L n) u T)) atTop (𝓝 0) :=
  broad_arc_zero_response_weighted e hs hδ ha hu.1 (response_annular_label_weight hu 3) he hF hz hd hB

end QG.Scalar.Dynamics.Radiation
