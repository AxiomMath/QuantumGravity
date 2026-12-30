import QG.Boson.LabelShift
import QG.Scalar.Geometry.Normalization.EpochProjection
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Lattice

/-! Stability of projected wave readings under convergence of label amplitudes. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Scalar.Geometry
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveBoxStable {c : Constants} {d D M : ℝ} (hD : 0 ≤ D)
    {T : ℝ → Label → Label → ℂ} {x y : amplitudeSpace}
    (hc : ∀ w z, ContinuousOn (fun r => T r w z) (Ioo 0 d))
    (hSub : ∀ r ∈ Ioo 0 d, ∀ w z u v, T r (w-u) (z-v) = T r w z - T r u v)
    (bound : ∀ r ∈ Ioo 0 d, ∀ w z, ‖T r w z‖ ≤
      D * (normAmp (amplitude c.hbar w) + normAmp (amplitude c.hbar z)))
    (sharp : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioo 0 d → ∀ η > (0:ℝ),
      ∃ w z : Label, ‖amplitudePoint (amplitude_valid c.quantum w) - x‖ ≤ η ∧
        ‖amplitudePoint (amplitude_valid c.quantum z) - y‖ ≤ η ∧ ‖T r w z‖ ≤ M + η)
    {w z : ℕ → Label}
    (hw : Tendsto (fun j => amplitudePoint (amplitude_valid c.quantum (w j))) atTop (𝓝 x))
    (hz : Tendsto (fun j => amplitudePoint (amplitude_valid c.quantum (z j))) atTop (𝓝 y)) :
    ∀ η > (0:ℝ), ∀ᶠ j in atTop, ∀ r ∈ Ioo 0 d, ‖T r (w j) (z j)‖ ≤ M + η := by
  intro η hη
  let δ := η / (1 + 4 * D)
  have hDenom : 0 < 1 + 4 * D := by positivity
  have hδ : 0 < δ := div_pos hη hDenom
  have hCost : δ + D * ((δ + δ) + (δ + δ)) = η := by
    calc
      _ = δ * (1 + 4 * D) := by ring
      _ = η := div_mul_cancel₀ η hDenom.ne'
  have hLabelNorm (a b : Label) : normAmp (amplitude c.hbar (a-b)) =
      ‖amplitudePoint (amplitude_valid c.quantum a) - amplitudePoint (amplitude_valid c.quantum b)‖ := by
    let ha := amplitude_valid c.quantum a
    let hb := amplitude_valid c.quantum b
    rw [amplitude_sub_label]
    change _ = ‖ampLp (amplitude c.hbar a) - ampLp (amplitude c.hbar b)‖
    rw [← ampLp_sub ha hb, ampLp_norm (amplitude_sub ha hb)]
  have hNear {a b q : amplitudeSpace} (ha : ‖a-q‖ ≤ δ) (hb : ‖b-q‖ ≤ δ) :
      ‖a-b‖ ≤ δ + δ := by
    calc
      ‖a-b‖ = ‖(a-q) - (b-q)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ha hb)
  have hwδ := (tendsto_iff_norm_sub_tendsto_zero.mp hw).eventually (eventually_lt_nhds hδ)
  have hzδ := (tendsto_iff_norm_sub_tendsto_zero.mp hz).eventually (eventually_lt_nhds hδ)
  filter_upwards [hwδ, hzδ] with j hwj hzj
  have hAE : (fun r => max ‖T r (w j) (z j)‖ (M + η)) =ᵐ[volume.restrict (Ioo 0 d)]
      (fun _ => M + η) := by
    apply (ae_restrict_iff' measurableSet_Ioo).2
    filter_upwards [sharp] with r hSharp hr
    obtain ⟨u, v, hu, hv, hValue⟩ := hSharp hr δ hδ
    have hDiff : ‖T r (w j) (z j) - T r u v‖ ≤ D * ((δ + δ) + (δ + δ)) := by
      rw [← hSub r hr]
      refine (bound r hr _ _).trans (mul_le_mul_of_nonneg_left ?_ hD)
      rw [hLabelNorm (w j) u, hLabelNorm (z j) v]
      exact add_le_add (hNear hwj.le hu) (hNear hzj.le hv)
    apply max_eq_right
    calc
      _ ≤ ‖T r (w j) (z j) - T r u v‖ + ‖T r u v‖ := norm_le_norm_sub_add _ _
      _ ≤ D * ((δ + δ) + (δ + δ)) + (M + δ) := add_le_add hDiff hValue
      _ = M + η := by linarith only [hCost]
  have hPoint := Measure.eqOn_open_of_ae_eq hAE isOpen_Ioo
    ((hc (w j) (z j)).norm.sup continuousOn_const) continuousOn_const
  intro r hr
  exact (le_max_left _ _).trans_eq (hPoint hr)

end QG.Scalar.Measurements.Stations
