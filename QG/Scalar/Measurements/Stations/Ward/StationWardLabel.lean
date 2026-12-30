import QG.Boson.LabelShift
import QG.Approximation.Symbols.Flat

/-! The positive-parameter amplitude identifies the physical label. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson

set_option autoImplicit false

/-- Real symplectic separation recovers both components of a label from its amplitude. -/
theorem stationWardLabel {h : ℝ} (hh : 0 < h) : Function.Injective (amplitude h) := by
  intro z w hw
  let d := z - w
  have ha : amplitude h d = 0 := by
    simp only [d, amplitude_sub_label, hw, sub_self]
  have hs (v : Label) : sigma d v = 0 := by
    rw [amplitude_sigma hh, ha]
    simp [pairAmp]
  have hflat (v : Slice) : flat v 0 = 0 := by
    rw [Approximation.flat_eq_inner, map_zero, inner_zero_right]
  have hq : d.1 = 0 := by
    by_contra hq
    exact (Approximation.flat_pos _ hq).ne' (by
      simpa only [sigma, hflat, sub_zero] using hs (0, d.1))
  have hp : d.2 = 0 := by
    by_contra hp
    exact (Approximation.flat_pos _ hp).ne' (by
      simpa only [sigma, hflat, zero_sub, neg_eq_zero] using hs (d.2, 0))
  exact sub_eq_zero.mp (show d = 0 from Prod.ext hq hp)

end QG.Scalar.Measurements.Stations
