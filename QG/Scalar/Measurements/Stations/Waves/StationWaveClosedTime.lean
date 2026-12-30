import QG.Scalar.Measurements.Stations.Waves.StationWaveWard

/-! Regularity of the odd Ward fields on the closed time-radius rectangle. -/

open Set QG.ScalarModel QG.ScalarModel.Null QG.Boson

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

theorem StationWaveWard.closedTime {b l : ℝ}
    {u v : ℝ × ℝ → ℝ} {W : Label → ModeIndex → ℝ × ℝ → ℝ}
    (h : StationWaveWard (2*b) (-b) u v W) (hl : 0 < l) (hb : l < b)
    (w : Label) {m : ModeIndex} (hm : m.type = .odd) :
    ContinuousOn (W w m) (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) b) ∧
    ∀ s ∈ Icc (0:ℝ) l, W w m (s,0) = 0 := by
  have hField := h w m hm
  have hPos := hl.trans hb
  have hAxis (s : ℝ) (hs : s ∈ Icc (0:ℝ) l) :
      ContinuousAt (W w m) (s,0) ∧ W w m (s,0) = 0 := by
    have hs' : s ∈ Icc (-b) (2*b) :=
      ⟨by linarith only [hs.1, hPos], by linarith only [hs.2, hb, hPos]⟩
    obtain ⟨hRegular, hZero⟩ := hField.axis s hs' 0 le_rfl
    simpa only [stationWaveTime_zero] using And.intro hRegular.continuousAt hZero
  refine ⟨?_, fun s hs => (hAxis s hs).2⟩
  intro p hp
  apply ContinuousAt.continuousWithinAt
  rcases hp.2.1.eq_or_lt with hZero | hr
  · rw [show p = (p.1,0) from Prod.ext rfl hZero.symm]
    exact (hAxis p.1 hp.1).1
  · have ht : -b ≤ p.1 := by linarith only [hp.1.1, hPos]
    have hCone : p.1+p.2 ≤ 2*b := by linarith only [hp.1.2, hp.2.2, hb]
    exact (hField.regular p ht hCone hr).continuousAt

end QG.Scalar.Measurements.Stations
