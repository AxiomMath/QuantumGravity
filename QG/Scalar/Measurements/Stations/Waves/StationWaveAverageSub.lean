import QG.Scalar.Measurements.Stations.Waves.StationWaveAverage

/-! The complex time average respects differences of physical labels. -/

noncomputable section

open MeasureTheory
open Set QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveAverageSub {l d : ℝ} (hl : 0 < l) (k : ℤ)
    {W : Label → ModeIndex → QuotientPoint → ℝ} {m : ModeIndex}
    (hc : ∀ w, ContinuousOn (W w m) (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d))
    (hSub : ∀ w v : Label, ∀ t ∈ Ioo (0:ℝ) l, ∀ r ∈ Ioo (0:ℝ) d,
      W (w-v) m (t,r) = W w m (t,r) - W v m (t,r))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) {r : ℝ} (hr : r ∈ Ioo 0 d)
    (w z w' z' : Label) :
    let T := fun x y => stationWaveAverage l k
      (fun p => (W x m p : ℂ) + Complex.I * (W y m p : ℂ)) ψ r
    T (w-w') (z-z') = T w z - T w' z' := by
  intro T
  let F (x y : Label) (t : ℝ) :=
    ((W x m (t,r) : ℂ) + Complex.I * (W y m (t,r) : ℂ)) *
      (ψ t : ℂ) * (fourier k (t : AddCircle l) : ℂ)
  have hMode : Continuous (fun t : ℝ => fourier k (t : AddCircle l)) :=
    (map_continuous (fourier k)).comp (AddCircle.continuous_mk' l)
  have hSlice (x : Label) : ContinuousOn (fun t => W x m (t,r)) (Icc 0 l) :=
    (hc x).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht, Ioo_subset_Icc_self hr⟩)
  have hInt (x y : Label) : IntervalIntegrable (F x y) volume 0 l := by
    have hX := Complex.continuous_ofReal.comp_continuousOn (hSlice x)
    have hY := Complex.continuous_ofReal.comp_continuousOn (hSlice y)
    have hPair := hX.add (continuousOn_const.mul hY :
      ContinuousOn (fun t => Complex.I * (W y m (t,r) : ℂ)) (Icc 0 l))
    exact ((hPair.mul (Complex.continuous_ofReal.comp hψ).continuousOn).mul
      hMode.continuousOn).intervalIntegrable_of_Icc hl.le
  change (∫ t in (0:ℝ)..l, F (w-w') (z-z') t) =
    (∫ t in (0:ℝ)..l, F w z t) - ∫ t in (0:ℝ)..l, F w' z' t
  rw [← intervalIntegral.integral_sub (hInt w z) (hInt w' z')]
  apply intervalIntegral.integral_congr_Ioo_of_le hl.le
  intro t ht
  dsimp only [F]
  rw [hSub w w' t ht r hr, hSub z z' t ht r hr]
  push_cast
  ring

end QG.Scalar.Measurements.Stations
