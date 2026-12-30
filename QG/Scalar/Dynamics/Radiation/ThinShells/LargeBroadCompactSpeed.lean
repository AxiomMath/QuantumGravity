import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadCompactCurves
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadCompactWeight
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSpeedSupport

/-! Total boundedness along the retained opening flow in unit-scale
laboratory coordinates. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Einstein (openingSpeed opening_speed_lip opening_speed_support)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- For the fixed retained shell lists, a uniformly bounded collection
of order-two laboratory trajectories preserves the total boundedness of
the weighted initial data in the order-two label norm. -/
theorem broad_compact_speed {N : ℕ} {c : Constants}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) {δ a : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (j : ℕ) (M T : Finset ℕ) {D : ℝ} (hD : 0 < D)
    {ι : Type} (f : ι → ℝ → Amp) (hv : ∀ i t, Amplitude (f i t))
    (hw : ∀ i t m, Amplitude (weightAmp (labelWeight m) (f i t)))
    (h₀ : TotallyBounded (range fun i => ampLp (weightAmp (labelWeight 2) (f i 0))))
    (hBound : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      normAmp (weightAmp (labelWeight 2) (f i t)) ≤ D)
    (hDeriv : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun s => ampLp (weightAmp (labelWeight 2) (f i s)))
        (ampLp (weightAmp (labelWeight 2)
          (openingSpeed C w δ a j M T (show (1 : ℝ) ≤ 1 from le_rfl) (hv i t)))) t) :
    TotallyBounded {u : RealFrameAmbient | ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, ampLp (weightAmp (labelWeight 2) (f i t)) = u} := by
  let speed (i : ι) (t : ℝ) :=
    openingSpeed C w δ a j M T (L := 1) le_rfl (hv i t)
  let path (i : ι) (t : ℝ) := ampLp (weightAmp (labelWeight 2) (f i t))
  let velocity (i : ι) (t : ℝ) := ampLp (weightAmp (labelWeight 2) (speed i t))
  obtain ⟨K, hK, hLip⟩ := opening_speed_lip C w δ a j M T (L := 1) le_rfl hδ ha D hD
  have hSpeed (i : ι) (t : ℝ) : Amplitude (weightAmp (labelWeight 2) (speed i t)) :=
    (opening_speed_support C w δ a j M T (L := 1) le_rfl (hv i t) (hw i t)).2.1 2
  have hNorm {u v : Amp} (hu : Amplitude (weightAmp (labelWeight 2) u))
      (hv' : Amplitude (weightAmp (labelWeight 2) v)) :
      ‖ampLp (weightAmp (labelWeight 2) u) - ampLp (weightAmp (labelWeight 2) v)‖ =
        normAmp (weightAmp (labelWeight 2) (u-v)) := by
    rw [← ampLp_sub hu hv', ampLp_norm (amplitude_sub hu hv'), weightAmp_sub]
  have hVelocity (i i' : ι) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      ‖velocity i t - velocity i' t‖ ≤ K*‖path i t - path i' t‖ := by
    dsimp only [velocity, path]
    rw [hNorm (hSpeed i t) (hSpeed i' t), hNorm (hw i t 2) (hw i' t 2)]
    exact hLip (hv i t) (hv i' t) (hw i t) (hw i' t) (hBound i t ht) (hBound i' t ht)
  exact broad_compact_curves path velocity h₀ hK hDeriv hVelocity

end QG.Scalar.Dynamics.Radiation
