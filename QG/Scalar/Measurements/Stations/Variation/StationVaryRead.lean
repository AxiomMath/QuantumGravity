import QG.Scalar.Measurements.Stations.Waves.StationWaveWard
import QG.Scalar.Measurements.Stations.Waves.StationWaveWronskian
import QG.Scalar.Measurements.Stations.Waves.StationWaveAffine
import QG.Scalar.Measurements.Stations.Waves.StationWaveModeSum

/-! Equator readout of the canonical inverse against arbitrary labels. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null
open scoped Classical ContDiff

namespace QG.Scalar.Measurements.Stations

open Filter QG.Boson
open private stationWickIncident_zero from QG.Scalar.Measurements.Stations.QuantumFields.StationWickSpan

set_option autoImplicit false

theorem stationVary_read {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b t C : ℝ} {D : Canonical.Null.Diamond e b z}
    {H : Harmonics} {I : Band} {X : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    {W : Label → ModeIndex → ℝ × ℝ → ℝ} (V : Canonical.Null.Inverse H D true C)
    (hRead : StationOddReading V I (stationWaveFace b X W))
    (hW : StationWaveWard b t u v W) (ht : t < 0)
    (hX : StrictMonoOn X (Icc I.A I.B)) (hd : ∀ s ∈ Icc I.A I.B, DifferentiableAt ℝ X s)
    (hA : 0 < X I.A) (hB : X I.B ≤ b)
    {Y : Profile} (hY : completed D.B Y)
    (hReg : ∀ m, ContDiff ℝ ∞ (Y m) ∧ tsupport (Y m) ⊆ I.range)
    (hOdd : ∀ m, m.type ≠ .odd → Y m = 0)
    {d : ℕ} {F : ℕ → Profile} {J : ModeIndex → ℝ × ℝ → ℝ}
    (hTrace : ∀ m, ∀ s ∈ Icc I.A I.B, F 0 m (X s) = Y m s)
    (hFace : ∀ m, tsupport (F 0 m) ⊆ Ioo (X I.A) (X I.B))
    (hJ : ∀ m, StationWaveField b t d (stationWavePotential id u v m) (J m) (fun i => F i m))
    (w : Label) :
    HasSum (fun m => if m.type = .odd then
      ∫ r in (0:ℝ)..b, W w m (0,r) * stationWaveTime (J m) 1 (0,r) -
        stationWaveTime (W w m) 1 (0,r) * J m (0,r) else 0)
      (2 * (pairAmp (amplitude c.hbar w) (V.f Y)).im) := by
  have hBand : I.A ≤ I.B := by
    unfold Band.A Band.B
    linarith only [I.inside.1]
  have hb : 0 < b := hA.trans_le
    ((hX.monotoneOn (left_mem_Icc.mpr hBand) (right_mem_Icc.mpr hBand) hBand).trans hB)
  have hCut : (0:ℝ) ∈ Ico t b := ⟨ht.le,hb⟩
  have hBefore : b < b-t := by linarith only [ht]
  apply (stationWaveModeSum V hY w).congr_fun
  intro m
  by_cases hm : m.type = .odd
  · rw [ite_eq_left hm]
    have hWronskian :
        (∫ r in (0:ℝ)..b, W w m (0,r) * stationWaveTime (J m) 1 (0,r) -
          stationWaveTime (W w m) 1 (0,r) * J m (0,r)) =
        ∫ r in (0:ℝ)..b, F 0 m r * deriv (fun s => W w m (b-s,s)) r -
          deriv (F 0 m) r * W w m (b-r,r) := by
      simpa only [sub_zero] using stationWaveWronskian hCut (hJ m) (hW w m hm)
    have hAffine := stationWaveAffine hX hd hA hB hBefore (hJ m) (hW w m hm)
      (hFace m) (hTrace m) (G := stationWaveFace b X W w m) (fun _ _ => rfl)
    exact hWronskian.trans (hAffine.trans (hRead w m hm (Y m) (hReg m).1 (hReg m).2))
  · have hZero : (fun j => if j = m then Y m else 0) = (0 : Profile) := by
      funext j
      simp [hOdd m hm]
    rw [hZero, realFrame_pair_congr EventuallyEq.rfl (stationWickIncident_zero V)]
    simp [hm,pairAmp]

end QG.Scalar.Measurements.Stations
