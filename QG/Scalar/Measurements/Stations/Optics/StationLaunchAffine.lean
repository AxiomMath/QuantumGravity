import QG.Scalar.Measurements.Stations.Optics.StationLaunchGreen
import QG.Scalar.Measurements.Stations.Waves.StationSwitched
import QG.Scalar.Measurements.Stations.Waves.StationWaveConstruct
import QG.Scalar.Measurements.Stations.Waves.StationWaveWard

/-! The compact launch residual gives the affine-band read of one odd mode. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null
open scoped Classical ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationLaunchAffine {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b l r R C : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z}
    (V : Canonical.Null.Inverse Barriers.modes D true C) {Z : StationCellCore} {p : StationCellPoint}
    {I : Band} {X : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} {W : Label → ModeIndex → ℝ × ℝ → ℝ}
    (hb : 0 < b) (hl : l ∈ Ioo 0 b) (hp : p.1.2.2.1 = b) (hR : 1 ≤ R)
    (hChart : StationWaveChart Z p I X b (-(2*b)) (-b) r R u v)
    (hX : StrictMonoOn X (Icc I.A I.B)) (hd : ∀ s ∈ Icc I.A I.B, DifferentiableAt ℝ X s)
    (hWave : StationWaveWard (2*b) (-b) u v W)
    (hRead : StationOddReading V I (stationWaveFace b X W))
    {m : ModeIndex} (hm : m.type = .odd) {F : ℕ → ℝ → ℝ} {y : ℝ → ℝ}
    (hy : ContDiff ℝ ∞ y) (ht : tsupport y ⊆ I.range)
    (hF : StationCellFaceJets I X (Z.potential p (angular m)) 9 y F)
    {Y f : ℝ × ℝ → ℝ} (hY : ContDiff ℝ ∞ Y)
    (hs : ∀ q ∈ tsupport Y, 0 < q.1 ∧ q.1 < l ∧ 0 < q.2)
    (hTr : ∀ q, Y (b-q,q) = F 0 q) (hf : ContDiff ℝ 1 f)
    (hDef : ∀ q : ℝ × ℝ, f q = if q.1+q.2 ≤ b then
      stationWaveResidual (stationWavePotential id u v m) Y q else 0) (w : Label) :
    2 * (pairAmp (amplitude c.hbar w) (V.f (fun j => if j = m then y else 0))).im =
      ∫ s in (0:ℝ)..l, ∫ t in (0:ℝ)..b, W w m (s,t) * f (s,t) := by
  obtain ⟨Ω, ho, hΩ, hu, hv⟩ := hChart.patch
  have hA : 0 < X I.A := (inv_pos.mpr (zero_lt_one.trans_le hR)).trans_le hChart.layer.1
  have hB : X I.B ≤ b := hChart.layer.2.trans hChart.times.2.2.2.le
  obtain ⟨J, hJ⟩ := hF.field (m := m) hp hChart.times.1 (by linarith) hA
    (hB.trans (by linarith)) ho hΩ hu hv hChart.matchFace
  have hProbe := hWave.restrict (show b ≤ 2*b by linarith) (le_refl (-b)) w m hm
  have hGreen := stationLaunchGreen (a := 0) (by linarith : -b ≤ 0) hl.1 hl.2
    hJ hProbe hY hs hTr hf hDef
  have hAffine := stationWaveAffine hX hd hA hB (show b < b-(-b) by linarith)
    hJ hProbe (hF.regular 0 (by decide)).2 hF.trace (G := stationWaveFace b X W w m)
    (fun _ _ => rfl)
  rw [sub_zero] at hGreen
  exact (hGreen.trans (hAffine.trans (hRead w m hm y hy ht))).symm

end QG.Scalar.Measurements.Stations
