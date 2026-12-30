import QG.Scalar.Measurements.Stations.Ward.StationWardDistributionPullback
import QG.Scalar.Measurements.Stations.Ward.StationWardRapidUnit
import QG.Scalar.Measurements.Stations.Ward.StationWardRapidRiesz
import QG.Scalar.Measurements.Stations.Ward.StationWardSmoothRiesz
import QG.Scalar.Geometry.Normalization.DifferenceCalculus

/-! A single screened rapid estimate yields an unscreened representative at that order. -/

open Filter MeasureTheory Metric QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry.DifferenceProof (amplitudeReal mapValid)
open private annular_xWeight from QG.Scalar.Fields.Reconstruction.ReconstructRank

set_option autoImplicit false

/-- Recover the physical reading at order `m` from rapid annular tests
on a screen whose inverse is bounded at the initial order `j`. -/
theorem stationWardDistributionScreen {L : Amp → ℝ} {j m : ℕ} {a : Amp}
    (ha : Amplitude a) (read : ∀ f, Annular f → L f = 2 * (pairAmp (xWeight j f) a).im)
    {T : Tangent} (direct : ∀ {f : Amp}, Annular f → X j (T.direct f))
    {D : ℝ} (hD : 0 ≤ D)
    (inverse : ∀ {f : Amp}, X j f → X j (T.inverse f) ∧ xNorm j (T.inverse f) ≤ D * xNorm j f)
    (order : ∀ {f : Amp}, X m f → X m (T.inverse f))
    (rapid : ∃ M ≥ (0:ℝ), ∀ᶠ s : ℝ in atTop, ∀ p : Space3, ‖p‖ = 1 →
      ∀ z : Amp, Annular z → normAmp z = 1 → tsupport z ⊆ ball (s^2 • p) 10 →
      ∀ ε > (0:ℝ), ∃ f : Amp, Annular f ∧ xNorm j (f - T.inverse z) ≤ ε ∧
        |L f| ≤ M / (1+s^2)^(m+2) + ε) :
    ∃ v, Amplitude v ∧ X m v ∧ ∀ f, Annular f → L f = 2 * (pairAmp f v).im := by
  let V (z : Amp) := 2 * (pairAmp (xWeight j (T.inverse z)) a).im
  have hReg {f : Amp} (hf : Annular f) : X j (T.inverse f) :=
    (inverse (annular_xWeight hf j).1).1
  have hLin (f : Amp) (hf : Annular f) (g : Amp) (hg : Annular g) (t : ℝ) :
      V (f + t • g) = V f + t * V g := by
    have hAffine : T.inverse (f + t • g) =ᵐ[volume] T.inverse f + t • T.inverse g := by
      simpa only [add_comm] using (T.continuous.2.choose_spec g hg.1).2.2 f hf.1 t
    have hWeight : xWeight j (T.inverse (f + t • g)) =ᵐ[volume]
        xWeight j (T.inverse f) + t • xWeight j (T.inverse g) := by
      filter_upwards [hAffine] with k hk
      simp only [xWeight, weightedAmp, hk, Pi.add_apply, Pi.smul_apply, smul_add,
        smul_comm (bracket k ^ j) t]
    dsimp only [V]
    rw [realFrame_pair_congr hWeight EventuallyEq.rfl,
      pair_add_left (hReg hf) (amplitudeReal t (hReg hg)) ha,
      ← Complex.coe_smul, pair_smul_left, Complex.conj_ofReal, Complex.add_im, Complex.im_ofReal_mul]
    ring
  let C := 2 * normAmp a * D
  have haNonneg : 0 ≤ normAmp a := Real.sqrt_nonneg _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hBound (f : Amp) (hf : Annular f) : |V f| ≤ C * xNorm j f := by
    dsimp only [V]
    rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    calc
      _ ≤ 2 * (normAmp (xWeight j (T.inverse f)) * normAmp a) :=
        mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (pair_bound (hReg hf) ha))
          (by norm_num)
      _ = (2 * normAmp a) * xNorm j (T.inverse f) := by unfold xNorm; ring
      _ ≤ (2 * normAmp a) * (D * xNorm j f) :=
        mul_le_mul_of_nonneg_left (inverse (annular_xWeight hf j).1).2 (by positivity)
      _ = _ := by dsimp only [C]; ring
  have hRapid : ∃ M ≥ (0 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ p : Space3, ‖p‖ = 1 →
      ∀ z : Amp, Annular z → normAmp z = 1 → tsupport z ⊆ ball (s^2 • p) 10 →
        |V z| ≤ M / (1+s^2)^(m+2) := by
    obtain ⟨M, hM, hApprox⟩ := rapid
    refine ⟨M, hM, ?_⟩
    filter_upwards [hApprox] with s hs
    intro p hp z hz hNorm hSupp
    let ε (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : Tendsto ε atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    choose f hf hNear hPrice using fun n =>
      hs p hp z hz hNorm hSupp (ε n) (by dsimp only [ε]; positivity)
    have hConv : Tendsto (fun n => xNorm j (f n - T.inverse z)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => Real.sqrt_nonneg _) hNear hε
    have hPair := stationWardDistributionLimit ha (fun n => (annular_xWeight (hf n) j).1)
      (hReg hz) hConv
    have hRead : Tendsto (fun n => L (f n)) atTop (𝓝 (V z)) :=
      hPair.congr (fun n => (read (f n) (hf n)).symm)
    have hUpper : Tendsto (fun n => M / (1+s^2)^(m+2) + ε n) atTop
        (𝓝 (M / (1+s^2)^(m+2))) := by
      simpa only [add_zero] using hε.const_add (M / (1+s^2)^(m+2))
    exact le_of_tendsto_of_tendsto' hRead.abs hUpper hPrice
  have hUnit := stationWardRapidUnit hLin hC hBound m hRapid
  have hWeight := stationWardRapidWeight hLin hC hBound m hUnit
  obtain ⟨b, hb, hbOrder, hbRead⟩ := stationWardOrderRiesz hLin m hWeight
  refine ⟨T.inverse b, mapValid T.continuous.2 hb, order hbOrder, ?_⟩
  intro f hf
  rw [read f hf]
  exact stationWardDistributionPullback direct hD inverse ha hb hbRead f hf

end QG.Scalar.Measurements.Stations
