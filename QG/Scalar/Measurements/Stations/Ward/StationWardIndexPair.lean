import QG.Scalar.Measurements.Stations.Ward.StationWardJets
import QG.Scalar.Geometry.Normalization.Vacuum
import QG.Canonical.CarrierLabels

/-! The index estimate for a pair of signed readings at one frequency. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}
  {u v : QuotientPoint → ℝ}

open QG.Scalar.Geometry (lower_X)
open QG.Canonical.CarrierLabels (smoothLabels)

/-- The two readings use the same degree, frequency, and energy weight. -/
theorem StationRankCone.WardIndex.pair {C : StationRankCone D B θ u v H}
    {T : ℝ} {ψ : QuotientPoint → ℝ} {n m J : ℕ} {A L s : ℝ}
    (price : C.WardIndex ψ T n m A) (hA : 0 ≤ A) (hm : m ≤ J)
    {w z : Label} (hw : Annular (amplitude c.hbar w)) (hz : Annular (amplitude c.hbar z))
    (cw : xNorm J (energyData c w) ≤ L * (1+s^2)^(J+1))
    (cz : xNorm J (energyData c z) ≤ L * (1+s^2)^(J+1))
    {Z Y} (hZ : C.MasterRead (amplitude c.hbar w) Z)
    (hY : C.MasterRead (amplitude c.hbar z) Y)
    (i : ModeIndex) (k : ℤ) {r : ℝ} (hr : 0 < r) :
    (1+1+(i.degree:ℝ)+|(k:ℝ)|)^n *
      ‖stationWaveTimeColumn T (fun t => ψ (t,r)) (Z i) k r +
        Complex.I * stationWaveTimeColumn T (fun t => ψ (t,r)) (Y i) k r‖ ≤
        2*A*L*(1+s^2)^(J+1) := by
  let q : ℝ := 1+1+(i.degree:ℝ)+|(k:ℝ)|
  let U := stationWaveTimeColumn T (fun t => ψ (t,r)) (Z i) k r
  let V := stationWaveTimeColumn T (fun t => ψ (t,r)) (Y i) k r
  let cost := L * (1+s^2)^(J+1)
  have hLower (w₀ : Label) (size : xNorm J (energyData c w₀) ≤ cost) :
      xNorm m (energyData c w₀) ≤ cost :=
    (lower_X hm (smoothLabels c w₀ J)).2.trans size
  have hU : q^n * ‖U‖ ≤ A * cost :=
    (price w hw Z hZ i k r hr).trans (mul_le_mul_of_nonneg_left (hLower w cw) hA)
  have hV : q^n * ‖V‖ ≤ A * cost :=
    (price z hz Y hY i k r hr).trans (mul_le_mul_of_nonneg_left (hLower z cz) hA)
  have hTriangle : ‖U + Complex.I * V‖ ≤ ‖U‖ + ‖V‖ := by
    simpa only [norm_mul, Complex.norm_I, one_mul] using norm_add_le U (Complex.I * V)
  have hWeight : 0 ≤ q^n := by dsimp only [q]; positivity
  calc
    q^n * ‖U + Complex.I * V‖ ≤ q^n * (‖U‖ + ‖V‖) :=
      mul_le_mul_of_nonneg_left hTriangle hWeight
    _ = q^n * ‖U‖ + q^n * ‖V‖ := mul_add _ _ _
    _ ≤ A * cost + A * cost := add_le_add hU hV
    _ = _ := by dsimp only [cost]; ring

end QG.Scalar.Measurements.Stations
