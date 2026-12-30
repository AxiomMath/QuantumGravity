import QG.Scalar.Measurements.Stations.Variation.StationMomentumCoefficients
import QG.Scalar.Measurements.Stations.Optics.StationOpticalRaw

/-! On the punctured Bondi patch, the mixed read is the pullback of the weighted original coefficients. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private singletonPsi from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

theorem stationMomentum_form {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b τ : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (H : Harmonics) (m : ModeIndex) (hm : m.type = .odd) (h : Metric4)
    (hs : ∀ i j, ContDiffOn ℝ 1 (fun z => h z i j) (Prod.fst ⁻¹' Ioo (-τ) τ)) :
    let D := P.realize hχ hz
    let T := stationMomentumScale (singletonPsi e z) * stationMomentumTemporal H m h
    let R := stationMomentumScale (singletonPsi e z) * stationMomentumRadial H m h
    ∀ {a : QuotientPoint}, a ∈ D.patch → ∀ᶠ y in 𝓝 a, ∀ v,
      stationProbeMixed D H m h v y =
        (fderiv ℝ P.q y v).1 * T (P.q y) + (fderiv ℝ P.q y v).2 * R (P.q y) := by
  intro D T R a ha
  filter_upwards [D.chart.1.eventually_mem ha] with y hy
  intro v
  have hyChart : y ∈ P.U ×ˢ P.S := ⟨hy.1,hy.2.1⟩
  have hyPos : 0 < y.2 := hy.2.2
  have hyDate : (P.q y).1 ∈ Ioo (-τ) τ := P.date y hyChart
  have hC (n : Angle) : ContinuousAt h ((D.q y).1,(D.q y).2 • n.val) := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    have hOpen : IsOpen (Prod.fst ⁻¹' Ioo (-τ) τ : Set Four) :=
      isOpen_Ioo.preimage continuous_fst
    exact ((hs i j).contDiffAt (hOpen.mem_nhds hyDate)).continuousAt
  have hAreal := (P.stationOpticalRaw hχ hz).1 y hyChart hyPos.le
  have hNe : singletonPsi e z (P.q y)^2 * (P.q y).2 ≠ 0 := hAreal.trans_ne hyPos.ne'
  obtain ⟨hPsiSq,hRadius⟩ := mul_ne_zero_iff.mp hNe
  have hPsi : singletonPsi e z (P.q y) ≠ 0 := by
    intro hZero
    simp [hZero] at hPsiSq
  have hScale : (P.q y).2 / y.2^2 = stationMomentumScale (singletonPsi e z) (P.q y) := by
    rw [stationMomentumScale,
      div_eq_div_iff (pow_ne_zero _ hyPos.ne') (mul_ne_zero hRadius (pow_ne_zero _ hPsi)),
      ← hAreal]
    ring
  have hMixed := stationMomentum_mixed D H m hm h hy hC v
  change stationProbeMixed D H m h v y =
    (fderiv ℝ P.q y v).1 * ((P.q y).2 / y.2^2 * stationMomentumTemporal H m h (P.q y)) +
    (fderiv ℝ P.q y v).2 * ((P.q y).2 / y.2^2 * stationMomentumRadial H m h (P.q y)) at hMixed
  simpa only [hScale, T, R, Pi.mul_apply] using hMixed

end QG.Scalar.Measurements.Stations
