import QG.Scalar.Measurements.Survey.Apparatus.PilotRimStationaryLapse
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimLapseShell
import QG.Scalar.Laboratory.NewtonMomentumReversal

/-! The canonical stationary slice of a pure scalar pilot seed for
arbitrary constants. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.ScalarModel.Null QG.Geometry QG.Canonical QG.Scalar.Geometry
open QG.Canonical.SmallBranch QG.Canonical.BH.FractionSymbol
open QG.Scalar.Fields
open private reverseAux stationary_mate smallAux_reverse from QG.Scalar.Laboratory.NewtonMomentumReversal
open private mate_energy_momentum from QG.Scalar.Laboratory.NewtonTimeParity
open private reflect_energyData_scaled from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private scalar_tensor_fields from QG.Scalar.Geometry.Radial.Evolution.RadialBase
open private grad2_comp_isometry norm_radialPoint_of_nonneg from QG.Scalar.Measurements.Survey.Apparatus.PilotRimLapseShell

private theorem rimSeed_amp_scalar {c : Constants} {χ : Test} {p : Param} {z : Label}
    (hz : Seed c χ p z) : ScalarOnly (amplitude c.hbar z) := by
  filter_upwards with k
  intro i j
  simp [amplitude, hz.1, hz.2.1, fourierSlice, tt, transform]

private theorem rimSeed_energy_scalar {c : Constants} {χ : Test} {p : Param} {z : Label}
    (hz : Seed c χ p z) : ScalarOnly (energyData c z) := by
  filter_upwards [rimSeed_amp_scalar hz] with k hk
  intro i j
  simp [energyData, toEnergy, weightedAmp, hk i j]

private theorem rimSeed_reflect_mate {c : Constants} {χ : Test} {p : Param} {z : Label}
    (hz : Seed c χ p z) :
    ScalarParity.reflect (realMate (energyData c z)) =ᵐ[volume] energyData c z := by
  have hz' : z = momentumPulse z.2.2 := Prod.ext hz.1 (Prod.ext hz.2.1 rfl)
  have hMate : realMate (energyData c z) = energyData c ((-1 : ℝ) • z) := by
    conv_lhs => rw [hz']
    conv_rhs => rw [hz']
    simpa only [one_smul] using mate_energy_momentum (c := c) z.2.2 1
  rw [hMate]
  simpa only [neg_neg, one_smul] using reflect_energyData_scaled (rimSeed_amp_scalar hz) (-1)

/-- Time reversal followed by scalar reflection fixes the prescribed
scalar momentum seed. Uniqueness on the original auxiliary ball makes
both spatial vector potentials vanish. -/
theorem rimSeed_stationary_vectors_zero {c : Constants} {R : ℝ} {solve : Amp → Aux}
    (B : StationaryClass c R solve) {χ : Test} {p : Param} {z : Label}
    (hz : Seed c χ p z) (hy : inBall R (energyData c z))
    (hStat : Energy.Stationary c (energyData c z) 0 (solve (energyData c z))) :
    (solve (energyData c z)).1.2 = 0 ∧ (solve (energyData c z)).2.2 = 0 := by
  let y := energyData c z
  let a := solve y
  have hSym : ScalarParity.reflect (realMate y) =ᵐ[volume] y := rimSeed_reflect_mate hz
  have hs : SmoothEnergy y := CarrierLabels.smoothLabels c z
  have hReverse := stationary_congr hSym
    (ScalarParity.stationary_reflect (stationary_mate hStat))
  have hFix : reverseAux a = a :=
    B.unique y hy hs _ hReverse (smallAux_reverse (B.chosen y hy hs))
  have hY := congrArg (fun a : Aux => a.1.2) hFix
  have hV := congrArg (fun a : Aux => a.2.2) hFix
  change -a.1.2 = a.1.2 at hY
  change -a.2.2 = a.2.2 at hV
  constructor <;> funext i x
  · have h := congrFun (congrFun hY i) x
    change -(a.1.2 i x) = a.1.2 i x at h
    change a.1.2 i x = 0
    linarith
  · have h := congrFun (congrFun hV i) x
    change -(a.2.2 i x) = a.2.2 i x at h
    change a.2.2 i x = 0
    linarith

/-- The positive fourth root of the spatial entry on the fixed axis. -/
def rimSeedConformalAt (a : Aux) (r : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (1 + a.1.1 (radialPoint r)))

/-- The actual conformal slot of the canonical small solve is radial.
Positivity and the unit end come from stationarity. Uniqueness of the
pure-momentum elliptic equation identifies the conformal factor after
each spatial isometry that fixes the radial source. -/
theorem rimSeed_stationary_radial {c : Constants} {R : ℝ} {solve : Amp → Aux}
    (B : StationaryClass c R solve) {χ : Test} (hχ : Completion χ) {p : Param} {z : Label}
    (hz : Seed c χ p z) (hy : inBall R (energyData c z))
    (hStat : Energy.Stationary c (energyData c z) 0 (solve (energyData c z))) :
    let y := energyData c z
    let a := solve y
    let ψ := rimSeedConformalAt a
    (∀ x, a.1.1 x = ψ ‖x‖ ^ 4 - 1) ∧
      (∀ x : Space3, 0 ≤ ψ ‖x‖) ∧ spatialMomentum c y a = 0 ∧ a.2.2 = 0 := by
  intro y a ψ
  obtain ⟨hY,hV⟩ := rimSeed_stationary_vectors_zero B hz hy hStat
  have hyS : ScalarOnly y := rimSeed_energy_scalar hz
  have hm : spatialMomentum c y a = 0 := by
    rw [scalar_momentum_longitudinal c hyS, show a.1.2 = 0 from hY]
    ext x i j
    simp [radialLongitudinal, partialD]
  have hPosition : position y sc = 0 := by
    change (Energy.data (energyData c z)).phi = 0
    rw [Energy.data_energyData]
    simp [QG.Geometry.fields, hz.1]
  have hπ : velocity y sc = (z.2.2 : Space3 → ℝ) := by
    change (Energy.data (energyData c z)).pi = _
    rw [Energy.data_energyData]
    rfl
  have hDiag (x : Space3) : 0 < 1 + a.1.1 x := by
    have h := (hStat.margins x).1.2 (x := Finsupp.single (0 : Axis) (1 : ℝ)) (by simp)
    have hz₀ : position (energyData c z) (tt 0 0) = 0 := (scalar_tensor_fields hyS 0 0).1
    simpa [spatialMetric, hz₀, kr] using h
  let U : Function3 := fun x => Real.sqrt (Real.sqrt (1 + a.1.1 x))
  have hU (x : Space3) : a.1.1 x = U x ^ 4 - 1 := by
    change a.1.1 x = (Real.sqrt (Real.sqrt (1 + a.1.1 x))) ^ 4 - 1
    rw [show ∀ t : ℝ, t^4 = (t^2)^2 by intro t; ring,
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (hDiag x).le]
    ring
  have hUnonneg (x : Space3) : 0 ≤ U x := Real.sqrt_nonneg _
  obtain ⟨_,hUPos,hUSmooth,hUEnd⟩ := conformal_stationary_geometry hStat hyS hU hUnonneg
  let G (x : Space3) := c.gamma * (velocity y sc x)^2 / 16
  have hG (x : Space3) : 0 ≤ G x := div_nonneg
    (mul_nonneg (gamma_pos c).le (sq_nonneg _)) (by norm_num)
  have hGRad (x x' : Space3) (hxx : ‖x‖ = ‖x'‖) : G x = G x' := by
    simp only [G, hπ, hz.2.2, hxx, hχ.1.2.2 x x' hxx]
  have hEq (x : Space3) : -grad2 U x = 0 * U x + G x * U x ^ (-7 : ℤ) := by
    have h := (rimStationaryPureScalarPoisson (CarrierLabels.smoothLabels c z)
      hStat hyS hU hUnonneg hPosition hm x).1
    change U x^7 * grad2 U x = -G x at h
    rw [zero_mul, zero_add, show (-7 : ℤ) = -(7 : ℤ) by decide, zpow_neg,
      ← div_eq_mul_inv]
    apply (eq_div_iff (pow_ne_zero 7 (hUPos x).ne')).2
    linear_combination -h
  have hRadial (x x' : Space3) (hxx : ‖x‖ = ‖x'‖) : U x = U x' := by
    let V : Space3 ≃ₗᵢ[ℝ] Space3 := (ℝ ∙ (x - x'))ᗮ.reflection
    have hVx : V x = x' := Submodule.reflection_sub hxx
    have hEnd : Tendsto (U ∘ V) (Bornology.cobounded Space3) (𝓝 1) :=
      hUEnd.comp V.isometry.antilipschitzWith.tendsto_cobounded
    have hEqV (s : Space3) : -grad2 (U ∘ V) s = 0 * (U ∘ V) s + G s * (U ∘ V) s ^ (-7 : ℤ) := by
      rw [grad2_comp_isometry (hUSmooth 2)]
      simpa only [Function.comp_apply, hGRad (V s) s (V.norm_map s)] using hEq (V s)
    have he := conformal_factor_unique (hUSmooth 2)
      ((hUSmooth 2).comp V.toLinearIsometry.toContinuousLinearMap.contDiff)
      hUPos (fun s => hUPos (V s)) hUEnd hEnd hG hEq hEqV
    have hex := congrFun he x
    change U x = U (V x) at hex
    rwa [hVx] at hex
  refine ⟨fun x => ?_,fun x => ?_,hm,hV⟩
  · have he := hRadial x (radialPoint ‖x‖) (norm_radialPoint_of_nonneg (norm_nonneg x)).symm
    rw [hU x, he]
    rfl
  · exact hUnonneg (radialPoint ‖x‖)

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
