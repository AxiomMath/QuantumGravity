import QG.Scalar.Measurements.Survey.Apparatus.PilotRimLapseShell
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimStationaryLapse
import QG.Canonical.CarrierLabels

/-! Exact stationary scalar shell identities at the original physical constants. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Geometry QG.Scalar.Geometry
open QG.Canonical.BH.FractionSymbol
open private radial_end from QG.Scalar.Geometry.Radial.Evolution.RadialOuterSphere
open private radial_of_positive_unit_end_poisson norm_radialPoint_of_nonneg
  rimShellFormula_of_radial_poisson from QG.Scalar.Measurements.Survey.Apparatus.PilotRimLapseShell
open private completionProfile_continuous completionProfile_compact from
  QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingNewtonMargin

/-- Both literal shell formulas hold on the pure scalar stationary slice at
its own constants. The scalar seed contains the exact gravitational
normalization, and the lapse is the actual stationary multiplier. -/
theorem rimStationary_seed_shells {c : Constants} {χ : Test} (hχ : Completion χ)
    {θ : Param} {z : Label} (hz : Seed c χ θ z) (hθ : 0 ≤ θ.1)
    {a : Aux} {ψ : ℝ → ℝ}
    (hStat : Energy.Stationary c (energyData c z) 0 a)
    (hConformal : ∀ x : Space3, a.1.1 x = ψ ‖x‖ ^ 4 - 1)
    (hNonnegative : ∀ x : Space3, 0 ≤ ψ ‖x‖)
    (hMomentum : spatialMomentum c (energyData c z) a = 0) :
    let v (r : ℝ) := rimStationaryLapseAt a r * ψ r
    (∀ x : Space3, 1 + a.2.1 x = rimStationaryLapseAt a ‖x‖) ∧
    Tendsto ψ atTop (𝓝 1) ∧
    Tendsto (rimStationaryLapseAt a) atTop (𝓝 1) ∧
    Tendsto v atTop (𝓝 1) ∧
    ∀ r ≥ 0,
      ψ r = 1 + (∫ s in Ioi (0 : ℝ), rimShellKernel r s *
        (θ.1 * radialSource χ θ.2 s / ψ s ^ 7)) ∧
      v r = 1 - (∫ s in Ioi (0 : ℝ), rimShellKernel r s *
        (7 * θ.1 * radialSource χ θ.2 s * v s / ψ s ^ 8)) := by
  intro v
  let n : Function3 := fun x => 1 + a.2.1 x
  let U : Function3 := fun x => ψ ‖x‖
  let W : Function3 := fun x => n x * U x
  let F (s : ℝ) := θ.1 * radialSource χ θ.2 s
  have hScalar : ScalarOnly (energyData c z) := by
    filter_upwards with k
    intro i j
    simp [energyData, toEnergy, weightedAmp, amplitude, hz.1, hz.2.1, fourierSlice, tt, transform]
  have hPosition : position (energyData c z) sc = 0 := by
    change (Energy.data (energyData c z)).phi = 0
    rw [Energy.data_energyData]
    simp [QG.Geometry.fields, hz.1]
  have hVelocity : velocity (energyData c z) sc = (z.2.2 : Space3 → ℝ) := by
    change (Energy.data (energyData c z)).pi = _
    rw [Energy.data_energyData]
    rfl
  have hPoisson := rimStationaryPureScalarPoisson (CarrierLabels.smoothLabels c z)
    hStat hScalar hConformal hNonnegative hPosition hMomentum
  obtain ⟨_, hUPos, hUSmooth, hUEnd⟩ :=
    conformal_stationary_geometry hStat hScalar hConformal hNonnegative
  have hnRegular := hStat.regular a.2.1 (auxiliarySlot_mem a (true,none))
  have hnSmooth : ContDiff ℝ 2 n := contDiff_const.add (hnRegular.1 2)
  have hnPos (x : Space3) : 0 < n x := (hStat.margins x).2.1
  have hnEnd : Tendsto n (Bornology.cobounded Space3) (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hnRegular.2.1
  have hWSmooth : ContDiff ℝ 2 W := hnSmooth.mul (hUSmooth 2)
  have hWEnd : Tendsto W (Bornology.cobounded Space3) (𝓝 1) := by
    simpa only [one_mul] using hnEnd.mul hUEnd
  have hEq (x : Space3) :
      U x ^ 7 * grad2 U x = -F ‖x‖ ∧
      U x ^ 7 * grad2 W x = 7 * F ‖x‖ * n x := by
    have hSource : c.gamma * (velocity (energyData c z) sc x) ^ 2 / 16 = F ‖x‖ := by
      calc
        _ = (Real.pi * c.G) * (z.2.2 x) ^ 2 := by
          rw [hVelocity, Constants.gamma]
          ring
        _ = F ‖x‖ := seed_radialSource hχ hz hθ x
    have he := hPoisson x
    change U x ^ 7 * grad2 U x = -(c.gamma * (velocity (energyData c z) sc x) ^ 2 / 16) ∧
      U x ^ 7 * grad2 W x =
        7 * (c.gamma * (velocity (energyData c z) sc x) ^ 2 / 16) * n x at he
    rw [hSource] at he
    exact he
  let C (x : Space3) := 7 * F ‖x‖ / U x ^ 8
  have hRadialCoeff (x y : Space3) (hxy : ‖x‖ = ‖y‖) : C x = C y := by
    simp only [C, U, hxy]
  have hLinear (x : Space3) : grad2 W x = C x * W x := by
    have h₇ := (eq_div_iff (pow_ne_zero 7 (hUPos x).ne')).2
      ((mul_comm _ _).trans (hEq x).2)
    change grad2 W x = 7 * F ‖x‖ * n x / U x ^ 7 at h₇
    rw [h₇]
    change _ = (7 * F ‖x‖ / U x ^ 8) * (n x * U x)
    field_simp [(hUPos x).ne']
  have hWRadial := radial_of_positive_unit_end_poisson hWSmooth
    (fun x => mul_pos (hnPos x) (hUPos x)) hWEnd hRadialCoeff hLinear
  have hNRadial (x : Space3) : n x = rimStationaryLapseAt a ‖x‖ := by
    have hnorm := norm_radialPoint_of_nonneg (norm_nonneg x)
    have he := hWRadial x (radialPoint ‖x‖) hnorm.symm
    change n x * ψ ‖x‖ = n (radialPoint ‖x‖) * ψ ‖radialPoint ‖x‖‖ at he
    rw [hnorm] at he
    exact mul_right_cancel₀ (hUPos x).ne' he
  have hψEnd : Tendsto ψ atTop (𝓝 1) := radial_end hUEnd
  have hNAxisEnd : Tendsto (rimStationaryLapseAt a) atTop (𝓝 1) :=
    radial_end (by simpa only [← hNRadial] using hnEnd)
  have hvEnd : Tendsto v atTop (𝓝 1) := by
    simpa only [one_mul] using hNAxisEnd.mul hψEnd
  let UAxis (s : ℝ) := U (radialPoint s)
  let WAxis (s : ℝ) := W (radialPoint s)
  have hUAxis (s : ℝ) (hs : 0 ≤ s) : UAxis s = ψ s := by
    change ψ ‖radialPoint s‖ = ψ s
    rw [norm_radialPoint_of_nonneg hs]
  have hWAxis (s : ℝ) (hs : 0 ≤ s) : WAxis s = v s := by
    change n (radialPoint s) * UAxis s = _
    rw [hUAxis s hs]
    rfl
  have hUTrace : (fun x : Space3 => UAxis ‖x‖) = U :=
    funext fun x => hUAxis ‖x‖ (norm_nonneg x)
  have hWTrace : (fun x : Space3 => WAxis ‖x‖) = W := by
    funext x
    rw [hWAxis ‖x‖ (norm_nonneg x)]
    change rimStationaryLapseAt a ‖x‖ * ψ ‖x‖ = n x * ψ ‖x‖
    rw [hNRadial x]
  have hUAxisEnd : Tendsto UAxis atTop (𝓝 1) :=
    hψEnd.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs => (hUAxis s hs).symm)
  have hWAxisEnd : Tendsto WAxis atTop (𝓝 1) :=
    hvEnd.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs => (hWAxis s hs).symm)
  have hPath : ContDiff ℝ 2 radialPoint := contDiff_id.smul contDiff_const
  have hF : Continuous F := by
    unfold F radialSource
    exact continuous_const.mul
      (((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).pow 2).mul
        ((completionProfile_continuous χ).pow 2))
  obtain ⟨M, hM⟩ := (completionProfile_compact hχ).bddAbove
  let R := max 0 M
  have hSupp (s : ℝ) (hs : R < s) : F s = 0 := by
    have hz₀ : completionProfile χ s = 0 := by
      by_contra hne
      exact (not_le_of_gt ((le_max_right 0 M).trans_lt hs))
        (hM (subset_tsupport (f := completionProfile χ) hne))
    simp [F, radialSource, hz₀]
  let f (s : ℝ) := F s / UAxis s ^ 7
  let g (s : ℝ) := -(7 * F s * WAxis s / UAxis s ^ 8)
  have hf : Continuous f :=
    hF.div (((hUSmooth 2).comp hPath).continuous.pow 7)
      (fun s => pow_ne_zero _ (hUPos (radialPoint s)).ne')
  have hg : Continuous g :=
    (((continuous_const.mul hF).mul (hWSmooth.comp hPath).continuous).div
      (((hUSmooth 2).comp hPath).continuous.pow 8)
      (fun s => pow_ne_zero _ (hUPos (radialPoint s)).ne')).neg
  have hUFlux (s : ℝ) (hs : 0 < s) : grad2 U (radialPoint s) = -f s := by
    have he := (hEq (radialPoint s)).1
    rw [norm_radialPoint_of_nonneg hs.le] at he
    change _ = -(F s / UAxis s ^ 7)
    rw [← neg_div]
    exact (eq_div_iff (pow_ne_zero 7 (hUPos (radialPoint s)).ne')).2 ((mul_comm _ _).trans he)
  have hWFlux (s : ℝ) (hs : 0 < s) : grad2 W (radialPoint s) = -g s := by
    have he := hLinear (radialPoint s)
    dsimp only [C] at he
    rw [norm_radialPoint_of_nonneg hs.le] at he
    change _ = -(-(7 * F s * WAxis s / UAxis s ^ 8))
    simpa only [neg_neg, div_mul_eq_mul_div] using he
  refine ⟨hNRadial, hψEnd, hNAxisEnd, hvEnd, fun r hr => ⟨?_, ?_⟩⟩
  · have he := rimShellFormula_of_radial_poisson (v := UAxis) (le_max_left 0 M) ((hUSmooth 2).comp hPath)
      (by rw [hUTrace]; exact hUSmooth 2) hf
      (fun s hs => by rw [show f s = F s / UAxis s ^ 7 from rfl, hSupp s hs, zero_div])
      (fun s hs => by rw [hUTrace]; exact hUFlux s hs) hUAxisEnd hr
    rw [hUAxis r hr] at he
    rw [he]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only [f, F]
    rw [hUAxis s (le_of_lt hs)]
  · have he := rimShellFormula_of_radial_poisson (v := WAxis) (le_max_left 0 M) (hWSmooth.comp hPath)
      (by rw [hWTrace]; exact hWSmooth) hg
      (fun s hs => by simp [g, hSupp s hs])
      (fun s hs => by rw [hWTrace]; exact hWFlux s hs) hWAxisEnd hr
    rw [← hWAxis r hr, he, sub_eq_add_neg, ← integral_neg]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only [g, F]
    rw [hUAxis s (le_of_lt hs), hWAxis s (le_of_lt hs), mul_neg]
    rw [mul_assoc 7 θ.1 (radialSource χ θ.2 s)]

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
