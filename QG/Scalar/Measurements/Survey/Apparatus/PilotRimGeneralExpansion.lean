import QG.Scalar.Measurements.Survey.Apparatus.PilotRimGeneralShell
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimPhysicalExpansion

/-! Compact Newton expansions for the actual stationary fields at their
original constants. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Scalar.Geometry
open QG.Canonical.BH.FractionSymbol
open private rimNewtonIntegral_support from QG.Scalar.Measurements.Survey.Apparatus.PilotRimNewtonOperator
open private norm_radialPoint_of_nonneg from QG.Scalar.Measurements.Survey.Apparatus.PilotRimLapseShell

local notation "Profile" R => C(Icc (0 : ℝ) R, ℝ)

/-- The two exact shell formulas on the fixed source interval give the
compact Newton equations and the norm bound of the inverse conformal factor. -/
theorem rimStationary_seed_compactBoth {κ : Constants} {χ : Test} (hχ : Completion χ)
    {p : Param} {z : Label} (hz : Seed κ χ p z) (hp : 0 ≤ p.1)
    {a : Aux} {ψ : ℝ → ℝ}
    (hStat : Energy.Stationary κ (energyData κ z) 0 a)
    (hConformal : ∀ x : Space3, a.1.1 x = ψ ‖x‖ ^ 4 - 1)
    (hNonnegative : ∀ x : Space3, 0 ≤ ψ ‖x‖)
    (hMomentum : spatialMomentum κ (energyData κ z) a = 0)
    {R : ℝ} (hR : 0 ≤ R) (hSupp : ∀ s > R, completionProfile χ s = 0) :
    let N := rimNewtonOperator hR
    let F := rimNewtonSource χ R p.2
    ∃ u Ψ L : Profile R, (∀ r, Ψ r = ψ r) ∧
      (∀ r, L r = rimStationaryLapseAt a r * ψ r) ∧
      ‖u‖ ≤ 1 ∧ u * Ψ = 1 ∧ Ψ = 1 + p.1 • N (F * u^7) ∧
      L = 1 - (7*p.1) • N (F * u^8 * L) := by
  intro N F
  obtain ⟨_, _, _, _, hShell⟩ :=
    rimStationary_seed_shells hχ hz hp hStat hConformal hNonnegative hMomentum
  have hψNonnegative (r : ℝ) (hr : 0 ≤ r) : 0 ≤ ψ r :=
    norm_radialPoint_of_nonneg hr ▸ hNonnegative (radialPoint r)
  have hFloor (r : ℝ) (hr : 0 ≤ r) : 1 ≤ ψ r := by
    rw [(hShell r hr).1]
    apply le_add_of_nonneg_right
    apply setIntegral_nonneg measurableSet_Ioi
    intro s hs
    refine mul_nonneg (rimShellKernel_nonneg_le r s).1 (div_nonneg ?_ ?_)
    · exact mul_nonneg hp (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · exact pow_nonneg (hψNonnegative s (le_of_lt hs)) _
  have hRadius (r : Icc (0 : ℝ) R) : ‖radialPoint r‖ = (r : ℝ) :=
    norm_radialPoint_of_nonneg r.2.1
  have hPath : Continuous (fun r : Icc (0 : ℝ) R => radialPoint r) := by
    unfold radialPoint
    exact continuous_subtype_val.smul continuous_const
  have hSlot := (hStat.regular a.1.1 (auxiliarySlot_mem a (false,none))).1 0
  have hRoot : (fun r : Icc (0 : ℝ) R => (1 + a.1.1 (radialPoint r)) ^ ((4 : ℝ)⁻¹)) =
      fun r : Icc (0 : ℝ) R => ψ r := by
    funext r
    rw [hConformal (radialPoint r), hRadius r,
      show 1 + (ψ r ^ 4 - 1) = ψ r ^ 4 by ring]
    exact Real.pow_rpow_inv_natCast (hψNonnegative r r.2.1) (n := 4) (by decide)
  have hC : Continuous (fun r : Icc (0 : ℝ) R => ψ r) := by
    rw [← hRoot]
    exact (Real.continuous_rpow_const (by positivity : 0 ≤ (4 : ℝ)⁻¹)).comp
      (continuous_const.add (hSlot.continuous.comp hPath))
  have hn : Continuous (fun r : Icc (0 : ℝ) R => rimStationaryLapseAt a r) :=
    continuous_const.add (((hStat.regular a.2.1 (auxiliarySlot_mem a (true,none))).1 0).continuous.comp hPath)
  let Ψ : Profile R := ⟨fun r => ψ r, hC⟩
  let u : Profile R := ⟨fun r => (ψ r)⁻¹, hC.inv₀ fun r =>
    (zero_lt_one.trans_le (hFloor r r.2.1)).ne'⟩
  let L : Profile R := ⟨fun r => rimStationaryLapseAt a r * ψ r, hn.mul hC⟩
  refine ⟨u,Ψ,L,fun _ => rfl,fun _ => rfl,?_,?_,?_,?_⟩
  · refine (ContinuousMap.norm_le u zero_le_one).mpr fun r => ?_
    rw [show u r = (ψ r)⁻¹ from rfl, Real.norm_of_nonneg (inv_nonneg.mpr (hψNonnegative r r.2.1))]
    exact inv_le_one_of_one_le₀ (hFloor r r.2.1)
  · apply ContinuousMap.ext
    intro r
    change (ψ r)⁻¹ * ψ r = 1
    exact inv_mul_cancel₀ (zero_lt_one.trans_le (hFloor r r.2.1)).ne'
  · apply ContinuousMap.ext
    intro r
    change ψ r = 1 + p.1 * rimNewtonOperator hR (rimNewtonSource χ R p.2 * u^7) r
    rw [rimNewtonOperator_apply, ← integral_const_mul, (hShell r r.2.1).1,
      ← rimNewtonIntegral_support _ (R := R) (fun s hs => by simp [radialSource, hSupp s hs])]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    rw [ContinuousMap.mul_apply, ContinuousMap.pow_apply, projIcc_of_mem hR hs, rimNewtonSource_apply]
    change _ = p.1 * (rimShellKernel r s * (radialSource χ p.2 s * ((ψ s)⁻¹)^7))
    rw [inv_pow, div_eq_mul_inv]
    ring
  · apply ContinuousMap.ext
    intro r
    change rimStationaryLapseAt a r * ψ r =
      1 - (7*p.1) * rimNewtonOperator hR (rimNewtonSource χ R p.2 * u^8 * L) r
    have hLapseShell := (hShell r r.2.1).2
    dsimp only at hLapseShell
    rw [rimNewtonOperator_apply, ← integral_const_mul, hLapseShell,
      ← rimNewtonIntegral_support _ (R := R) (fun s hs => by simp [radialSource, hSupp s hs])]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
      projIcc_of_mem hR hs, rimNewtonSource_apply]
    change _ = (7*p.1) * (rimShellKernel r s *
      (radialSource χ p.2 s * ((ψ s)⁻¹)^8 * (rimStationaryLapseAt a s * ψ s)))
    rw [inv_pow, div_eq_mul_inv]
    ring

/-- For the actual stationary seed at its own constants, both readings
have the literal first and second Newton potentials at each fixed rim
inside the support radius. The cubic remainders are C¹ in the original
strength and shape, even though the solves need only exist at positive
strengths. The reciprocal norm bound follows from the nonnegative shell source. -/
theorem rimPhysicalExpansion_of_stationarySeed {κ : Constants} {χ : Test} (hχ : Completion χ)
    {R b c : ℝ} (hb : b ∈ Icc (0 : ℝ) R) (hSupp : ∀ s > R, completionProfile χ s = 0)
    (z : Param → Label) (a : Param → Aux) (ψ : Param → ℝ → ℝ)
    (hActual : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      Seed κ χ p (z p) ∧ Energy.Stationary κ (energyData κ (z p)) 0 (a p) ∧
        (∀ x : Space3, (a p).1.1 x = ψ p ‖x‖ ^ 4 - 1) ∧
        (∀ x : Space3, 0 ≤ ψ p ‖x‖) ∧
        spatialMomentum κ (energyData κ (z p)) (a p) = 0) :
    ∃ E S : Param → ℝ, ContDiffAt ℝ 1 E (0,c) ∧ ContDiffAt ℝ 1 S (0,c) ∧
      ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
        let A := radialNewton χ p.2 b
        let B := secondRadialNewton χ p.2 b
        (ψ p b, (1 - rimStationaryLapseAt (a p) b)*ψ p b/8) =
          (1 + p.1*A - 7*p.1^2*B + p.1^3*E p,
            p.1*A - 14*p.1^2*B + p.1^3*(E p + S p)) := by
  classical
  have hR := hb.1.trans hb.2
  let N := rimNewtonOperator hR
  let F := rimNewtonSource χ R
  let Good (p : Param) := 0 ≤ p.1 ∧ Seed κ χ p (z p) ∧
    Energy.Stationary κ (energyData κ (z p)) 0 (a p) ∧
    (∀ x : Space3, (a p).1.1 x = ψ p ‖x‖ ^ 4 - 1) ∧
    (∀ x : Space3, 0 ≤ ψ p ‖x‖) ∧ spatialMomentum κ (energyData κ (z p)) (a p) = 0
  have hProfiles (p : Param) : ∃ u Ψ L : Profile R, Good p →
      (∀ r, Ψ r = ψ p r) ∧ (∀ r, L r = rimStationaryLapseAt (a p) r * ψ p r) ∧
      ‖u‖ ≤ 1 ∧ u * Ψ = 1 ∧ Ψ = 1 + p.1 • N (F p.2 * u^7) ∧
      L = 1 - (7*p.1) • N (F p.2 * u^8 * L) := by
    by_cases h : Good p
    · obtain ⟨hp,hz,hStat,hConformal,hNonnegative,hMomentum⟩ := h
      obtain ⟨u,Ψ,L,hPayload⟩ :=
        rimStationary_seed_compactBoth hχ hz hp hStat hConformal hNonnegative hMomentum hR hSupp
      exact ⟨u,Ψ,L,fun _ => hPayload⟩
    · exact ⟨1,1,1,fun h' => (h h').elim⟩
  choose u Ψ L hProfiles using hProfiles
  have hGood : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param), Good p := by
    filter_upwards [hActual,self_mem_nhdsWithin] with p h hPos
    exact ⟨le_of_lt hPos,h⟩
  have hEq := hGood.mono fun p hp => (hProfiles p hp).2.2
  have hF := (rimNewtonSource_contDiff χ R).contDiffAt (x := c)
  have hLim := rimCompact_inverse_tendsto N hF.continuousAt
    (hEq.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  obtain ⟨E,T,hE,hT,hExpansion⟩ :=
    rimPhysicalExpansion_of_shell N F hF u Ψ L hLim (hEq.mono fun _ h => h.2)
  let r : Icc (0 : ℝ) R := ⟨b,hb⟩
  let ev : (Profile R) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ r
  refine ⟨ev ∘ E, ev ∘ (T - E), ev.contDiff.contDiffAt.comp _ hE,
    ev.contDiff.contDiffAt.comp _ (hT.sub hE), ?_⟩
  filter_upwards [hGood,hExpansion] with p hGp hP
  have hv := hProfiles p hGp
  have he₁ := congrArg (fun f : Profile R => f r) hP.1
  have he₂ := congrArg (fun f : Profile R => f r) hP.2
  simp only [ContinuousMap.one_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, smul_eq_mul, Function.comp_apply] at he₁ he₂
  rw [hv.1, rimNewtonOperator_first hR hSupp, rimNewtonOperator_second hR hSupp] at he₁
  rw [hv.1,hv.2.1, rimNewtonOperator_first hR hSupp, rimNewtonOperator_second hR hSupp] at he₂
  apply Prod.ext
  · exact he₁
  · change (1 - rimStationaryLapseAt (a p) b)*ψ p b/8 =
      p.1 * radialNewton χ p.2 b - 14*p.1^2*secondRadialNewton χ p.2 b +
        p.1^3*(E p r + (T p r - E p r))
    linear_combination he₂

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
