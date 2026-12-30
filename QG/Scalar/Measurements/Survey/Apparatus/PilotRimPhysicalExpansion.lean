import QG.Scalar.Measurements.Survey.Apparatus.PilotRimPhysicalConformal
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimLapseShell
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimStationaryLapse

/-! Both stationary readings on the same regular pure scalar slice. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (units)
open private rimNewtonIntegral_support from QG.Scalar.Measurements.Survey.Apparatus.PilotRimNewtonOperator
open private stationary_lapse_regular from QG.Scalar.Measurements.Survey.Apparatus.PilotRimLapseShell

local notation "Profile" R => C(Icc (0 : ℝ) R, ℝ)

private theorem rimRegularSolve_compactBoth {χ : Test} (hχ : Completion χ)
    {p : Param} {z : Label} (hz : Seed units χ p z) (hp : 0 ≤ p.1)
    {a : Aux} {ψ : ℝ → ℝ} (h : regularSolve (amplitude units.hbar z) a ψ)
    {R : ℝ} (hR : 0 ≤ R) (hSupp : ∀ s > R, completionProfile χ s = 0) :
    let N := rimNewtonOperator hR
    let F := rimNewtonSource χ R p.2
    ∃ u Ψ L : Profile R, (∀ r, Ψ r = ψ r) ∧
      (∀ r, L r = rimStationaryLapseAt a r * ψ r) ∧
      ‖u‖ ≤ 1 ∧ u * Ψ = 1 ∧ Ψ = 1 + p.1 • N (F * u^7) ∧
      L = 1 - (7*p.1) • N (F * u^8 * L) := by
  intro N F
  obtain ⟨u,Ψ,hu,hΨ,hNorm,hInv,hShell⟩ :=
    rimRegularSolve_compactConformal hχ hz hp h hR hSupp
  have hPoisson := fun x => (regularSolve_seed_rimPoisson hχ hz h x).2
  have hn := (stationary_lapse_regular h.2.1).1.continuous.comp
    (show Continuous (fun r : Icc (0 : ℝ) R => radialPoint r) from
      continuous_subtype_val.smul continuous_const)
  let L : Profile R := ⟨fun r => rimStationaryLapseAt a r * ψ r,
    (show Continuous fun r : Icc (0 : ℝ) R => rimStationaryLapseAt a r from hn).mul
      ((rimRegularSolve_profile (R := R) h).1)⟩
  refine ⟨u,Ψ,L,hΨ,fun _ => rfl,hNorm,hInv,hShell,?_⟩
  apply ContinuousMap.ext
  intro r
  change L r = 1 - (7*p.1) * rimNewtonOperator hR (rimNewtonSource χ R p.2 * u^8 * L) r
  rw [rimNewtonOperator_apply, ← integral_const_mul]
  change rimStationaryLapseAt a r * ψ r = _
  have hv := regularSolve_seed_lapse_rimShellFormula hχ hz hp h hPoisson r.2.1
  dsimp only at hv
  rw [hv,
    ← rimNewtonIntegral_support _ (R := R)
      (fun s hs => by simp [radialSource, hSupp s hs])]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
    projIcc_of_mem hR hs, rimNewtonSource_apply, hu]
  change _ = (7*p.1) * (rimShellKernel r s *
    (radialSource χ p.2 s * ((ψ s)⁻¹)^8 * (rimStationaryLapseAt a s * ψ s)))
  rw [inv_pow, div_eq_mul_inv]
  ring

/-- For the actual selected regular solves, both stationarity readings
have the literal first and second Newton potentials at each fixed rim
inside the support radius. The cubic remainders are C¹ in the original
strength and shape, even though the solves need only exist at positive
strengths. -/
theorem rimPhysicalExpansion_of_regularSolve {χ : Test} (hχ : Completion χ)
    {R b c : ℝ} (hb : b ∈ Icc (0 : ℝ) R) (hSupp : ∀ s > R, completionProfile χ s = 0)
    (z : Param → Label) (a : Param → Aux) (ψ : Param → ℝ → ℝ)
    (hActual : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      Seed units χ p (z p) ∧ regularSolve (amplitude units.hbar (z p)) (a p) (ψ p)) :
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
  let Good (p : Param) := 0 ≤ p.1 ∧ Seed units χ p (z p) ∧
    regularSolve (amplitude units.hbar (z p)) (a p) (ψ p)
  have hProfiles (p : Param) : ∃ u Ψ L : Profile R, Good p →
      (∀ r, Ψ r = ψ p r) ∧ (∀ r, L r = rimStationaryLapseAt (a p) r * ψ p r) ∧
      ‖u‖ ≤ 1 ∧ u * Ψ = 1 ∧ Ψ = 1 + p.1 • N (F p.2 * u^7) ∧
      L = 1 - (7*p.1) • N (F p.2 * u^8 * L) := by
    by_cases h : Good p
    · obtain ⟨u,Ψ,L,hPayload⟩ := rimRegularSolve_compactBoth hχ h.2.1 h.1 h.2.2 hR hSupp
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
