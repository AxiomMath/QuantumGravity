import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleTangentialDivergence
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleProjectedScreen
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleTipPrimitive

/-! The projected odd strain and the conditional matched Fourier trace. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Laboratory

/-- Strain on the canonical matched cone in terms of the free tensor strain
and the ray displacement. -/
def oddQuadrupoleMatchedStrain (c : Constants) (I : Band) (H : Harmonics) (j : Fin 5)
    (z : Amp) (U : ℝ → Rays) (r : ℝ) : ℝ :=
  oddQuadrupoleFreeStrain c H j z (2 * I.center - r) r -
    4 / Real.sqrt 12 * oddQuadrupoleDisplacement c H j U r

/-- The actual projected strain obeys the primitive law with the physical
free velocity, for every positive affine radius. -/
theorem oddQuadrupoleMatchedStrain_law
    {c : Constants} {I : Band} {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (H : Harmonics) (j : Fin 5) {s b : ℝ} (hs : 0 < s)
    (hSupp : ∀ k ∉ momentumAnnulus s b, z k = 0) {r : ℝ} (hr : 0 < r) :
    let strain := oddQuadrupoleMatchedStrain c I H j z U
    let master := oddQuadrupoleVelocityMaster c H j (2 * I.center) z
    DifferentiableAt ℝ strain r ∧ DifferentiableAt ℝ (fun x => x * master x) r ∧
      r ^ 2 * deriv strain r = deriv (fun x => x * master x) r := by
  intro strain master
  let T := 2 * I.center
  let q (u : ℝ) := oddQuadrupoleMixedPosition c H j z (T-u) u
  let qt (u : ℝ) := oddQuadrupoleMixedVelocity c H j z (T-u) u
  let qr (u : ℝ) := deriv (oddQuadrupoleMixedPosition c H j z (T-u)) u
  let v := oddQuadrupoleDisplacement c H j U
  let ε (u : ℝ) := -(u * qr u + 3 * q u + 4 * v u) / Real.sqrt 12
  have he : strain =ᶠ[𝓝 r] ε := by
    filter_upwards [Ioi_mem_nhds hr] with u hu
    change oddQuadrupoleFreeStrain c H j z (T-u) u - 4 / Real.sqrt 12 * v u = _
    rw [oddQuadrupoleFreeStrain_eq_radial c H j (T-u) hz hs hSupp hu]
    dsimp only [ε,q,qr]
    ring
  obtain ⟨hq,hqt,hqr⟩ := oddQuadrupoleMixedCone_evolution c H j T hz hs hSupp hr
  have hv : HasDerivAt v (-q r / r) r := oddQuadrupoleDisplacement_hasDerivAt hz hU H j hr
  have hMaster : master = fun x => x ^ 2 * qt x / Real.sqrt 12 := by
    funext x
    change x ^ 2 / Real.sqrt 12 * qt x = x ^ 2 * qt x / Real.sqrt 12
    ring
  rw [hMaster]
  obtain ⟨hε,hM,hLaw⟩ := oddQuadrupole_strainLaw_of_projectedEquations
    (q := q) (qₜ := qt) (qᵣ := qr) (v := v) hr hqt hq hqr hv
  exact ⟨hε.congr_of_eventuallyEq he, hM, by rwa [he.deriv_eq]⟩

/-- The matched Fourier trace follows once the weighted vertex term and
continuity of the radius-weighted strain have been supplied. -/
theorem oddQuadrupoleProfile_eq_annularTrace_of_vertex
    {c : Constants} {I : Band} {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (H : Harmonics) (j : Fin 5) {s b : ℝ} (hs : 0 < s)
    (hSupp : ∀ k ∉ momentumAnnulus s b, z k = 0)
    (hRead : ContinuousOn (fun r => r * oddQuadrupoleMatchedStrain c I H j z U r) (Ici 0))
    (hTip : Tendsto (fun r => r ^ 2 * oddQuadrupoleMatchedStrain c I H j z U r -
        r * oddQuadrupoleVelocityMaster c H j (2 * I.center) z r) (𝓝[>] 0) (𝓝 0)) :
    EqOn (Canonical.FlatCone.profile c H z U (oddQuadrupoleMode j))
      (oddQuadrupoleAnnularTrace s b (oddQuadrupolePhysicalWeight c H j (2 * I.center) z)) (Ioi 0) := by
  let strain := oddQuadrupoleMatchedStrain c I H j z U
  let master := oddQuadrupoleVelocityMaster c H j (2 * I.center) z
  have hVariation : EqOn
      (fun r => variationTrace c H (Canonical.FlatCone.metric c z)
        (fun a => scalarPath (Canonical.FlatCone.wave c z a)) U r (oddQuadrupoleMode j))
      (fun r => r * strain r) (Ici 0) := by
    intro r hr
    rcases (show 0 ≤ r from hr).eq_or_lt with he | hp
    · subst r
      simp [variationTrace]
    · exact oddQuadrupole_variationTrace_eq_projectedScreen hz hU H j hp
  have hLaw (r : ℝ) (hr : 0 < r) :
      DifferentiableAt ℝ strain r ∧ DifferentiableAt ℝ (fun x => x * master x) r ∧
        r ^ 2 * deriv strain r = deriv (fun x => x * master x) r :=
    oddQuadrupoleMatchedStrain_law hz hU H j hs hSupp hr
  have h := oddQuadrupoleProfile_eq_master_of_strain c H z U j hVariation hRead hTip
    (fun r hr => (hLaw r hr).1) (fun r hr => (hLaw r hr).2.1) (fun r hr => (hLaw r hr).2.2)
  exact h.trans fun r hr => oddQuadrupoleVelocityMaster_eq_annularTrace c H j (2 * I.center)
    hz hs hSupp hr

end QG.Scalar.Laboratory
