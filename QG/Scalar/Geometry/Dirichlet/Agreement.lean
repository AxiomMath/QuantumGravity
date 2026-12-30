import QG.Scalar.Geometry.Dirichlet.Buffers
import QG.Scalar.Geometry.Dirichlet.Descent
import Mathlib.Analysis.Analytic.Uniqueness

/-! Restricted analyticity on the actual Fourier subspace suffices for
agreement on the whole intersection of the two chart balls. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace QG.Scalar.Geometry
open ScalarModel QG.Geometry Canonical Canonical.BH.RegularFlow

set_option synthInstance.maxSize 1024

variable {c : Constants} {R : ℝ} {lift : Amp → Aux} {E : Amp → ℝ} {grad : Amp → Amp}

theorem xNorm_smul {m : ℕ} {y : Amp} (a : ℝ) (hy : X m y) :
    xNorm m (a • y) = |a| * xNorm m y := by
  have hw : xWeight m (a • y) = a • xWeight m y := by
    funext k
    simp only [xWeight, weightedAmp, Pi.smul_apply, smul_comm (ScalarModel.bracket k ^ m) a]
  have h := Boson.ampLp_smul (a : ℂ) hy
  rw [Complex.coe_smul] at h
  rw [xNorm, ← Boson.ampLp_norm (x_smul a hy), hw, h, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    xNorm, Boson.ampLp_norm hy]

theorem xNorm_nonneg (m : ℕ) (y : Amp) : 0 ≤ xNorm m y := Real.sqrt_nonneg _

theorem xNorm_add_le {m : ℕ} {y z : Amp} (hy : X m y) (hz : X m z) :
    xNorm m (y + z) ≤ xNorm m y + xNorm m z := by
  have hw : xWeight m (y + z) = xWeight m y + xWeight m z := by
    funext k
    simp only [xWeight, weightedAmp, Pi.add_apply, smul_add]
  rw [xNorm, ← Boson.ampLp_norm (x_add hy hz), hw, Boson.ampLp_add hy hz, xNorm, xNorm,
    ← Boson.ampLp_norm hy, ← Boson.ampLp_norm hz]
  exact norm_add_le _ _

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- This uses analyticity *within* the image of the constraint subspace. -/
theorem energy_analytic_pullback (A : SmallBranch.AnalyticExtension R E grad)
    {f : P → Amp} {p : P} (h : ∀ᶠ u in 𝓝 p, inBall R (f u))
    (ha : AnalyticAt ℝ (coordinates 2 ∘ f) p) : AnalyticAt ℝ (E ∘ f) p := by
  obtain ⟨F, hF, he⟩ := A.energy
  let U := {u | inBall R (f u) ∧ AnalyticAt ℝ (coordinates 2 ∘ f) u}
  have hU : U ∈ 𝓝 p := h.and ha.eventually_analyticAt
  have hf : AnalyticOn ℝ (coordinates 2 ∘ f) U := fun _ hu => hu.2.analyticWithinAt
  exact AnalyticOn.analyticAt hU ((hF.comp hf (fun u hu => ⟨f u, hu.1, rfl⟩)).congr
    (fun u hu => (he (f u) hu.1).symm))

private theorem energy_ray_analytic (A : SmallBranch.AnalyticExtension R E grad)
    {y : Amp} (hy : inBall R y) :
    AnalyticOnNhd ℝ (fun t : ℝ => E (t • y)) (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  have hbound : |t| * xNorm 2 y < R := by
    rw [abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (xNorm_nonneg _ _) ht.2).trans_lt hy.2
  apply energy_analytic_pullback (f := fun s : ℝ => s • y) A
  · filter_upwards [((continuous_abs.mul continuous_const).continuousAt (x := t)).eventually
      (gt_mem_nhds hbound)] with u hu
    exact ⟨x_smul u hy.1, by rw [xNorm_smul u hy.1]; exact hu⟩
  · simp only [Function.comp_def, coordinates_smul _ hy.1]
    exact analyticAt_id.smul analyticAt_const

private theorem weighted_ray_analytic {z : Label} (h : smallData (einsteinChart c).radius z) :
    AnalyticOnNhd ℝ (fun t : ℝ => (einsteinChart c).energy (t • z)) (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  have hbound : ‖t • includeLabel 5 z‖ < (einsteinChart c).radius := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (smallData_include h)
  have ha : AnalyticAt ℝ (fun s : ℝ => s • includeLabel 5 z) t :=
    analyticAt_id.smul analyticAt_const
  simp only [Chart.energy, (einstein_bounds c).solution, einsteinSolve,
    SolutionGerm.atLabel, map_smul]
  exact ((einstein_bounds c).analytic _ hbound).2.comp (f := fun s : ℝ => s • includeLabel 5 z) ha

/-- The agreement field of canonical Evolution on the full shared domain. -/
theorem strongAgreement (A : SmallBranch.AnalyticExtension R E grad)
    (B : SmallBranch.StationaryClass c R lift)
    (hE : ∀ y, inBall R y → SmoothEnergy y → E y = Energy.action c y 0 (lift y))
    (z : Label) (hz : smallData (einsteinChart c).radius z) (hy : inBall R (energyData c z)) :
    E (energyData c z) = (einsteinChart c).energy z := by
  obtain ⟨r, hr, _, h⟩ := weightedLift_agrees_stationaryClass B
  have hb : ∀ᶠ t : ℝ in 𝓝 0, inBall R (energyData c (t • z)) := by
    have hlt : |(0 : ℝ)| * xNorm 2 (energyData c z) < R := by
      simpa using (xNorm_nonneg _ _).trans_lt hy.2
    filter_upwards [((continuous_abs.mul continuous_const).continuousAt (x := (0 : ℝ))).eventually
      (gt_mem_nhds hlt)] with t ht
    rw [energyData_smul]
    exact ⟨x_smul t hy.1, by rw [xNorm_smul t hy.1]; exact ht⟩
  have he : (fun t : ℝ => E (t • energyData c z)) =ᶠ[𝓝 0]
      (fun t => (einsteinChart c).energy (t • z)) := by
    have hc : Continuous (fun t : ℝ => t • z) := continuous_id.smul continuous_const
    filter_upwards [hb, (hc.tendsto' 0 0 (zero_smul ℝ z)).eventually (smallData_nhds hr)] with t ht hs
    rw [← energyData_smul, hE _ ht (CarrierLabels.smoothLabels _ _)]
    exact (h _ hs ht).2
  have hfull := (energy_ray_analytic A hy).eqOn_of_preconnected_of_eventuallyEq
    (weighted_ray_analytic hz) isPreconnected_Icc (Set.left_mem_Icc.mpr zero_le_one) he
  simpa only [one_smul] using hfull (Set.right_mem_Icc.mpr zero_le_one)

end QG.Scalar.Geometry
