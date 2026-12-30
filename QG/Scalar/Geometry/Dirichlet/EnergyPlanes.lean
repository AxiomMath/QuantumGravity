import QG.Scalar.Geometry.Dirichlet.Agreement

/-! Finite planes of the strong energy ball. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry
open ScalarModel Canonical Canonical.BH.RegularFlow

variable {m n : ℕ} {R : ℝ} {y : Amp} {E : Amp → ℝ} {grad : Amp → Amp}

@[simp] theorem xWeight_zero (m : ℕ) : xWeight m 0 = 0 := by
  funext k
  exact smul_zero _

theorem x_zero (m : ℕ) : X m 0 := by
  rw [X, xWeight_zero]
  exact Boson.zero_amplitude

@[simp] theorem xNorm_zero (m : ℕ) : xNorm m 0 = 0 := by
  rw [xNorm, xWeight_zero, Boson.normAmp_zero]

@[simp] theorem coordinates_zero (m : ℕ) : coordinates m 0 = 0 := by
  simpa only [zero_smul] using coordinates_smul 0 (x_zero m)

theorem coordinates_sum {ι : Type*} (s : Finset ι) {v : ι → Amp} (hv : ∀ i, X m (v i)) :
    X m (∑ i ∈ s, v i) ∧
    coordinates m (∑ i ∈ s, v i) = ∑ i ∈ s, coordinates m (v i) ∧
    xNorm m (∑ i ∈ s, v i) ≤ ∑ i ∈ s, xNorm m (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [x_zero]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨x_add (hv i) ih.1, by rw [coordinates_add (hv i) ih.1, ih.2.1],
      (xNorm_add_le (hv i) ih.1).trans (add_le_add le_rfl ih.2.2)⟩

theorem energyPlane {v : Fin n → Amp} (hy : X m y) (hv : ∀ i, X m (v i))
    (a : Fin n → ℝ) :
    X m (y + ∑ i, a i • v i) ∧
    coordinates m (y + ∑ i, a i • v i) =
      coordinates m y + ∑ i, a i • coordinates m (v i) ∧
    xNorm m (y + ∑ i, a i • v i) ≤ xNorm m y + ∑ i, |a i| * xNorm m (v i) := by
  obtain ⟨h, he, hb⟩ := coordinates_sum Finset.univ (fun i => x_smul (a i) (hv i))
  refine ⟨x_add hy h, ?_, (xNorm_add_le hy h).trans (add_le_add le_rfl ?_)⟩
  · rw [coordinates_add hy h, he]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => coordinates_smul (a i) (hv i))
  · exact hb.trans_eq (Finset.sum_congr rfl fun i _ => xNorm_smul (a i) (hv i))

theorem energyPlane_ball (hy : inBall R y) {v : Fin n → Amp} (hv : ∀ i, X 2 (v i)) :
    ∀ᶠ a : Fin n → ℝ in 𝓝 0, inBall R (y + ∑ i, a i • v i) := by
  let f (a : Fin n → ℝ) := xNorm 2 y + ∑ i, |a i| * xNorm 2 (v i)
  have hc : Continuous f := by unfold f; fun_prop
  have h : f 0 < R := by simpa [f] using hy.2
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with a ha
  exact ⟨(energyPlane hy.1 hv a).1, (energyPlane hy.1 hv a).2.2.trans_lt ha⟩

theorem coordinates_analytic (hy : X m y) {v : Fin n → Amp} (hv : ∀ i, X m (v i))
    (p : Fin n → ℝ) :
    AnalyticAt ℝ (fun a : Fin n → ℝ => coordinates m (y + ∑ i, a i • v i)) p := by
  have he (a : Fin n → ℝ) := (energyPlane hy hv a).2.1
  simp_rw [he]
  apply AnalyticAt.add analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).analyticAt _ |>.smul
    analyticAt_const

/-- The separate finite-plane clause of Evolution.analytic follows from the
restricted analytic extension, including at nonsmooth points of the X₂ ball. -/
theorem energy_analytic_plane (A : SmallBranch.AnalyticExtension R E grad)
    (hy : inBall R y) (n : ℕ) (v : Fin n → Amp) (hv : ∀ i, X 2 (v i)) :
    AnalyticAt ℝ (fun a : Fin n → ℝ => E (y + ∑ i, a i • v i)) 0 :=
  energy_analytic_pullback A (energyPlane_ball hy hv) (coordinates_analytic hy.1 hv 0)

theorem smoothFamily_plane (hy : SmoothEnergy y) {v : Fin n → Amp}
    (hv : ∀ i, SmoothEnergy (v i)) :
    TangentBuffer.SmoothFamily (fun a : Fin n → ℝ => y + ∑ i, a i • v i) Set.univ := by
  refine ⟨fun a _ m => (energyPlane (hy m) (fun i => hv i m) a).1, fun m p _ => ?_⟩
  exact ((coordinates_analytic (hy m) (fun i => hv i m) p).contDiffAt).contDiffWithinAt

theorem energy_ray_ball (hy : inBall R y) {v : Amp} (hv : X 2 v) :
    ∀ᶠ t : ℝ in 𝓝 0, inBall R (y + t • v) := by
  have hc : Continuous (fun t : ℝ => xNorm 2 y + |t| * xNorm 2 v) := by fun_prop
  have h : xNorm 2 y + |(0 : ℝ)| * xNorm 2 v < R := by simpa using hy.2
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with t ht
  refine ⟨x_add hy.1 (x_smul t hv), (xNorm_add_le hy.1 (x_smul t hv)).trans_lt ?_⟩
  rw [xNorm_smul t hv]
  exact ht

theorem energy_analytic_ray (A : SmallBranch.AnalyticExtension R E grad)
    (hy : inBall R y) {v : Amp} (hv : X 2 v) :
    AnalyticAt ℝ (fun t : ℝ => E (y + t • v)) 0 := by
  apply energy_analytic_pullback (f := fun t : ℝ => y + t • v) A (energy_ray_ball hy hv)
  have he (t : ℝ) : coordinates 2 (y + t • v) = coordinates 2 y + t • coordinates 2 v := by
    rw [coordinates_add hy.1 (x_smul t hv), coordinates_smul t hv]
  simp only [Function.comp_def, he]
  exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)

end QG.Scalar.Geometry
