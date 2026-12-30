import QG.Scalar.Geometry.MassVariation.MassRaySelectedSecant

/-! Order-zero comparison for the Hessian on a frozen-multiplier path. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

/-- A physical path with uniformly convergent values and L³ rates gives
the same multiplier continuity as the stationary secant. No stationarity
is needed at the approaching endpoints. -/
theorem continuation_frozen_hessian_eventually_kernelBound
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (y : ℝ → Amp) (a : ℝ → Aux)
    {ε : ℝ} (hε : 0 < ε) :
    let V (s : ℝ) (x : Space3) := (baseDensityValues units (y s) (a s) x).coords
    let D (s : ℝ) (x : Space3) := (baseDensityRates units (y s) (a s) x).coords
    let V₀ (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
    let D₀ (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).coords
    (∀ᶠ s in 𝓝 (0 : ℝ), Continuous (V s) ∧ Continuous (D s) ∧ MemLp (D s) 3 volume) →
    (∀ e > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, ‖V s x - V₀ x‖ < e) →
    Tendsto (fun s => lpNorm (D s - D₀) 3 volume) (𝓝 0) (𝓝 0) →
    ∀ᶠ s in 𝓝 (0 : ℝ), ∃ K : WeakHessianCoefficients,
      (∀ i j, K.kernel i j =ᵐ[volume] canonicalHessianKernel units (y s) (a s) i j) ∧
      AuxiliaryKernelBound (canonicalHessianKernel units (y s) (a s) -
        canonicalHessianKernel units (A.y t) (A.a t)) ε := by
  intro V D V₀ D₀ hreg hval hrate
  obtain ⟨R,m,hm,hcentre⟩ := continuation_centre_value_margin A t
  have hV₀ : Continuous V₀ := ((continuation_centre_value_spatialJetMemLp A t).smooth 0).continuous
  have hD₀ := continuation_centre_rate_spatialJetMemLp A t
  have h := eventually_interpolation_multiplier_bound units V₀ D₀ V V D D
    hV₀ (hD₀.smooth 0).continuous (hD₀.memLp []) hm hcentre
    (hreg.mono fun _ hs => ⟨hs.1,hs.1,hs.2.1,hs.2.1,hs.2.2,hs.2.2⟩)
    (fun e he => (hval e he).mono fun _ hs x => ⟨hs x,hs x⟩)
    (fun e he => (((tendsto_order.mp hrate).2 e he).mono fun _ hs => ⟨hs,hs⟩)) hε
  filter_upwards [h] with s hs
  have hs := hs 0 (left_mem_Icc.mpr zero_le_one)
  have hV' (v : DensityValues) : DensityValues.ofCoords v.coords = v := by cases v; rfl
  have hD' (d : DensityRates) : DensityRates.ofCoords d.coords = d := by cases d; rfl
  have hK (i j : AuxiliaryJet) : MemLp (canonicalHessianKernel units (y s) (a s) i j)
      (coefficientExponent i j) volume := by
    change MemLp (fun x => densityJetCoefficient units (baseDensityValues units (y s) (a s) x)
      (baseDensityRates units (y s) (a s) x) i j) (coefficientExponent i j) volume
    simpa only [sub_zero,one_smul,zero_smul,add_zero,fieldHessianCoefficient,
      hV',hD',V,D] using hs.1 i j
  refine ⟨fun i j => (hK i j).toLp _, fun i j => (hK i j).coeFn_toLp, ?_⟩
  simpa only [sub_zero,one_smul,zero_smul,add_zero,fieldHessianCoefficient,
    hV',hD',canonicalHessianKernel,V,D,V₀,D₀,Pi.sub_def] using hs.2

end QG.Scalar.Geometry.Dirichlet
