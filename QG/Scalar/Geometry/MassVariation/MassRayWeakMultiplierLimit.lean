import QG.Scalar.Geometry.MassVariation.MassRayWeakMultiplier
import QG.Scalar.Geometry.MassVariation.MassRayWeakResidualCoordinates

/-! Strong weak-Dirichlet comparison of stationary multipliers when the
frozen primal path converges in the physical ADM coordinates. -/

noncomputable section
open Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal InnerProductSpace Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical

set_option synthInstance.maxSize 2048
private local instance multiplierLimitThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

open private compactAuxSubmodule includeCompactWeak dense_includeCompactWeak from
  QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse

@[reducible] private local instance multiplierLimitNormed : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] private local instance multiplierLimitInner : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

/-- At a stationary centre, the exact weak residual is zero. It
converges strongly to zero on any path with uniform convergence of
values and strong convergence of the two spatial Lebesgue rate
representatives on a fixed physical determinant band. -/
theorem exists_weakADMResidual_tendsto_zero {ι : Type*} {l : Filter ι}
    (c : Constants) (y : ι → Amp) (a : ι → Aux) (y₀ : Amp) (a₀ : Aux)
    (hy₀ : SmoothEnergy y₀) (ha₀ : Energy.Stationary c y₀ 0 a₀)
    (Z : ι → WeakADMCoordinates) (Z₀ : WeakADMCoordinates) (hZ : Tendsto Z l (𝓝 Z₀))
    (hZ₀ : RepresentsWeakADMCoordinates c Z₀ y₀ a₀)
    (hrep : ∀ᶠ s in l, RepresentsWeakADMCoordinates c (Z s) (y s) (a s))
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hdet₀ : ∀ x, m ≤ (baseDensityValues c y₀ a₀ x).metric.det ∧
      (baseDensityValues c y₀ a₀ x).metric.det ≤ M)
    (hdet : ∀ᶠ s in l, ∀ x, m ≤ (baseDensityValues c (y s) (a s) x).metric.det ∧
      (baseDensityValues c (y s) (a s) x).metric.det ≤ M) :
    ∃ R : ι → WeakAuxiliary, Tendsto R l (𝓝 0) ∧
      ∀ᶠ s in l, ∀ v : TestAux, compactAux v →
        ⟪R s, includeWeakAux v⟫_ℝ = weakVariation c (y s) (a s) (testAux v) := by
  obtain ⟨F,hF,hpair⟩ := exists_canonicalWeakResidual_coordinates c hm hM 0
  have hzero : F Z₀ = 0 := by
    apply (ext_inner_right ℝ)
    intro v
    refine dense_includeCompactWeak.induction_on v
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
    intro v
    change ⟪F Z₀, includeWeakAux v.val⟫_ℝ = ⟪(0 : WeakAuxiliary), includeWeakAux v.val⟫_ℝ
    rw [inner_zero_left, hpair Z₀ y₀ a₀ hZ₀ hdet₀ v.val v.property]
    exact stationary_compact_weak_zero ha₀ hy₀ v.val v.property
  refine ⟨F ∘ Z, ?_, ?_⟩
  · rw [← hzero]
    exact hF.continuous.continuousAt.tendsto.comp hZ
  · filter_upwards [hrep,hdet] with s hs hd v hv
    exact hpair (Z s) (y s) (a s) hs hd v hv

/-- The same fixed inverse controls multiplier differences from a
frozen path with vanishing weak residual. The estimate uses only a
one-sided bound on the frozen Hessian near the reference. -/
theorem weakMultiplierCorrection_tendsto_zero {ι : Type*} {l : Filter ι}
    (c : Constants) (y : ι → Amp) (a d : ι → Aux)
    (u : ι → AuxiliarySlot → ScalarCompletion 6) (R : ι → WeakAuxiliary)
    (hR : Tendsto R l (𝓝 0))
    (T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary) {C e : ℝ} (hC : 0 ≤ C) (he : C * e ≤ 1/2)
    (hInv : ∀ z, ‖T.symm z‖ ≤ C * ‖z‖)
    (hpath : ∀ᶠ s in l, Energy.RegularPoint c (y s) (a s) ∧ SmoothEnergy (y s) ∧
      (∀ f ∈ auxFields (a s), ContDiff ℝ 2 f) ∧ (∀ f ∈ auxFields (d s), ContDiff ℝ 2 f) ∧
      (∀ x, IsMultiplierJet (auxiliaryJetAt (d s) x)) ∧
      Energy.Stationary c (y s) 0 (a s + d s) ∧
      (∀ q x, dirichletValue 4 (u s q) x = auxiliarySlot (d s) q x) ∧
      (∀ v : TestAux, compactAux v → ⟪R s, includeWeakAux v⟫_ℝ =
        weakVariation c (y s) (a s) (testAux v)) ∧
      ∃ K : WeakHessianCoefficients,
        (∀ i j, K.kernel i j =ᵐ[volume] canonicalHessianKernel c (y s) (a s) i j) ∧
        ‖T.toContinuousLinearMap - weakHessianOperator K‖ ≤ e) :
    Tendsto (fun s => strongAuxiliaryForget (u s)) l (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have hlim : Tendsto (fun s => (2*C) * ‖R s‖) l (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using hR.norm.const_mul (2*C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hpath] with s hs
  obtain ⟨hr,hy,ha,hd,hm,hstat,hu,hpair,K,hK,hDiff⟩ := hs
  exact weakMultiplierCorrection_norm_le hr hy ha hd hm hstat K hK (u s) hu (R s) hpair T hC he hInv hDiff

end QG.Scalar.Geometry.Dirichlet
