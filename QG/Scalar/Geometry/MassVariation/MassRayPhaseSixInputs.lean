import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixFourier
import QG.Scalar.Geometry.ForwardRates.PositionInput
import QG.Scalar.Geometry.ForwardRates.VelocityInput
import QG.Scalar.Geometry.Flow.ScaleGradient
import QG.Scalar.Geometry.MassVariation.MassRayStrongInputJets

/-! Strong Dirichlet representatives for all completed order-six free inputs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

open private exists_cutoff_of_memLp from QG.Scalar.Geometry.Dirichlet.ScalarApproxCutoff
open private scalarJets_coordinate_any from QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery
open private smooth_velocity from QG.Scalar.Geometry.ForwardRates.VelocityInput
open private position_smooth_orders from QG.Scalar.Geometry.ForwardRates.PositionInput

private abbrev GradientMaps (s : ℕ) :=
  (l : List Axis) → 0 < l.length → l.length ≤ s+1 → Phase →L[ℝ] PhysicalL2

private def freeScalarJets {s : ℕ} (D : GradientMaps s) : Phase →L[ℝ] Jets s :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun a : Orders s =>
      (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun ij : Axis × Axis =>
          if ij.2 = 0 then D (ij.1 :: List.ofFn a.2) (by simp) (by
            simp only [List.length_cons, List.length_ofFn]
            exact a.1.isLt) else 0

private def freeScalarInput {s : ℕ} (D : GradientMaps s) : Phase →L[ℝ] ScalarCompletion s :=
  (scalarSpace s).orthogonalProjectionOnto ∘L freeScalarJets D

private theorem freeScalarInput_approx {s : ℕ} (D : GradientMaps s) (z : Phase) {f : Function3}
    (hf : ∀ m : ℕ, ContDiff ℝ m f) (hbase : MemLp f 2 volume ∨ MemLp f 6 volume)
    (hD : ∀ l h₀ hl, ⇑(D l h₀ hl z) =ᵐ[volume] spatialDerivative f l) :
    ∃ g : ℕ → Test, Tendsto (fun n => includeScalar s (g n)) atTop (𝓝 (freeScalarInput D z)) ∧
      ∀ x, ∀ᶠ n in atTop, (⇑(g n)) =ᶠ[𝓝 x] f := by
  have hMem (l : List Axis) (h₀ : 0 < l.length) (hl : l.length ≤ s+1) :
      MemLp (spatialDerivative f l) 2 volume :=
    (Lp.memLp (D l h₀ hl z)).ae_eq (hD l h₀ hl)
  obtain ⟨g,hg,hloc⟩ := exists_cutoff_of_memLp (s+1) f hf hbase hMem
  let J := freeScalarJets D z
  have hJ : Tendsto (fun n => scalarJets s (g n)) atTop (𝓝 J) := by
    apply (PiLp.homeomorph 2 (fun _ : Orders s => TensorL2)).isEmbedding.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro a
    apply (PiLp.homeomorph 2 (fun _ : Axis × Axis => RealL2)).isEmbedding.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    rintro ⟨i,j⟩
    let l := i :: List.ofFn a.2
    have h₀ : 0 < l.length := by simp [l]
    have hl : l.length ≤ s+1 := by simpa only [l,List.length_cons,List.length_ofFn] using Nat.succ_le_of_lt a.1.isLt
    change Tendsto (fun n => scalarJets s (g n) a (i,j)) atTop (𝓝 (J a (i,j)))
    have hcoord : J a (i,j) = if j = 0 then D l h₀ hl z else 0 := by
      by_cases hj : j = 0 <;> simp [J, freeScalarJets, l, hj]
    rw [hcoord]
    simp only [scalarJets_coordinate_any]
    by_cases hj : j = 0
    · have hlim := tendsto_cutoffDerivative (hMem l h₀ hl) (hg l (Or.inl h₀) hl)
      have he : (hMem l h₀ hl).toLp (spatialDerivative f l) = D l h₀ hl z :=
        Lp.ext ((hMem l h₀ hl).coeFn_toLp.trans (hD l h₀ hl).symm)
      rw [he] at hlim
      simpa only [ite_eq_left hj] using hlim
    · simpa only [ite_eq_right hj] using tendsto_const_nhds (x := (0 : RealL2))
  have hmem : J ∈ scalarSpace s :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hJ
      (.of_forall fun n => (includeScalar s (g n)).property)
  let u : ScalarCompletion s := ⟨J,hmem⟩
  have he : freeScalarInput D z = u :=
    (scalarSpace s).orthogonalProjectionOnto_mem_subspace_eq_self u
  rw [he]
  exact ⟨g,Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr hJ,hloc⟩

private def positionGradientSix (i : ScalarModel.Component) : GradientMaps 6 :=
  fun l h₀ hl => phaseSixPositionDerivativeLp l h₀ hl i

private def velocityGradientSix (i : ScalarModel.Component) : GradientMaps 5 :=
  fun l _ hl => phaseSixVelocityDerivativeLp l hl i

/-- Order-six homogeneous position space, including the seventh spatial
derivative in its gradient coordinates. -/
def phaseSixPositionInput (i : ScalarModel.Component) : Phase →L[ℝ] ScalarCompletion 6 :=
  freeScalarInput (positionGradientSix i)

/-- A velocity lies in the homogeneous order-five space as well as the
inhomogeneous L² spaces supplied by its Fourier derivative maps. -/
def phaseSixVelocityInput (i : ScalarModel.Component) : Phase →L[ℝ] ScalarCompletion 5 :=
  freeScalarInput (velocityGradientSix i)

private theorem positionInputSix_approx {y : Amp} (hy : SmoothEnergy y) (i : ScalarModel.Component) :
    ∃ g : ℕ → Test, Tendsto (fun n => includeScalar 6 (g n)) atTop (𝓝 (phaseSixPositionInput i (coordinates 6 y))) ∧
      ∀ x, ∀ᶠ n in atTop, (⇑(g n)) =ᶠ[𝓝 x] position y i :=
  freeScalarInput_approx (positionGradientSix i) (coordinates 6 y)
    (position_smooth_orders hy i)
    (Or.inr (position_memLp_six hy i))
    (fun l h₀ hl => phaseSixPositionDerivativeLp_ae l h₀ hl i hy)

private theorem velocityInputSix_approx {y : Amp} (hy : SmoothEnergy y) (i : ScalarModel.Component) :
    ∃ g : ℕ → Test, Tendsto (fun n => includeScalar 5 (g n)) atTop (𝓝 (phaseSixVelocityInput i (coordinates 6 y))) ∧
      ∀ x, ∀ᶠ n in atTop, (⇑(g n)) =ᶠ[𝓝 x] velocity y i := by
  apply freeScalarInput_approx (velocityGradientSix i) (coordinates 6 y) (smooth_velocity hy i)
  · have h := phaseSixVelocityDerivativeLp_ae [] (by simp) i hy
    exact Or.inl ((Lp.memLp _).ae_eq h)
  · exact fun l _ hl => phaseSixVelocityDerivativeLp_ae l hl i hy

private theorem dirichletValue_eq_of_approx {m : ℕ} {u : ScalarCompletion (m+2)} {g : ℕ → Test} {f : Function3}
    (hu : Tendsto (fun n => includeScalar (m+2) (g n)) atTop (𝓝 u))
    (hf : ∀ x, ∀ᶠ n in atTop, (⇑(g n)) =ᶠ[𝓝 x] f) :
    ⇑(dirichletValue m u) = f := by
  funext x
  have hc : Continuous fun u : ScalarCompletion (m+2) => dirichletValue m u x :=
    (BoundedContinuousFunction.lipschitz_eval_const x).continuous.comp (dirichletValue m).continuous
  apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp hu)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hf x] with n hn
  exact hn.eq_of_nhds.symm.trans ((congrFun (dirichletValue_test m (g n)) x).symm)

theorem phaseSixPositionInput_value {y : Amp} (hy : SmoothEnergy y) (i : ScalarModel.Component) :
    ⇑(dirichletValue 4 (phaseSixPositionInput i (coordinates 6 y))) = position y i := by
  obtain ⟨g,hu,hf⟩ := positionInputSix_approx hy i
  exact dirichletValue_eq_of_approx hu hf

theorem phaseSixVelocityInput_value {y : Amp} (hy : SmoothEnergy y) (i : ScalarModel.Component) :
    ⇑(dirichletValue 3 (phaseSixVelocityInput i (coordinates 6 y))) = velocity y i := by
  obtain ⟨g,hu,hf⟩ := velocityInputSix_approx hy i
  exact dirichletValue_eq_of_approx hu hf

/-- On smooth data the order-six representative agrees with the original
order-two representative after applying the bounded phase restriction. -/
theorem phaseSixPositionInput_lower {y : Amp} (hy : SmoothEnergy y) (i : ScalarModel.Component) :
    dirichletForget (by decide : 2 ≤ 6) (phaseSixPositionInput i (coordinates 6 y)) =
      positionInput i (scaleDrop 4 (coordinates 6 y)) := by
  apply scalar_ext
  intro x
  rw [show scaleDrop 4 (coordinates 6 y) = coordinates 2 y from scaleDrop_coordinates 4 hy]
  change dirichletValue 4 (phaseSixPositionInput i (coordinates 6 y)) x =
    scalarDerivativeBCF [] (by simp) (positionInput i (coordinates 2 y)) x
  rw [phaseSixPositionInput_value hy i, positionInput_apply hy i]

end QG.Scalar.Geometry.Dirichlet
