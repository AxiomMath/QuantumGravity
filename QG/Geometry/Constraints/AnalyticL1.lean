import QG.Geometry.Constraints.BranchRadius
import QG.Geometry.Hamiltonian.SolvedPlanes

/-! Analyticity in the spatial L¹ norm. This uses the same weighted
supremum series as the absolutely convergent spatial integrals. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

abbrev SpatialL1 := Lp ℝ 1 (volume : Measure Space3)

private def weightedL1 {g : Function3} (hg : Integrable g) : BoundedField →L[ℝ] SpatialL1 := by
  let L : BoundedField →ₗ[ℝ] SpatialL1 :=
    { toFun := fun F => (integrable_bounded hg F).toL1 _
      map_add' := fun F G => by
        rw [← Integrable.toL1_add]
        refine (Integrable.toL1_eq_toL1_iff ..).mpr (.of_forall fun x => ?_)
        simp [mul_add]
      map_smul' := fun r F => by
        rw [RingHom.id_apply, ← Integrable.toL1_smul]
        refine (Integrable.toL1_eq_toL1_iff ..).mpr (.of_forall fun x => ?_)
        simp [mul_left_comm] }
  refine L.mkContinuous (∫ x, ‖g x‖) fun F => ?_
  change ‖(integrable_bounded hg F).toL1 _‖ ≤ _
  rw [Integrable.norm_toL1_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm (integrable_bounded hg F).aestronglyMeasurable,
    ← integral_mul_const]
  exact integral_mono (integrable_bounded hg F).norm (hg.norm.mul_const _) fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm x) (norm_nonneg _)

variable {d j s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → Function3} {c : Constants}

def AnalyticL1 (f : E → Function3) : Prop :=
  ∃ A : E → SpatialL1, AnalyticAt ℝ A 0 ∧ (∀ᶠ y in 𝓝 0, ⇑(A y) =ᵐ[volume] f y) ∧
    ∀ n (v : Fin n → E), ⇑(iteratedFDeriv ℝ n A 0 v) =ᵐ[volume] variation f v

theorem Decay.analyticL1 (hf : Decay d f) (hd : 12 < d) : AnalyticL1 f := by
  obtain ⟨F, ha, he⟩ := hf
  have hw := weight_integrable hd
  refine ⟨weightedL1 hw ∘ F, ((weightedL1 hw).analyticAt _).comp ha, ?_, ?_⟩
  · filter_upwards [he] with y hy
    exact (integrable_bounded hw (F y)).coeFn_toL1.trans (.of_forall fun x => (hy x).symm)
  · intro n v
    rw [(weightedL1 hw).iteratedFDeriv_comp_left ha.contDiffAt le_rfl,
      funext (variation_weight ha he v)]
    exact (integrable_bounded hw (iteratedFDeriv ℝ n F 0 v)).coeFn_toL1

theorem SolutionGerm.laplace_analyticL1 (S : SolutionGerm c s) :
    AnalyticL1 (fun Z => grad2 (readPotential (S.solve Z)).u) :=
  S.laplace_decay.analyticL1 (by decide)

theorem curvature_analyticL1 (C : Chart c) [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] Label) :
    AnalyticL1 (fun y => curvatureVolume (metric c (L y) (C.solve (L y)))) :=
  ((plane_bounds C L).curvature_volume 0).bound.analyticL1 (by decide)

theorem density_analyticL1 (C : Chart c) [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] Label)
    (ν : Contraction j) (hj : 2 ≤ j) : AnalyticL1 (fun y => ν.density C (L y)) :=
  ((plane_bounds C L).density ν 0).bound.analyticL1 (by omega)

end QG.Geometry
