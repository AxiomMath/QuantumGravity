import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixUniformResidual
import QG.Scalar.Geometry.MassVariation.MassRayFrozenPrimalSecant
import QG.Scalar.Geometry.MassVariation.MassRayEntranceAction

/-! Physical value and strict metric margins on the completed scalar
stationary graph, before identification of any selected endpoint. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Canonical.BH.RegularFlow (coordinates)

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 2048

open private phaseSixValueBoundedMap from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixValueJets
open private scalarOnly_tensor_fields from QG.Canonical.RadialFields
open private exists_uniform_pos_of_cobounded_end from QG.Scalar.Geometry.MassVariation.MassRayMargin
open private regularPoint_of_auxiliary_two from QG.Scalar.Geometry.MassVariation.MassRayFrozenPrimalSecant

/-- A single bounded linear operator controls the physical value
difference of any two completed endpoints using the same entrance. -/
theorem phaseSix_physical_values_difference_le :
    ∃ C ≥ (0 : ℝ), ∀ {y Y₁ Y₂ : Amp} {a : Aux},
      SmoothEnergy y → SmoothEnergy Y₁ → SmoothEnergy Y₂ →
      SpatialJetMemLp ∞ (fun x => (baseDensityValues units y a x).coords) →
      ∀ z₁ z₂ : StrongPhaseSixParameter,
        coordinates 6 y + z₁.1 = coordinates 6 Y₁ →
        coordinates 6 y + z₂.1 = coordinates 6 Y₂ →
        ∀ x, ‖(baseDensityValues units Y₁ (phaseSixAuxiliary a z₁) x).coords -
          (baseDensityValues units Y₂ (phaseSixAuxiliary a z₂) x).coords‖ ≤ C * ‖z₁-z₂‖ := by
  let L := phaseSixValueBoundedMap [] (by simp)
  refine ⟨‖L‖,norm_nonneg L,?_⟩
  intro y Y₁ Y₂ a hy hY₁ hY₂ ha z₁ z₂ hz₁ hz₂ x
  rw [← phaseSixCompletedValue_eq hy hY₁ ha hz₁, ← phaseSixCompletedValue_eq hy hY₂ ha hz₂]
  have he : phaseSixCompletedValue ha z₁ x - phaseSixCompletedValue ha z₂ x = L (z₁-z₂) x := by
    rw [map_sub,BoundedContinuousFunction.sub_apply]
    change _ + L z₁ x - (_ + L z₂ x) = L z₁ x - L z₂ x
    abel
  rw [he]
  exact ((L (z₁-z₂)).norm_coe_le_norm x).trans (L.le_opNorm _)

private theorem scalarMetric_eq {y : Amp} (hy : ScalarOnly y) (a : Aux) (x : Space3) :
    spatialMetric units y a x = (1 + a.1.1 x) • (1 : Mat3) := by
  ext i j
  have h := congrFun (scalarOnly_tensor_fields hy i j).1 x
  simp [spatialMetric, h, Matrix.one_apply, kr]

/-- The stationary entrance supplies one ball on which every
represented scalar-only endpoint has strict spatial metric and lapse
margins and two continuous spatial derivatives. -/
theorem continuation_phaseSix_scalar_regular_ball
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) :
    ∃ r > (0 : ℝ), ∀ (Y : Amp) (z : StrongPhaseSixParameter), ‖z‖ < r →
      SmoothEnergy Y → ScalarOnly Y →
      Energy.RegularPoint units Y (phaseSixAuxiliary (A.a t) z) ∧
      ∀ f ∈ auxFields (phaseSixAuxiliary (A.a t) z), ContDiff ℝ 2 f := by
  have hstat := (A.lift t).2.2.2.2.2.1
  have hf (q : AuxiliarySlot) := hstat.regular _ (auxiliarySlot_mem _ q)
  let H (q : AuxiliarySlot) (x : Space3) := 1 + auxiliarySlot (A.a t) q x
  have hEnd (q : AuxiliarySlot) : Tendsto (H q) (Bornology.cobounded Space3) (𝓝 1) := by
    simpa only [H,add_zero] using tendsto_const_nhds.add (hf q).2.1
  have hCont (q : AuxiliarySlot) : Continuous (H q) :=
    continuous_const.add ((hf q).1 0).continuous
  have hPos (x : Space3) : 0 < H (false,none) x := by
    have h := (hstat.margins x).1.2 (x := Finsupp.single (0 : Axis) (1 : ℝ)) (by simp)
    rw [scalarMetric_eq (A.lift t).1] at h
    simpa [H,Matrix.smul_apply,auxiliarySlot] using h
  obtain ⟨m,hm,hmx⟩ := exists_uniform_pos_of_cobounded_end zero_lt_one (hCont (false,none))
    hPos (hEnd (false,none))
  obtain ⟨l,hl,hlx⟩ := exists_uniform_pos_of_cobounded_end zero_lt_one (hCont (true,none))
    (fun x => (hstat.margins x).2.1) (hEnd (true,none))
  let C := ‖(dirichletValue 4 : ScalarCompletion 6 →L[ℝ] BoundedField)‖
  let r := (min m l) / (C+1)
  refine ⟨r,div_pos (lt_min hm hl) (by positivity),fun Y z hz hY hScalar => ?_⟩
  have hSmall (q : AuxiliarySlot) (x : Space3) : ‖dirichletValue 4 (z.2 q) x‖ < min m l := by
    have hnorm : ‖z.2 q‖ ≤ ‖z‖ := (norm_le_pi_norm z.2 q).trans (norm_snd_le z)
    calc
      _ ≤ ‖dirichletValue 4 (z.2 q)‖ := (dirichletValue 4 (z.2 q)).norm_coe_le_norm x
      _ ≤ C * ‖z.2 q‖ := (dirichletValue 4).le_opNorm _
      _ ≤ (C+1) * ‖z‖ :=
        mul_le_mul (by linarith) hnorm (norm_nonneg _) (by positivity)
      _ < min m l := by
        rw [mul_comm]
        exact (lt_div_iff₀ (by positivity : 0 < C+1)).mp hz
  have hSmooth : ∀ f ∈ auxFields (phaseSixAuxiliary (A.a t) z), ContDiff ℝ 2 f := by
    intro f hf'
    obtain ⟨q,rfl⟩ := mem_auxFields_iff.mp hf'
    rw [phaseSixAuxiliary_slot]
    exact ((hf q).1 2).add (nativeAuxiliaryIncrement_dirichlet z.2 q).1
  refine ⟨regularPoint_of_auxiliary_two hY hSmooth (fun x => ?_),hSmooth⟩
  have hAt (q : AuxiliarySlot) :
      1 + auxiliarySlot (phaseSixAuxiliary (A.a t) z) q x =
        H q x + dirichletValue 4 (z.2 q) x := by
    rw [phaseSixAuxiliary_slot,nativeAuxiliaryIncrement_slot]
    simp only [Pi.add_apply,H,add_assoc]
  have hu := (abs_lt.mp (Real.norm_eq_abs _ ▸ hSmall (false,none) x)).1
  have hn := (abs_lt.mp (Real.norm_eq_abs _ ▸ hSmall (true,none) x)).1
  rw [scalarMetric_eq hScalar]
  constructor
  · apply Matrix.PosDef.one.smul
    change 0 < 1 + auxiliarySlot (phaseSixAuxiliary (A.a t) z) (false,none) x
    rw [hAt]
    linarith only [hu,hmx x,min_le_left m l]
  · change 0 < 1 + auxiliarySlot (phaseSixAuxiliary (A.a t) z) (true,none) x
    rw [hAt]
    linarith only [hn,hlx x,min_le_right m l]

end QG.Scalar.Geometry.Dirichlet
