import QG.Scalar.Geometry.MassVariation.MassRayEntranceStrongPairing
import QG.Scalar.Geometry.MassVariation.MassRayStrongResidualDerivative
import QG.Scalar.Geometry.MassVariation.MassRayStrongResidualIFT

/-! The exact residual comparisons on smooth increments suffice at the
physical entrance of the implicit mass ray. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 2048

@[reducible] private local instance entranceImplicitWeakNormedSpace : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] private local instance entranceImplicitWeakInnerProduct : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

open private testSlot_value from QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse

private theorem nativeAuxiliaryIncrement_test (s : ℝ) (v : TestAux) :
    nativeAuxiliaryIncrement (s • fun q => includeScalar 6 (testSlot q v)) = s • testAux v := by
  have h (q : AuxiliarySlot) :
      auxiliarySlot (nativeAuxiliaryIncrement (s • fun q => includeScalar 6 (testSlot q v))) q =
        s • auxiliarySlot (testAux v) q := by
    rw [nativeAuxiliaryIncrement_slot]
    change ⇑(dirichletValue 4 (s • includeScalar 6 (testSlot q v))) = _
    rw [map_smul]
    change s • (⇑(dirichletValue 4 (includeScalar 6 (testSlot q v))) : Function3) = _
    rw [dirichletValue_test, testSlot_value]
  exact Prod.ext (Prod.ext (h (false, none)) (funext fun i => h (false, some i)))
    (Prod.ext (h (true, none)) (funext fun i => h (true, some i)))

/-- For the actual affine free ray the compact physical pairings and the
stationary zero identify the derivative and construct the local strong
zero set at the unperturbed entrance. -/
theorem continuation_entrance_implicit_of_compact_pairing
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C) (v : Amp)
    {U : Set StrongRayParameter} (hU : IsOpen U) (hbase : (0,0) ∈ U)
    (F : StrongRayParameter → AuxiliarySlot → ScalarCompletion 6) (hF : ContDiffOn ℝ 4 F U)
    (hzero : F (0,0) = 0)
    (hpair : ∀ z ∈ U, ∀ w : TestAux, compactAux w →
      ⟪strongAuxiliaryForget (F z), includeWeakAux w⟫_ℝ =
        weakVariation units (A.y t + z.1 • v) (A.a t + nativeAuxiliaryIncrement z.2) (testAux w)) :
    ∃ Z : ℝ → AuxiliarySlot → ScalarCompletion 6, Z 0 = 0 ∧ ContDiffAt ℝ 4 Z 0 ∧
      (∀ᶠ r in 𝓝 0, F (r,Z r) = 0) ∧
      (∀ᶠ q in 𝓝 (0,0), F q = 0 ↔ Z q.1 = q.2) := by
  have hF₀ : ContDiffAt ℝ 4 F (0,0) := hF.contDiffAt (hU.mem_nhds hbase)
  apply continuation_centre_strong_residual_implicit A t hC F 0 hF₀ hzero
  apply continuation_strongResidual_partialDerivative A t F 0 (hF₀.differentiableAt (by norm_num))
  intro u w hu hw
  let d := fun q => includeScalar 6 (testSlot q u)
  let line (s : ℝ) : StrongRayParameter := (0, 0 + s • d)
  have hline₀ : line 0 = (0,0) := by simp [line]
  have hline : Continuous line := continuous_const.prodMk (continuous_const.add
    (continuous_id.smul continuous_const))
  filter_upwards [hline.continuousAt.eventually (hline₀.symm ▸ hU.mem_nhds hbase)] with s hs
  simpa only [line, Prod.fst, Prod.snd, zero_smul, add_zero, zero_add, d,
    nativeAuxiliaryIncrement_test] using hpair (line s) hs w hw

/-- The original stationary equation on a smooth affine free ray has a
locally unique C⁴ order-six auxiliary increment. The zero equation
uses every physical compact auxiliary test on the completed ball. -/
theorem continuation_entrance_weak_stationary_germ
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    (v : Amp) (hv : SmoothEnergy v) :
    ∃ Z : ℝ → AuxiliarySlot → ScalarCompletion 6, Z 0 = 0 ∧ ContDiffAt ℝ 4 Z 0 ∧
      (∀ᶠ z in 𝓝 (0 : StrongRayParameter),
        (∀ w, QG.ScalarModel.variation w →
          weakVariation units (A.y t + z.1 • v) (strongRayAuxiliary (A.a t) z) w = 0) ↔
        Z z.1 = z.2) := by
  obtain ⟨r,hr,F,hF,hF₀,hpair,hweak⟩ := continuationCentre_strongResidual_all A t v hv 4
  have hmem : (0 : StrongRayParameter) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  obtain ⟨Z,hZ₀,hZ,_hz,hzUnique⟩ :=
    continuation_entrance_implicit_of_compact_pairing A t hC v Metric.isOpen_ball hmem F hF hF₀ hpair
  refine ⟨Z,hZ₀,hZ,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : StrongRayParameter) hr, hzUnique] with z hz hzu
  exact (hweak z hz).symm.trans hzu

end QG.Scalar.Geometry.Dirichlet
