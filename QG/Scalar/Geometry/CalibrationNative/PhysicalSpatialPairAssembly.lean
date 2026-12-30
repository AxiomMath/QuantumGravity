import QG.Scalar.Geometry.CalibrationNative.PhysicalSpatialPairGraph
import QG.Scalar.Geometry.CalibrationNative.PhysicalFractionDisplacedLegGraph

/-! The exact displaced pair as two recentered analysis maps around a
bounded spatial L² action of its shifted coherent middle. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry.PhysicalSpatialPairAssembly
open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Scalar.Fields
open NativeAntiWickCoherent NativeCountPair NativeTranslatedPairFit
open PhysicalNumberOrbitGraph PhysicalTranslatedMiddle PhysicalAntiWickDisplacement PhysicalSpatialPairGraph
open private countUnitary_continuous_apply from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage
open private physical_displacement_neg from QG.Scalar.Geometry.CalibrationNative.PhysicalFractionDisplacedLegGraph

variable {H : Hilbert} {hbar : ℝ}

private theorem translated_displacement_cont (F : Fock H hbar) (hhbar : 0 < hbar)
    {f : Amp} (hf : Amplitude f) (v : H.E) :
    Continuous fun y : Space3 => F.D (DS.translate y f) v := by
  let S := NativeAntiWickOperator.sectors F
  let U := spatialTranslation S hbar
  have hCancel (y : Space3) : U y (U (-y) v) = v := by
    change translations (S.fock hbar).charge hbar (0, y)
      (translations (S.fock hbar).charge hbar (0, -y) v) = v
    rw [translations_add, show ((0, y) + (0, -y) : Four) = 0 by simp, translations_zero]
  have hEq (y : Space3) : F.D (DS.translate y f) v = U y (F.D f (U (-y) v)) := by
    have h := spatial_displacement F hhbar hf y (U (-y) v)
    change U y (F.D f (U (-y) v)) = F.D (DS.translate y f) (U y (U (-y) v)) at h
    rw [hCancel] at h
    exact h.symm
  simp_rw [hEq]
  exact countUnitary_continuous_apply (spatialTranslation_cont S hbar)
    ((F.D f).continuous.comp ((spatialTranslation_cont S hbar v).comp continuous_neg))

private theorem translated_displacement_inv_cont (F : Fock H hbar) (hhbar : 0 < hbar)
    {f : Amp} (hf : Amplitude f) (v : H.E) :
    Continuous fun y : Space3 => (F.D (DS.translate y f)).symm v := by
  have hEq (y : Space3) : (F.D (DS.translate y f)).symm v = F.D (DS.translate y (-f)) v := by
    rw [physical_displacement_neg F (NativePairCoherent.translate_valid y hf)]
    congr 2
    funext k q
    simp [DS.translate]
  simp_rw [hEq]
  exact translated_displacement_cont F hhbar (amplitude_neg hf) v

/-- The recentered analysis operator on the original spatial L² space. -/
def displacedAnalysis (F : Fock H hbar) (f : Amp) (A : H.E →L[ℂ] SpatialL2 H) :
    H.E →L[ℂ] SpatialL2 H :=
  let S := NativeAntiWickOperator.sectors F
  let U := transportSpatial (spatialTranslation S hbar) (spatialTranslation_cont S hbar)
  U.toContinuousLinearMap.comp ((unitaryOp (F.D f).symm).compLpL 2 volume |>.comp
    (A.comp (unitaryOp (F.D f))))

theorem displacedAnalysis_ae (F : Fock H hbar) (f : Amp) (A : H.E →L[ℂ] SpatialL2 H)
    (v : H.E) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar
    displacedAnalysis F f A v =ᵐ[volume] fun y => U y ((F.D f).symm (A (F.D f v) y)) := by
  intro S U
  let D := unitaryOp (F.D f).symm
  let x := A (F.D f v)
  let y := D.compLpL 2 volume x
  filter_upwards [transportSpatial_ae U (spatialTranslation_cont S hbar) y, D.coeFn_compLpL x]
    with p hp hD
  change transportSpatial U (spatialTranslation_cont S hbar) y p = _
  rw [hp, hD]
  rfl

theorem displacedAnalysis_norm_le (F : Fock H hbar) (f : Amp) (A : H.E →L[ℂ] SpatialL2 H) :
    ‖displacedAnalysis F f A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
  have hLp : ‖displacedAnalysis F f A v‖ ≤ 1 * ‖A (F.D f v)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [displacedAnalysis_ae F f A v] with y hy
    rw [hy, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, one_mul]
  rw [one_mul] at hLp
  exact hLp.trans ((A.le_opNorm (F.D f v)).trans_eq (by rw [LinearIsometryEquiv.norm_map]))

/-- Multiplication by the recentered coherent middle, defined on spatial
L² by the original middle and two pointwise unitary transports. -/
def displacedSpatialMiddle (F : Fock H hbar) (hhbar : 0 < hbar) {f : Amp} (hf : Amplitude f)
    (M : Op H) : SpatialL2 H →L[ℂ] SpatialL2 H :=
  let D (y : Space3) := F.D (DS.translate y f)
  let T := transportSpatial D (translated_displacement_cont F hhbar hf)
  let T' := transportSpatial (fun y => (D y).symm) (translated_displacement_inv_cont F hhbar hf)
  T'.toContinuousLinearMap.comp ((M.compLpL 2 volume).comp T.toContinuousLinearMap)

theorem displacedSpatialMiddle_ae (F : Fock H hbar) (hhbar : 0 < hbar) {f : Amp} (hf : Amplitude f)
    (M : Op H) (u : SpatialL2 H) :
    displacedSpatialMiddle F hhbar hf M u =ᵐ[volume] fun y =>
      conjugate (F.D (DS.translate y f)).symm M (u y) := by
  let D (y : Space3) := F.D (DS.translate y f)
  let T := transportSpatial D (translated_displacement_cont F hhbar hf)
  let w := M.compLpL 2 volume (T u)
  filter_upwards [transportSpatial_ae (fun y => (D y).symm)
      (translated_displacement_inv_cont F hhbar hf) w,
    M.coeFn_compLpL (T u), transportSpatial_ae D (translated_displacement_cont F hhbar hf) u]
    with y hy hM hD
  change transportSpatial (fun y => (D y).symm) (translated_displacement_inv_cont F hhbar hf) w y = _
  rw [hy, hM, hD]
  rfl

theorem displacedSpatialMiddle_norm_le (F : Fock H hbar) (hhbar : 0 < hbar) {f : Amp}
    (hf : Amplitude f) (M : Op H) : ‖displacedSpatialMiddle F hhbar hf M‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [displacedSpatialMiddle_ae F hhbar hf M u] with y hy
  let V := F.D (DS.translate y f)
  rw [hy]
  change ‖V.symm (M (V (u y)))‖ ≤ ‖M‖ * ‖u y‖
  rw [LinearIsometryEquiv.norm_map, ← V.norm_map (u y)]
  exact M.le_opNorm (V (u y))

/-- The operator acting on each fibre is exactly the coherent operator
whose symbol has the translated mesh centre. -/
theorem displacedSpatialCoherentMiddle_ae (F : Fock H hbar) (hhbar : 0 < hbar) {f : Amp}
    (hf : Amplitude f) (P : DS.Modes) {B : MeshSpace P → ℝ} (hB : Continuous B)
    (hK : HasCompactSupport B)
    (hShift : ∀ y, HasCompactSupport (fun z => B (z + label P (DS.translate y f)))) (u : SpatialL2 H) :
    let T := (NativeAntiWickOperator.sectors F).fock 1
    let M := NativeAntiWickOperator.operator T P B hB hK
    displacedSpatialMiddle F hhbar hf M u =ᵐ[volume] fun y =>
      NativeAntiWickOperator.operator T P (fun z => B (z + label P (DS.translate y f)))
        (hB.comp (continuous_id.add continuous_const)) (hShift y) (u y) := by
  intro T M
  filter_upwards [displacedSpatialMiddle_ae F hhbar hf M u] with y hy
  rw [hy, coherent_operator_displacement F P (NativePairCoherent.translate_valid y hf) hB hK (hShift y)]

/-- The conjugated pair is the adjoint recentered analysis, the bounded
spatial middle and the forward recentered analysis. For a coherent
middle the spatial operator acts by the exact shifted symbols. -/
theorem displacedPairOperator_eq (F : Fock H hbar) (hhbar : 0 < hbar) {f : Amp}
    (hf : Amplitude f) (M : Op H)
    {ι : Type*} [Fintype ι] (A : RegularCutPairAnalysis H ι) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar
    let M' := displacedSpatialMiddle F hhbar hf M
    let A' i k := displacedAnalysis F f (A i k)
    conjugate (F.D f).symm (fractionPairOperator M U (spatialTranslation_cont S hbar) A) =
      ∑ i, ∑ k, (A' i k).adjoint.comp (M'.comp (A' i k)) := by
  intro S U M' A'
  ext v : 1
  apply ext_inner_left ℂ
  intro u
  let D := F.D f
  let Z := fractionPairOperator M U (spatialTranslation_cont S hbar) A
  change ⟪u, D.symm (Z (D v))⟫_ℂ =
    ⟪u, ((∑ i, ∑ k, (A' i k).adjoint.comp (M'.comp (A' i k))) : Op H) v⟫_ℂ
  rw [← D.inner_map_map u (D.symm (Z (D v))), D.apply_symm_apply]
  change ⟪D u, fractionPairOperator M U (spatialTranslation_cont S hbar) A (D v)⟫_ℂ = _
  rw [fractionPairOperator_entry]
  simp only [sum_apply, inner_sum,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  let X := A' i k u
  let Y := A' i k v
  apply integral_congr_ae
  filter_upwards [displacedAnalysis_ae F f (A i k) u, displacedAnalysis_ae F f (A i k) v,
    displacedSpatialMiddle_ae F hhbar hf M Y] with y hu hv hM
  change _ = ⟪X y, (M' Y) y⟫_ℂ
  rw [hM]
  let V := F.D (DS.translate y f)
  change _ = ⟪X y, V.symm (M (V (Y y)))⟫_ℂ
  rw [show X y = _ from hu, show Y y = _ from hv]
  have hMove (q : H.E) : U y q = V (U y (D.symm q)) := by
    have h := spatial_displacement F hhbar hf y (D.symm q)
    change U y (D (D.symm q)) = V (U y (D.symm q)) at h
    rwa [D.apply_symm_apply] at h
  rw [hMove (A i k (D u) y), hMove (A i k (D v) y)]
  rw [← V.inner_map_map _ (V.symm (M (V (U y (D.symm (A i k (D v) y)))))), V.apply_symm_apply]

set_option maxHeartbeats 600000 in
/-- The exact pair inherits a graph price from the two displaced
removal estimates and the common pointwise graph price of its shifted
middle. The loss is the sum of the two leg losses. -/
theorem displacedPair_graph_of_legs (F : Fock H hbar) (hhbar : 0 < hbar) {f : Amp}
    (hf : Amplitude f) (M : Op H)
    {ι : Type*} [Fintype ι] (A : RegularCutPairAnalysis H ι) (m leftLoss rightLoss : ℕ)
    (leftPrice rightPrice : ι → ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hRight : ∀ i k v D, F.number.graphBound (m + leftLoss + rightLoss : ℕ) v D →
      spatialGraphBound F (m + leftLoss) (displacedAnalysis F f (A i k) v) (rightPrice i k * D))
    (hLeft : ∀ i k u D, spatialGraphBound F (m + leftLoss) u D →
      F.number.graphBound m ((displacedAnalysis F f (A i k)).adjoint u) (leftPrice i k * D))
    (hMid : ∀ (y : Space3) v w, Graph (F.number.power (m + leftLoss : ℕ)) v w →
      F.number.graphBound (m + leftLoss : ℕ)
        (conjugate (F.D (DS.translate y f)).symm M v) (C * ‖w‖))
    {v : H.E} {D : ℝ} (hv : F.number.graphBound (m + leftLoss + rightLoss : ℕ) v D) :
    let S := NativeAntiWickOperator.sectors F
    let Z := fractionPairOperator M (spatialTranslation S hbar) (spatialTranslation_cont S hbar) A
    F.number.graphBound m (conjugate (F.D f).symm Z v)
      (C * (∑ i, ∑ k, leftPrice i k * rightPrice i k) * D) := by
  intro S Z
  let M' := displacedSpatialMiddle F hhbar hf M
  let A' i k := displacedAnalysis F f (A i k)
  rw [show Z = fractionPairOperator M (spatialTranslation S hbar) (spatialTranslation_cont S hbar) A from rfl,
    displacedPairOperator_eq F hhbar hf M A]
  simp only [sum_apply, ContinuousLinearMap.comp_apply]
  let x (i k : ι) := (A' i k).adjoint (M' (A' i k v))
  change F.number.graphBound m (∑ i, ∑ k, x i k) _
  have hPair (i k : ι) : F.number.graphBound m (x i k)
      (leftPrice i k * (C * (rightPrice i k * D))) := by
    have hInput := hRight i k v D hv
    have hMid' : spatialGraphBound F (m + leftLoss) (M' (A' i k v))
        (C * (rightPrice i k * D)) := by
      apply spatialGraphBound_apply F (ℓ := 0) M'
        (fun y => conjugate (F.D (DS.translate y f)).symm M)
        (displacedSpatialMiddle_ae F hhbar hf M) hC
      · simpa only [Nat.add_zero] using hMid
      · simpa only [Nat.add_zero] using hInput
    exact hLeft i k _ _ hMid'
  choose w hw hW using hPair
  refine ⟨∑ i, ∑ k, w i k, ?_, ?_⟩
  · apply graphMem.mpr
    have hMem : (∑ i, ∑ k, (x i k, w i k)) ∈ (F.number.power m).graph :=
      (F.number.power m).graph.sum_mem fun i _ =>
        (F.number.power m).graph.sum_mem fun k _ => graphMem.mp (hw i k)
    have hSum : (∑ i, ∑ k, (x i k, w i k)) = (∑ i, ∑ k, x i k, ∑ i, ∑ k, w i k) := by
      ext <;> simp only [Prod.fst_sum, Prod.snd_sum]
    rwa [hSum] at hMem
  · calc
      _ ≤ ∑ i, ∑ k, ‖w i k‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i, ∑ k, leftPrice i k * (C * (rightPrice i k * D)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hW i k
      _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring

end QG.Scalar.Geometry.PhysicalSpatialPairAssembly
