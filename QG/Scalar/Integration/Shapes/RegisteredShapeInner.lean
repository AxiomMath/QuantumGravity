import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonSlotGram
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonOccupationScreen

/-! The Gram of physical columns on an arbitrary pre-registration polygon chart. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Shape41 Order)
open QG.Canonical.BH.IdleLaw (polygonMeasure)
open QG.Canonical.PolygonView
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic.PhysicalPolygonRead (jacobianWeight)
open QG.Scalar.Microscopic.PhysicalPolygonEmbedding (OrderedCarrier polygonCoefficient rowProduct)
open QG.Scalar.Microscopic.PhysicalPolygonJointWave (selectedRealized polygonCoefficient_aemeasurable)
open QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen (Admitted hTag)
open QG.Scalar.Microscopic.PhysicalPolygonPackedColumn (total)
open QG.Scalar.Microscopic.PhysicalPolygonPackedNorm (branchSet)
open QG.Scalar.Microscopic.PhysicalPolygonLinearity (total_add total_smul)
open private fockSections from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding
open private rawBranch rawBranch_add rawBranch_smul symmetricCarrier_congr
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonLinearity
open private mergeArms mergeArms_arm mergeArms_branchSet mergedCoefficient rawBranch_congr
  orderedCarrier_ae orderedCarrier_add orderedCarrier_smul shifted_congr norm_sq_of_total
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonSlotGram

set_option autoImplicit false

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

/-- The Hilbert space of square-integrable coefficients on the chart base. -/
abbrev coefficientHilbert {c : Constants} (x : Realized c) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] : Hilbert := by
  let : SigmaFinite (polygonMeasure μ) := by unfold polygonMeasure; infer_instance
  let : MeasurableSpace.CountablyGenerated Mat3 := by
    change MeasurableSpace.CountablyGenerated (Axis → Axis → ℝ)
    infer_instance
  let : IsSeparable (polygonMeasure μ) := isSeparable_of_sigmaFinite _
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology (Lp x.H.E 2 (polygonMeasure μ)) :=
    Lp.SecondCountableTopology (E := x.H.E)
  exact ⟨Lp x.H.E 2 (polygonMeasure μ)⟩

/-- Read the chosen `Lp` representative at each base point. -/
abbrev sectionOf {c : Constants} (x : Realized c) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] : (coefficientHilbert x μ).E → QG.Scalar.Microscopic.PhysicalPolygonRead.Base → x.H.E :=
  fun u => ⇑u

/-- The ordered coefficients and physical sectors of one placed column. -/
structure Column {c : Constants} (x : Realized c) {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3}
    {shape : Shape41 → Order} [IsProbabilityMeasure μ] (A : Chart s μ shape) (z : Slot)
    (U : Lp x.H.E 2 (polygonMeasure μ)) (v : x.H.E) : Prop where
  wave : ∀ N, x.F.wave N v =ᵐ[volume] total A (selectedRealized x) z (sectionOf x μ) N U
  ordered : ∀ odd n, OrderedCarrier (Admitted A c odd n)
    (rawBranch A (selectedRealized x) z (sectionOf x μ) odd n U)
  source : ∀ᵐ q ∂polygonMeasure μ, U q ≠ 0 →
    A.armAt q.2.2.2 = arm z ∧ A.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2
  branchMeasurable : ∀ odd, MeasurableSet (branchSet A z odd)
  norm : ‖v‖ = ‖U‖

section Gram

variable {c : Constants} (x : Realized c) {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3}
    {shape : Shape41 → Order} [IsProbabilityMeasure μ] (A : Chart s μ shape)
    (hJ : ∀ odd, AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
    (hPole : ∀ odd j, AEMeasurable (fun a : Row => A.pole a.shape j)
      ((rows μ odd).restrict (A.domain odd)))

local notation "V" => sectionOf x μ

omit [IsProbabilityMeasure μ] in
private theorem coefficient_norm_sq (u : Lp x.H.E 2 (polygonMeasure μ)) :
    ‖u‖ ^ 2 = ∫ a, ‖u a‖ ^ 2 ∂polygonMeasure μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    integral_complex_ofReal, RCLike.re_to_complex, Complex.ofReal_re]

set_option maxHeartbeats 800000 in
include hJ in
private theorem column_merge {z z' a : Slot} (ha : arm a = arm z ∨ arm a = arm z')
    {U : Lp x.H.E 2 (polygonMeasure μ)} {u : x.H.E} (C : Column x A a U u) :
    (∀ odd n, OrderedCarrier (Admitted A c odd n)
      (rawBranch (mergeArms A z z') (selectedRealized x) z V odd n U)) ∧
    (∀ N, x.F.wave N u =ᵐ[volume] total (mergeArms A z z') (selectedRealized x) z V N U) := by
  have hraw odd n : rawBranch (mergeArms A z z') (selectedRealized x) z V odd n U =ᵐ[volume]
      rawBranch A (selectedRealized x) a V odd n U := by
    exact rawBranch_congr A c odd n (hJ odd)
      (mergedCoefficient (x := x) A z z' a ha (V U)
        (C.source.mono fun _ h hn => (h hn).1) odd n)
  refine ⟨fun odd n => orderedCarrier_ae (C.ordered odd n) (hraw odd n).symm, ?_⟩
  intro N
  exact (C.wave N).trans
    ((shifted_congr (fun n => (symmetricCarrier_congr (hraw false n)).symm) N).add
      (shifted_congr (fun n => (symmetricCarrier_congr (hraw true n)).symm) N))

set_option maxHeartbeats 1600000 in
include hJ hPole in
private theorem column_norm_combo {z z' : Slot} {p q : Lp x.H.E 2 (polygonMeasure μ)} {u v : x.H.E}
    (L : Column x A z p u) (R : Column x A z' q v) (b : ℂ) :
    ‖u + b • v‖ ^ 2 = ‖p + b • q‖ ^ 2 := by
  let merged := mergeArms A z z'
  obtain ⟨hLeft, hWaveLeft⟩ := column_merge x A hJ (z := z) (z' := z') (Or.inl rfl) L
  obtain ⟨hRight, hWaveRight⟩ := column_merge x A hJ (z := z) (z' := z') (Or.inr rfl) R
  have hSet odd := mergeArms_branchSet A z z' odd (L.branchMeasurable odd) (R.branchMeasurable odd)
  have hRows odd n k σ : AEMeasurable
      (polygonCoefficient merged c odd n (x := selectedRealized x) z (V k) σ)
      (rowProduct merged odd n) :=
    polygonCoefficient_aemeasurable merged x z (Lp.memLp k) odd (hPole odd) (hSet odd) n σ
  have hAdd := Lp.coeFn_add p (b • q)
  have hSmul := Lp.coeFn_smul b q
  have hSource : ∀ᵐ y ∂polygonMeasure μ, V (p + b • q) y ≠ 0 →
      merged.armAt y.2.2.2 = arm z ∧ merged.hasScalarFiber y.1 y.2.1 y.2.2.1 y.2.2.2 := by
    filter_upwards [L.source, R.source, hAdd, hSmul] with y hL hR hy hz hne
    have hcomb : p y + b • q y ≠ 0 := by
      change (p + b • q) y ≠ 0 at hne
      rw [hy, Pi.add_apply, hz, Pi.smul_apply] at hne
      exact hne
    by_cases h0 : p y = 0
    · have hq : q y ≠ 0 := fun he => hcomb (by simp [h0, he])
      exact ⟨(mergeArms_arm A z z' y.2.2.2).mpr (Or.inr (hR hq).1), (hR hq).2⟩
    · exact ⟨(mergeArms_arm A z z' y.2.2.2).mpr (Or.inl (hL h0).1), (hL h0).2⟩
  have hOrdered odd n : OrderedCarrier (Admitted A c odd n)
      (rawBranch merged (selectedRealized x) z V odd n (p + b • q)) := by
    have ha := rawBranch_add merged (selectedRealized x) z V hRows hJ odd n p (b • q) hAdd
    have hs := rawBranch_smul merged (selectedRealized x) z V hRows hJ odd n b q hSmul
    exact orderedCarrier_ae (orderedCarrier_add (hLeft odd n) (orderedCarrier_smul (hRight odd n) b))
      (ha.trans (EventuallyEq.rfl.add hs)).symm
  have hWave N : x.F.wave N (u + b • v) =ᵐ[volume]
      total merged (selectedRealized x) z V N (p + b • q) := by
    have ha := total_add merged (selectedRealized x) z V hRows hJ hAdd N
    have hs := total_smul merged (selectedRealized x) z V hRows hJ hSmul N
    exact ((fockSections x).wave_add N _ _).trans
      ((hWaveLeft N).add (((fockSections x).wave_smul N b _).trans ((hWaveRight N).const_smul b))) |>.trans
      (ha.trans (EventuallyEq.rfl.add hs)).symm
  exact norm_sq_of_total merged z V (p + b • q) _ (Admitted A c) hOrdered
    (fun odd n _ _ => hTag A c odd n) hJ
    (fun odd n σ => hRows odd n (p + b • q) σ) hSource hSet (Lp.memLp _)
    (coefficient_norm_sq x (p + b • q)).symm hWave

include hJ hPole in
/-- The inner product of two placed columns equals their coefficient inner product. -/
theorem column_inner {z z' : Slot} {p q : Lp x.H.E 2 (polygonMeasure μ)} {u v : x.H.E}
    (L : Column x A z p u) (R : Column x A z' q v) : ⟪u,v⟫_ℂ = ⟪p,q⟫_ℂ := by
  have hL := L.norm
  have hR := R.norm
  apply Complex.ext
  · have h := column_norm_combo x A hJ hPole L R 1
    simp only [one_smul, norm_add_sq (𝕜 := ℂ), hL, hR] at h
    change _ + 2 * (⟪u,v⟫_ℂ).re + _ = _ + 2 * (⟪p,q⟫_ℂ).re + _ at h
    linarith only [h]
  · have h := column_norm_combo x A hJ hPole L R Complex.I
    simp only [norm_add_sq (𝕜 := ℂ), hL, hR, inner_smul_right, norm_smul, Complex.norm_I, one_mul] at h
    change _ + 2 * (Complex.I * ⟪u,v⟫_ℂ).re + _ =
      _ + 2 * (Complex.I * ⟪p,q⟫_ℂ).re + _ at h
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h
    linarith only [h]

end Gram

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
