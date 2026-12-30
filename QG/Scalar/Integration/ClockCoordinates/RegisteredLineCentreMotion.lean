import QG.Scalar.Integration.ClockCoordinates.RegisteredLineCentreSpace
import Mathlib.MeasureTheory.Function.Holder

/-! Covariance of the spatial centre-momentum cut under the physical fibre actions. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Witness QG.Boson
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open QG.Scalar.Microscopic.ClockFibreL2 (hilbertProductFubini hilbertProductFubini_ae)
open QG.Scalar.Microscopic.ReleasedClockResolution
  (CentreL2 centreMomentum centreMomentum_ae productCentreMomentum productCentreMomentum_sections)
open private momentumScale momentumScale_ne momentumNormalization
  from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis

set_option autoImplicit false

local instance centreMotionMeasurableSpace : MeasurableSpace completedHilbert.E := borel _
local instance centreMotionBorelSpace : BorelSpace completedHilbert.E := ⟨rfl⟩

local notation "vol" => (volume : Measure Space3)
local notation "L2" => CentreL2 completedHilbert
local notation "Carrier" => completedHilbert.E

private theorem position_preserving (B : Space3 ≃ₗᵢ[ℝ] Space3) (Y : Space3) :
    MeasurePreserving (fun x => B x - Y) vol vol :=
  (measurePreserving_sub_right vol Y).comp B.measurePreserving

private def fibreAction (U : Unitary completedHilbert completedHilbert)
    {f : Space3 → Space3} (hf : MeasurePreserving f vol vol) : L2 →L[ℂ] L2 :=
  (U.toLinearIsometry.toContinuousLinearMap.compLpL 2 vol) ∘L
    (Lp.compMeasurePreservingₗᵢ ℂ f hf).toContinuousLinearMap

private theorem fibreAction_ae (U : Unitary completedHilbert completedHilbert)
    {f : Space3 → Space3} (hf : MeasurePreserving f vol vol) (u : L2) :
    fibreAction U hf u =ᵐ[vol] fun x => U (u (f x)) := by
  let v := Lp.compMeasurePreserving f hf u
  filter_upwards [U.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL v,
    Lp.coeFn_compMeasurePreserving u hf] with x hU hf'
  change fibreAction U hf u x = U (v x) at hU
  change v x = u (f x) at hf'
  rw [hU, hf']

private def translationCharacter (B : Space3 ≃ₗᵢ[ℝ] Space3) (Y p : Space3) : ℂ :=
  (Real.fourierChar ⟪-Y, B p⟫_ℝ : ℂ)

private theorem translationCharacter_memLp (B : Space3 ≃ₗᵢ[ℝ] Space3) (Y : Space3) :
    MemLp (translationCharacter B Y) ∞ vol := by
  have h : Continuous (translationCharacter B Y) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_const.inner B.continuous))
  exact memLp_top_of_bound h.aestronglyMeasurable 1
    (ae_of_all _ fun p => (Circle.norm_coe (Real.fourierChar ⟪-Y, B p⟫_ℝ)).le)

private def modulation (B : Space3 ≃ₗᵢ[ℝ] Space3) (Y : Space3) : L2 →L[ℂ] L2 :=
  (lsmul ℂ ℂ (E := Carrier)).holderL vol ∞ 2 2
    ((translationCharacter_memLp B Y).toLp (translationCharacter B Y))

private theorem modulation_ae (B : Space3 ≃ₗᵢ[ℝ] Space3) (Y : Space3) (u : L2) :
    modulation B Y u =ᵐ[vol] fun p => translationCharacter B Y p • u p := by
  let h := translationCharacter_memLp B Y
  filter_upwards [(lsmul ℂ ℂ (E := Carrier)).coeFn_holder (r := 2) (h.toLp _) u,
    h.coeFn_toLp] with p hp hphase
  change modulation B Y u p = (h.toLp _) p • u p at hp
  rw [hp, hphase]

private theorem fourier_comp_unitary (U : Unitary completedHilbert completedHilbert)
    {f : Space3 → Carrier} (hf : Integrable f) (p : Space3) :
    (𝓕 (fun x => U (f x))) p = U ((𝓕 f) p) := by
  let A := U.toLinearIsometry.toContinuousLinearMap
  let m (x : Space3) := Complex.exp (↑(-2 * Real.pi * ⟪x, p⟫_ℝ) * Complex.I)
  have hm : Continuous m := by
    dsimp [m]
    fun_prop
  have hI : Integrable (fun x => m x • f x) := hf.bdd_smul 1 hm.aestronglyMeasurable
    (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [Real.fourier_eq', Real.fourier_eq']
  change (∫ x, m x • A (f x)) = A (∫ x, m x • f x)
  simpa only [map_smul] using A.integral_comp_comm hI

private theorem fourier_position (U : Unitary completedHilbert completedHilbert)
    (B : Space3 ≃ₗᵢ[ℝ] Space3) (Y : Space3) {f : Space3 → Carrier}
    (hf : Integrable f) (p : Space3) :
    (𝓕 (fun x => U (f (B x - Y)))) p =
      translationCharacter B Y p • U ((𝓕 f) (B p)) := by
  have hInt : Integrable (fun x => f (B x - Y)) :=
    (position_preserving B Y).integrable_comp_of_integrable hf
  rw [fourier_comp_unitary U hInt]
  have hB : (𝓕 (fun x => f (B x - Y))) p = (𝓕 (fun x => f (x - Y))) (B p) :=
    Real.fourier_comp_linearIsometry B (fun x => f (x - Y)) p
  have hY : (𝓕 (fun x => f (x - Y))) (B p) =
      translationCharacter B Y p • (𝓕 f) (B p) := by
    change VectorFourier.fourierIntegral Real.fourierChar vol (innerₗ Space3)
      (fun x => f (x - Y)) (B p) =
      (Real.fourierChar ((innerₗ Space3) (-Y) (B p)) : ℂ) •
        VectorFourier.fourierIntegral Real.fourierChar vol (innerₗ Space3) f (B p)
    simpa only [Function.comp_def, ← sub_eq_add_neg, Circle.smul_def] using
      congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
        vol (innerₗ Space3) f (-Y)) (B p)
  rw [hB, hY, map_smul]

private def movedTest (U : Unitary completedHilbert completedHilbert)
    (B : Space3 ≃ₗᵢ[ℝ] Space3) (Y : Space3) (f : 𝓢(Space3, Carrier)) : 𝓢(Space3, Carrier) :=
  SchwartzMap.postcompCLM U.toLinearIsometry.toContinuousLinearMap
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ B.toContinuousLinearEquiv
      (SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun x => x - Y)
        (Function.HasTemperateGrowth.id.sub (Function.HasTemperateGrowth.const Y))
        (by simpa only [sub_eq_add_neg] using (isometry_add_right (-Y)).antilipschitzWith) f))

private theorem fibreAction_toLp (U : Unitary completedHilbert completedHilbert)
    (B : Space3 ≃ₗᵢ[ℝ] Space3) (Y : Space3) (f : 𝓢(Space3, Carrier)) :
    fibreAction U (position_preserving B Y) (f.toLp 2 vol) = (movedTest U B Y f).toLp 2 vol := by
  apply Lp.ext
  filter_upwards [fibreAction_ae U (position_preserving B Y) (f.toLp 2 vol),
    (position_preserving B Y).quasiMeasurePreserving.ae_eq_comp (f.coeFn_toLp 2 vol),
    (movedTest U B Y f).coeFn_toLp 2 vol] with p h₁ h₂ h₃
  change f.toLp 2 vol (B p - Y) = f (B p - Y) at h₂
  rw [h₁, h₂, h₃]
  rfl

private theorem fourier_fibreAction (U : Unitary completedHilbert completedHilbert)
    (B : Space3 ≃ₗᵢ[ℝ] Space3) (Y : Space3) (u : L2) :
    (𝓕 (fibreAction U (position_preserving B Y) u) : L2) =
      modulation B Y (fibreAction U B.measurePreserving (𝓕 u)) := by
  let F := Lp.fourierTransformₗᵢ Space3 Carrier
  let P := fibreAction U (position_preserving B Y)
  let Q := fibreAction U B.measurePreserving
  apply (SchwartzMap.denseRange_toLpCLM (E := Space3) (F := Carrier) (μ := vol)
    (p := 2) ENNReal.ofNat_ne_top).induction_on
      (p := fun v => F (P v) = modulation B Y (Q (F v))) u
  · exact isClosed_eq (F.continuous.comp P.continuous)
      ((modulation B Y).continuous.comp (Q.continuous.comp F.continuous))
  intro f
  change (𝓕 (P (f.toLp 2 vol)) : L2) = modulation B Y (Q (𝓕 (f.toLp 2 vol)))
  rw [show P (f.toLp 2 vol) = (movedTest U B Y f).toLp 2 vol from fibreAction_toLp U B Y f,
    SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  let h := (𝓕 f).toLp 2 vol
  apply Lp.ext
  filter_upwards [(𝓕 (movedTest U B Y f)).coeFn_toLp 2 vol,
    modulation_ae B Y (Q h), fibreAction_ae U B.measurePreserving h,
    B.measurePreserving.quasiMeasurePreserving.ae_eq_comp ((𝓕 f).coeFn_toLp 2 vol)]
    with p h₁ h₂ h₃ h₄
  change h (B p) = (𝓕 f) (B p) at h₄
  rw [h₁, h₂, h₃, h₄, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact fourier_position U B Y f.integrable p

private theorem centreMomentum_motion (U : Unitary completedHilbert completedHilbert)
    (B : Space3 ≃ₗᵢ[ℝ] Space3) (Y : Space3) (u v : L2)
    (hv : v =ᵐ[vol] fun x => U (u (B x - Y))) :
    centreMomentum v =ᵐ[vol] fun p =>
      translationCharacter B Y (momentumScale • p) • U (centreMomentum u (B p)) := by
  have hv' : v = fibreAction U (position_preserving B Y) u :=
    Lp.ext (hv.trans (fibreAction_ae U (position_preserving B Y) u).symm)
  have hFourier : (↑(𝓕 v : L2) : Space3 → Carrier) =ᵐ[vol] fun p =>
      translationCharacter B Y p • U ((𝓕 u : L2) (B p)) := by
    rw [hv', fourier_fibreAction]
    filter_upwards [modulation_ae B Y (fibreAction U B.measurePreserving (𝓕 u)),
      fibreAction_ae U B.measurePreserving (𝓕 u)] with p h₁ h₂
    rw [h₁, h₂]
  filter_upwards [centreMomentum_ae v,
    (Measure.quasiMeasurePreserving_smul vol momentumScale_ne).ae_eq_comp hFourier,
    B.measurePreserving.quasiMeasurePreserving.ae_eq_comp (centreMomentum_ae u)] with p h₁ h₂ h₃
  change (𝓕 v : L2) (momentumScale • p) =
    translationCharacter B Y (momentumScale • p) • U ((𝓕 u : L2) (B (momentumScale • p))) at h₂
  change centreMomentum u (B p) = momentumNormalization • (𝓕 u : L2) (momentumScale • B p) at h₃
  rw [h₁, h₂, h₃, B.map_smul, LinearMapClass.map_smul_of_tower U, smul_comm momentumNormalization]

variable (μ : Measure Front.Fine)

local notation "spatial" => (μ.prod (volume : Measure Space3))
local notation "V" => Lp Carrier 2 spatial

/-- Affine centre motion preserves the spatial momentum cut, with the
same isometry acting on the Fourier momentum. -/
theorem spatialMomentum_motion {T : Front.Fine → Front.Fine}
    (hT : MeasurePreserving T μ μ) (hTag : ∀ q, (T q).1.1 = q.1.1)
    (U : Unitary completedHilbert completedHilbert)
    (B : Space3 ≃ₗᵢ[ℝ] Space3) (Y : Space3) (j : ℕ) {v w : V}
    (hw : ∀ᵐ q ∂spatial, w q = U (v (T q.1, B q.2 - Y)))
    (hv : spatialMomentum μ j v) : spatialMomentum μ j w := by
  let M := productCentreMomentum (H := completedHilbert) v
  let N := productCentreMomentum (H := completedHilbert) w
  have hSupport := hT.quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod hv)
  have hread := Measure.ae_ae_of_ae_prod hw
  have hlabel := hT.quasiMeasurePreserving.ae (hilbertProductFubini_ae v)
  have hcentre := hT.quasiMeasurePreserving.ae (productCentreMomentum_sections v)
  let event : Set (Front.Fine × Space3) :=
    {q | q.1.1.1 = j ∧ ‖q.2‖ ≤ (r j) / 50}
  have hevent : MeasurableSet event :=
    (measurableSet_eq_fun (measurable_fst.comp (measurable_fst.comp measurable_fst))
      measurable_const).inter
      (measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const)
  have hnonzero : MeasurableSet {q : Front.Fine × Space3 | N q ≠ 0} :=
    (measurableSet_eq_fun (Lp.stronglyMeasurable N).measurable measurable_const).compl
  change ∀ᵐ q ∂spatial, N q ≠ 0 → q ∈ event
  refine (Measure.ae_prod_iff_ae_ae (hnonzero.imp hevent)).mpr ?_
  filter_upwards [hSupport, hread, hlabel, hcentre, hilbertProductFubini_ae w,
    productCentreMomentum_sections w] with q hsup hpos hvq hM hwq hN
  have hFibre : hilbertProductFubini w q =ᵐ[vol] fun x =>
      U (hilbertProductFubini v (T q) (B x - Y)) := by
    filter_upwards [hwq, hpos, (position_preserving B Y).quasiMeasurePreserving.ae_eq_comp hvq]
      with x hx hy hz
    exact hx.trans (hy.trans (congrArg U hz.symm))
  have hMove := centreMomentum_motion U B Y _ _ hFibre
  filter_upwards [hN, hMove, B.measurePreserving.quasiMeasurePreserving.ae_eq_comp hM,
    B.measurePreserving.quasiMeasurePreserving.ae hsup]
    with p h₁ h₂ h₃ h₄ hn
  have hne : M (T q, B p) ≠ 0 := by
    intro hz
    apply hn
    change M (T q, B p) = centreMomentum (hilbertProductFubini v (T q)) (B p) at h₃
    rw [h₁, h₂, ← h₃, hz, map_zero, smul_zero]
  obtain ⟨hd, hr⟩ := h₄ hne
  exact ⟨(hTag q).symm.trans hd, (B.norm_map p) ▸ hr⟩

/-- A spatial motion with the given almost everywhere formula maps each
dyadic spatial submodule to itself. -/
theorem spatialSpace_mapsTo {T : Front.Fine → Front.Fine}
    (hT : MeasurePreserving T μ μ) (hTag : ∀ q, (T q).1.1 = q.1.1)
    (U : Unitary completedHilbert completedHilbert)
    (B : Space3 ≃ₗᵢ[ℝ] Space3) (Y : Space3) (j : ℕ) {G : V → V}
    (hG : ∀ v : V, ∀ᵐ q ∂spatial, G v q = U (v (T q.1, B q.2 - Y))) :
    Set.MapsTo G (spatialSpace μ j) (spatialSpace μ j) := by
  intro v hv
  exact (mem_spatialSpace μ j _).mpr
    (spatialMomentum_motion μ hT hTag U B Y j (hG v) ((mem_spatialSpace μ j v).mp hv))

end QG.Scalar.Integration.RegisteredClockBlocks
