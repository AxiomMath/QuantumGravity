import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalSignedAdmissionMeasurable

/-! The bare ordered coefficient of the incident vector on the original polygon measure. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open QG.ScalarModel.BH.IdleLaw (Shape41 reserve restore)
open QG.ScalarModel.Null (Harmonics)
open QG.Canonical QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw
  (Opening Feed RecoilSpace polygonMeasure fieldContinued travelling seed)
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalOrderedCoefficientMap

open PhysicalPolygonRead (Coefficients)
open PhysicalPolygonResidualCoefficients (CoefficientIdentity)
open PhysicalPackedCoefficientSynthesis
  (jointContinuation coefficient coefficient_identity keyIntegral recoilKey recoilKey_memLp
    recoilKey_energy_le keyShape keyShape_memLp synthesis synthesis_memLp)
open QG.Scalar.Records.RotorFubini (ae_memLp_fibreSection productFubini)
open private polygon_ae_of_nested from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualSupport
open private oldEnvelope placementBound seedBound fieldContinued_le placementBound_nonneg
    seedBound_nonneg oldEnvelope_nonneg from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2
open private frameMomentum positiveMeasure reorderRecoil_preserving guarded guarded_memLp
    conj_memLp tensor_memLp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis
open private eLpNorm_two_pow from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini

set_option maxHeartbeats 1200000

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {P : Opening B s} {b : Radius} {p : Body.Calibration b}

private abbrev Joint (P : Opening B s) := Lp x.H.E 2 (P.frame.μ.prod (volume : Measure Four))

/-- The original probes determine the coefficient as a polygon L² class. -/
theorem coefficientIdentity_unique (G : Feed p P) {v : x.H.E} {z : Slot}
    {U V : Coefficients P} (hU : CoefficientIdentity G v z U)
    (hV : CoefficientIdentity G v z V) : U = V := by
  obtain ⟨S, hCount, hDense⟩ := TopologicalSpace.exists_countable_dense x.H.E
  let : Countable S := hCount.to_subtype
  let : MeasurableSpace x.H.E := borel _
  let : BorelSpace x.H.E := ⟨rfl⟩
  apply Lp.ext
  apply polygon_ae_of_nested
    (measurableSet_eq_fun (Lp.stronglyMeasurable U).measurable (Lp.stronglyMeasurable V).measurable)
  filter_upwards [hU, hV] with g hg hg'
  obtain ⟨u, hu, huv⟩ := hg
  obtain ⟨u', hu', huv'⟩ := hg'
  have he : u = u' := funext fun a => Lp.ext ((hu a).trans (hu' a).symm)
  subst u'
  have hTest (t : S) : ∀ᵐ k : Space3 ∂volume, ∀ᵐ ζ : ℝ ∂volume,
      ∀ᵐ y : Shape41 ∂volume, ⟪(t : x.H.E),U (g,k,ζ,y)⟫_ℂ = ⟪(t : x.H.E),V (g,k,ζ,y)⟫_ℂ := by
    filter_upwards [huv t, huv' t] with k hk hk'
    filter_upwards [hk, hk'] with ζ hζ hζ'
    filter_upwards [hζ, hζ'] with y hy hy'
    exact hy.trans hy'.symm
  filter_upwards [ae_all_iff.mpr hTest] with k hk
  filter_upwards [ae_all_iff.mpr hk] with ζ hζ
  filter_upwards [ae_all_iff.mpr hζ] with y hy
  exact hDense.eq_of_inner_right ℂ fun t ht => hy ⟨t, ht⟩

section Precut

variable {H : Harmonics} {g : ℝ → ℝ} {price : ℝ} {L : Finset Multiplet}

private def precutGuard (D : Precut.Data x H s g price L) :
    Precut.Space x.H →ₗ[ℂ] Precut.Space x.H where
  toFun := D.guarded
  map_add' u v := by
    apply Lp.ext
    filter_upwards [D.guarded_ae (u + v), D.guarded_ae u, D.guarded_ae v, Lp.coeFn_add u v,
      Lp.coeFn_add (D.guarded u) (D.guarded v)] with q h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅, Pi.add_apply, h₂, h₃]
    simp only [Pi.add_apply] at h₄
    rw [h₄, smul_add]
  map_smul' α u := by
    apply Lp.ext
    filter_upwards [D.guarded_ae (α • u), D.guarded_ae u, Lp.coeFn_smul α u,
      Lp.coeFn_smul α (D.guarded u)] with q h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₁, h₄, Pi.smul_apply, h₂]
    simp only [Pi.smul_apply] at h₃
    rw [h₃, smul_comm]

private def precutRetain (s : QG.ScalarModel.BH.IdleLaw.Setting) :
    Precut.Space x.H →ₗ[ℂ] Precut.Space x.H where
  toFun := Precut.retainFourier s
  map_add' u v := by
    apply Lp.ext
    filter_upwards [Precut.retainFourier_ae s (u + v), Precut.retainFourier_ae s u,
      Precut.retainFourier_ae s v, Lp.coeFn_add u v,
      Lp.coeFn_add (Precut.retainFourier s u) (Precut.retainFourier s v)] with q h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅, Pi.add_apply, h₂, h₃]
    by_cases hq : q ∈ Precut.translatingWindow s
    · simpa only [indicator_of_mem hq, Pi.add_apply] using h₄
    · simp only [indicator_of_notMem hq, add_zero]
  map_smul' α u := by
    apply Lp.ext
    filter_upwards [Precut.retainFourier_ae s (α • u), Precut.retainFourier_ae s u,
      Lp.coeFn_smul α u, Lp.coeFn_smul α (Precut.retainFourier s u)] with q h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₁, h₄, Pi.smul_apply, h₂]
    by_cases hq : q ∈ Precut.translatingWindow s
    · simpa only [indicator_of_mem hq, Pi.smul_apply] using h₃
    · simp only [indicator_of_notMem hq, smul_zero]

private def precutLinear (D : Precut.Data x H s g price L) :
    Precut.Space x.H →ₗ[ℂ] Precut.Space x.H :=
  (D.fibre.compLpₗ 2 volume).comp
    (D.fourier.symm.toLinearEquiv.toLinearMap.comp
      ((precutRetain s).comp (D.fourier.toLinearEquiv.toLinearMap.comp (precutGuard D))))

private theorem precutLinear_apply (D : Precut.Data x H s g price L) (v : Precut.Space x.H) :
    precutLinear D v = D.apply v := rfl

end Precut

private def travelColumn (G : Feed p P) (g : Mat3) (a : PartnerFrame.Signs) (z : Slot)
    (l : Option P.partnerFrame.Index) (q : Four) (j : Fin P.orient) : Op x.H :=
  let t := q.1 - QG.ScalarModel.BH.IdleLaw.opens s
  let new := P.axes.rotate g a (QG.Canonical.BH.IdleLaw.moving P G.E z t l (seed G g a j))
  (P.join.mix t).comp ((QG.Witness.pairWith P.join.joint new).comp
    (x.F.free (c.length * q.1)))

private theorem travelling_eq_sum (G : Feed p P) (v : x.H.E) (g : Mat3)
    (a : PartnerFrame.Signs) (z : Slot) (l : Option P.partnerFrame.Index) (q : Four) :
    travelling G v g a z l q = ∑ j, travelColumn G g a z l q j (G.precut.apply (G.old j v) q) :=
  rfl

private theorem continuation_add_ae (G : Feed p P) (u v : x.H.E)
    (a : PartnerFrame.Signs) (z : Slot) :
    ∀ᵐ q : Mat3 × Four ∂P.frame.μ.prod volume,
      fieldContinued G (u + v) q.1 a z q.2 =
        fieldContinued G u q.1 a z q.2 + fieldContinued G v q.1 a z q.2 := by
  have h (j : Fin P.orient) :
      ∀ᵐ q ∂(volume : Measure Four), G.precut.apply (G.old j (u + v)) q =
        G.precut.apply (G.old j u) q + G.precut.apply (G.old j v) q := by
    simp only [← precutLinear_apply, map_add]
    exact Lp.coeFn_add _ _
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P.frame.μ)
    (ν := (volume : Measure Four))).ae (ae_all_iff.mpr h)] with q hq
  simp only [fieldContinued, travelling_eq_sum, hq]
  simp only [map_add, Finset.sum_add_distrib]

private theorem continuation_smul_ae (G : Feed p P) (α : ℂ) (v : x.H.E)
    (a : PartnerFrame.Signs) (z : Slot) :
    ∀ᵐ q : Mat3 × Four ∂P.frame.μ.prod volume,
      fieldContinued G (α • v) q.1 a z q.2 = α • fieldContinued G v q.1 a z q.2 := by
  have h (j : Fin P.orient) :
      ∀ᵐ q ∂(volume : Measure Four), G.precut.apply (G.old j (α • v)) q =
        α • G.precut.apply (G.old j v) q := by
    simp only [← precutLinear_apply, map_smul]
    exact Lp.coeFn_smul _ _
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P.frame.μ)
    (ν := (volume : Measure Four))).ae (ae_all_iff.mpr h)] with q hq
  simp only [fieldContinued, travelling_eq_sum, hq]
  simp only [map_smul, ← Finset.smul_sum]

private theorem envelope_norm_le (G : Feed p P) (v : x.H.E) :
    ‖(memLp_finsetSum (f := fun j q => ‖G.precut.apply (G.old j v) q‖) Finset.univ
      (fun j _ => (Lp.memLp (G.precut.apply (G.old j v))).norm)).toLp (oldEnvelope G v)‖ ≤
      (∑ j, ‖G.old j‖) * ‖v‖ := by
  let L (j : Fin P.orient) := G.precut.apply (G.old j v)
  let N (j : Fin P.orient) : Lp ℝ 2 (volume : Measure Four) := (Lp.memLp (L j)).norm.toLp _
  have hN (j : Fin P.orient) : ‖N j‖ = ‖L j‖ := by
    change ‖(Lp.memLp (L j)).norm.toLp _‖ = ‖L j‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
      (Lp.memLp (L j)).norm.aestronglyMeasurable (Lp.aestronglyMeasurable (L j))
      (Eventually.of_forall fun q => Real.norm_of_nonneg (norm_nonneg (L j q))))
  have he : (memLp_finsetSum (f := fun j q => ‖L j q‖) Finset.univ
      (fun j _ => (Lp.memLp (L j)).norm)).toLp (oldEnvelope G v) = ∑ j, N j := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ((Lp.coeFn_finsetSum _ _).trans ?_).symm
    filter_upwards [ae_all_iff.mpr (fun j => (Lp.memLp (L j)).norm.coeFn_toLp)] with q hq
    simp only [Finset.sum_apply, oldEnvelope]
    exact Finset.sum_congr rfl fun j _ => hq j
  rw [he, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
    (hN j).le.trans ((G.precut.apply_norm _).trans ((G.old j).le_opNorm v)))

private abbrev ContinuedSquare (G : Feed p P) (z : Slot) :=
  ∀ (v : x.H.E) (a : PartnerFrame.Signs),
    MemLp (fun q : Mat3 × Four => fieldContinued G v q.1 a z q.2) 2 (P.frame.μ.prod volume)

private def continuedMap (G : Feed p P) (z : Slot) (h : ContinuedSquare G z)
    (a : PartnerFrame.Signs) : x.H.E →L[ℂ] Joint P :=
  let A : x.H.E →ₗ[ℂ] Joint P :=
    { toFun := fun v => (h v a).toLp _
      map_add' u v := by
        apply Lp.ext
        exact (h (u+v) a).coeFn_toLp.trans (EventuallyEq.trans (continuation_add_ae G u v a z)
          (((Lp.coeFn_add _ _).trans ((h u a).coeFn_toLp.add (h v a).coeFn_toLp)).symm))
      map_smul' α v := by
        apply Lp.ext
        exact (h (α • v) a).coeFn_toLp.trans (EventuallyEq.trans (continuation_smul_ae G α v a z)
          (((Lp.coeFn_smul _ _).trans ((h v a).coeFn_toLp.const_smul α)).symm)) }
  A.mkContinuous (((2 * seedBound P) * placementBound G z) * ∑ j, ‖G.old j‖) fun v => by
    let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
    let C := (2 * seedBound P) * placementBound G z
    let hE : MemLp (oldEnvelope G v) 2 (volume : Measure Four) :=
      memLp_finsetSum (f := fun j q => ‖G.precut.apply (G.old j v) q‖)
        Finset.univ (fun j _ => (Lp.memLp (G.precut.apply (G.old j v))).norm)
    let hp : MeasurePreserving Prod.snd (P.frame.μ.prod (volume : Measure Four)) volume :=
      measurePreserving_snd
    let E := hE.toLp (oldEnvelope G v)
    let V := Lp.compMeasurePreserving Prod.snd hp E
    have hV : ⇑V =ᵐ[P.frame.μ.prod volume] fun q => oldEnvelope G v q.2 :=
      (Lp.coeFn_compMeasurePreserving E hp).trans (hp.quasiMeasurePreserving.ae_eq_comp hE.coeFn_toLp)
    have hB : ‖A v‖ ≤ C * ‖V‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(h v a).coeFn_toLp, hV,
        (Measure.quasiMeasurePreserving_fst (μ := P.frame.μ)
          (ν := (volume : Measure Four))).ae P.frame.uniform.2.1] with q hq hv hg
      change ‖(h v a).toLp _ q‖ ≤ C * ‖V q‖
      rw [hq, hv, Real.norm_of_nonneg (oldEnvelope_nonneg G v q.2)]
      exact fieldContinued_le G v hg a z q.2
    rw [Lp.norm_compMeasurePreserving E hp] at hB
    rw [mul_assoc]
    exact hB.trans (mul_le_mul_of_nonneg_left (envelope_norm_le G v)
      (mul_nonneg (mul_nonneg (by norm_num) (seedBound_nonneg P)) (placementBound_nonneg G z)))

private def transformMap (G : Feed p P) : Joint P →L[ℂ] Joint P :=
  let : IsSeparable (volume : Measure Four) := isSeparable_of_sigmaFinite _
  let T := productFubini (V := x.H.E) P.frame.μ (volume : Measure Four)
  let L := G.recoil.fourier.toLinearIsometry.toContinuousLinearMap
  T.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((L.compLpL 2 P.frame.μ).comp T.toLinearIsometry.toContinuousLinearMap)

private theorem transformMap_ae (G : Feed p P) (z : Slot) (h : ContinuedSquare G z)
    (v : x.H.E) (a : PartnerFrame.Signs) :
    ⇑(transformMap G (continuedMap G z h a v)) = (jointContinuation G v z (h v)).transform a :=
  rfl

private theorem sq_mono_iff (a b : ℝ≥0∞) : a ^ (2 : ℕ) ≤ b ^ (2 : ℕ) ↔ a ≤ b := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast]
  exact ENNReal.rpow_le_rpow_iff (by norm_num)

private theorem ae_guardReorder (P : Opening B s) {E : Mat3 × Four → Prop}
    (he : ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Four), E q) :
    ∀ᵐ q ∂(frameMomentum P.frame.μ).prod positiveMeasure, E (q.1.1,q.2,q.1.2) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  have hm := (reorderRecoil_preserving P.frame.μ).quasiMeasurePreserving.ae he
  have hr := Measure.prod_restrict (μ := frameMomentum P.frame.μ) (ν := (volume : Measure ℝ))
    univ (Ioi (0 : ℝ))
  rw [Measure.restrict_univ] at hr
  rw [hr]
  exact ae_restrict_of_ae hm

private def recoilClass (P : Opening B s) (j : Fin P.packed.n)
    (hk : MemLp (P.packed.key j) 2 positiveMeasure) (R : Joint P) :
    Lp x.H.E 2 (frameMomentum P.frame.μ) :=
  (recoilKey_memLp P (Lp.memLp R) j hk).toLp _

private theorem keyIntegrable {key : Wave} (hk : MemLp key 2 positiveMeasure)
    {v : ℝ → x.H.E} (hv : MemLp v 2 positiveMeasure) :
    Integrable (fun η => conj (key η) • v η) positiveMeasure :=
  memLp_one_iff_integrable.mp ((conj_memLp hk).smul hv)

private theorem recoilClass_add (P : Opening B s) (j : Fin P.packed.n)
    (hk : MemLp (P.packed.key j) 2 positiveMeasure) (U V : Joint P) :
    recoilClass P j hk (U + V) = recoilClass P j hk U + recoilClass P j hk V := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  have hU := ae_memLp_fibreSection (guarded_memLp (s := s) (Lp.memLp U))
  have hV := ae_memLp_fibreSection (guarded_memLp (s := s) (Lp.memLp V))
  have hAdd := Measure.ae_ae_of_ae_prod (ae_guardReorder P (Lp.coeFn_add U V))
  apply Lp.ext
  filter_upwards [(recoilKey_memLp P (Lp.memLp (U+V)) j hk).coeFn_toLp,
    (recoilKey_memLp P (Lp.memLp U) j hk).coeFn_toLp,
    (recoilKey_memLp P (Lp.memLp V) j hk).coeFn_toLp,
    Lp.coeFn_add (recoilClass P j hk U) (recoilClass P j hk V), hU, hV, hAdd] with
    gk hSum hLeft hRight hResult hu hv ha
  change recoilClass P j hk (U + V) gk = _ at hSum
  change recoilClass P j hk U gk = _ at hLeft
  change recoilClass P j hk V gk = _ at hRight
  rw [hSum, hResult, Pi.add_apply, hLeft, hRight]
  simp only [recoilKey, keyIntegral]
  rw [← integral_add (keyIntegrable hk hu) (keyIntegrable hk hv)]
  apply integral_congr_ae
  filter_upwards [ha] with η hη
  have he := hη
  change (U + V) (gk.1,η,gk.2) = U (gk.1,η,gk.2) + V (gk.1,η,gk.2) at he
  by_cases hcut : ‖gk.2‖ ≤ r s.1 ^ (3/4 : ℝ)
  · simp only [guarded, hcut, ite_true, he, smul_add]
  · simp only [guarded, hcut, ite_false, smul_zero, add_zero]

private theorem recoilClass_smul (P : Opening B s) (j : Fin P.packed.n)
    (hk : MemLp (P.packed.key j) 2 positiveMeasure) (α : ℂ) (U : Joint P) :
    recoilClass P j hk (α • U) = α • recoilClass P j hk U := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  have hSmul := Measure.ae_ae_of_ae_prod (ae_guardReorder P (Lp.coeFn_smul α U))
  apply Lp.ext
  filter_upwards [(recoilKey_memLp P (Lp.memLp (α • U)) j hk).coeFn_toLp,
    (recoilKey_memLp P (Lp.memLp U) j hk).coeFn_toLp,
    Lp.coeFn_smul α (recoilClass P j hk U), hSmul] with gk hScaled hInput hResult ha
  change recoilClass P j hk (α • U) gk = _ at hScaled
  change recoilClass P j hk U gk = _ at hInput
  rw [hScaled, hResult, Pi.smul_apply, hInput]
  simp only [recoilKey, keyIntegral]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [ha] with η hη
  change (α • U) (gk.1,η,gk.2) = α • U (gk.1,η,gk.2) at hη
  by_cases hcut : ‖gk.2‖ ≤ r s.1 ^ (3/4 : ℝ)
  · simp only [guarded, hcut, ite_true, hη, smul_comm (conj (P.packed.key j η)) α]
  · simp only [guarded, hcut, ite_false, smul_zero]

private def recoilMap (P : Opening B s) (j : Fin P.packed.n)
    (hk : MemLp (P.packed.key j) 2 positiveMeasure) : Joint P →L[ℂ] Lp x.H.E 2 (frameMomentum P.frame.μ) :=
  let A : Joint P →ₗ[ℂ] Lp x.H.E 2 (frameMomentum P.frame.μ) :=
    { toFun := recoilClass P j hk
      map_add' := recoilClass_add P j hk
      map_smul' := recoilClass_smul P j hk }
  A.mkContinuous (eLpNorm (P.packed.key j) 2 positiveMeasure).toReal fun R => by
    let h := recoilKey_memLp P (Lp.memLp R) j hk
    have he := recoilKey_energy_le P (Lp.memLp R) j hk
    rw [← eLpNorm_two_pow h.aestronglyMeasurable, ← eLpNorm_two_pow (Lp.aestronglyMeasurable R),
      ← mul_pow, sq_mono_iff] at he
    change ‖h.toLp _‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def R, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top hk.eLpNorm_ne_top (Lp.eLpNorm_ne_top R)) he

section Tensor

variable {A C E : Type*} [MeasurableSpace A] [MeasurableSpace C]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {μ : Measure A} {ν : Measure C}
  [SFinite μ] [SFinite ν] {a : C → ℂ}

private def tensorClass (ha : MemLp a 2 ν) (U : Lp E 2 μ) : Lp E 2 (μ.prod ν) :=
  (tensor_memLp (Lp.memLp U) ha).toLp (fun q => a q.2 • U q.1)

private theorem tensorClass_ae (ha : MemLp a 2 ν) (U : Lp E 2 μ) :
    ⇑(tensorClass ha U) =ᵐ[μ.prod ν] fun q => a q.2 • U q.1 :=
  (tensor_memLp (Lp.memLp U) ha).coeFn_toLp

private def tensorMap (ha : MemLp a 2 ν) : Lp E 2 μ →L[ℂ] Lp E 2 (μ.prod ν) :=
  let T : Lp E 2 μ →ₗ[ℂ] Lp E 2 (μ.prod ν) :=
    { toFun := tensorClass ha
      map_add' U V := by
        apply Lp.ext
        filter_upwards [tensorClass_ae ha (U+V), tensorClass_ae ha U, tensorClass_ae ha V,
          Lp.coeFn_add (tensorClass ha U) (tensorClass ha V),
          (Measure.quasiMeasurePreserving_fst (ν := ν)).ae (Lp.coeFn_add U V)] with q h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₄, Pi.add_apply, h₂, h₃]
        simp only [Pi.add_apply] at h₅
        rw [h₅, smul_add]
      map_smul' α U := by
        apply Lp.ext
        filter_upwards [tensorClass_ae ha (α • U), tensorClass_ae ha U,
          Lp.coeFn_smul α (tensorClass ha U),
          (Measure.quasiMeasurePreserving_fst (ν := ν)).ae (Lp.coeFn_smul α U)] with q h₁ h₂ h₃ h₄
        rw [RingHom.id_apply, h₁, h₃, Pi.smul_apply, h₂]
        simp only [Pi.smul_apply] at h₄
        rw [h₄, smul_comm] }
  T.mkContinuous (eLpNorm a 2 ν).toReal fun U => by
    let h := tensor_memLp (Lp.memLp U) ha
    change ‖h.toLp _‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def U, ← ENNReal.toReal_mul]
    apply ENNReal.toReal_mono (ENNReal.mul_ne_top ha.eLpNorm_ne_top (Lp.eLpNorm_ne_top U))
    rw [← sq_mono_iff, mul_pow, eLpNorm_two_pow h.aestronglyMeasurable,
      eLpNorm_two_pow ha.aestronglyMeasurable, eLpNorm_two_pow (Lp.aestronglyMeasurable U)]
    simp only [enorm_smul, mul_pow]
    simp_rw [mul_comm (‖a _‖ₑ ^ (2 : ℕ)),
      lintegral_prod_mul ((Lp.aestronglyMeasurable U).enorm.pow_const _)
        (ha.aestronglyMeasurable.enorm.pow_const _)]
    exact (mul_comm _ _).le

end Tensor

private abbrev shapeMeasure := (volume : Measure ℝ).prod (volume : Measure Shape41)

private def regroup (q : PhysicalPolygonRead.Base) : (Mat3 × Space3) × (ℝ × Shape41) :=
  ((q.1,q.2.1),q.2.2)

private theorem regroup_preserving (P : Opening B s) :
    MeasurePreserving regroup (polygonMeasure P.frame.μ) ((frameMomentum P.frame.μ).prod shapeMeasure) :=
  (measurePreserving_prodAssoc P.frame.μ (volume : Measure Space3) shapeMeasure).symm

private def coefficientTerm (P : Opening B s) (z : Slot) (e : PartnerFrame.Signs)
    (j : Fin P.packed.n) (hk : MemLp (P.packed.key j) 2 volume) : Joint P →L[ℂ] Coefficients P :=
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let Q := (Lp.compMeasurePreservingₗᵢ ℂ regroup (regroup_preserving P)).toContinuousLinearMap
  Q.comp ((tensorMap (keyShape_memLp P z e j hk)).comp (recoilMap P j (hk.restrict (Ioi 0))))

private theorem coefficientTerm_ae (P : Opening B s) (z : Slot) (e : PartnerFrame.Signs)
    (j : Fin P.packed.n) (hk : MemLp (P.packed.key j) 2 volume) (R : Joint P) :
    ⇑(coefficientTerm P z e j hk R) =ᵐ[polygonMeasure P.frame.μ]
      fun q => keyShape P z e j q.2.2.1 q.2.2.2 • recoilKey P R j (q.1,q.2.1) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let U := recoilClass P j (hk.restrict (Ioi 0)) R
  let hs := keyShape_memLp P z e j hk
  let hr := regroup_preserving P
  have hU : ⇑U =ᵐ[frameMomentum P.frame.μ] recoilKey P R j :=
    (recoilKey_memLp P (Lp.memLp R) j (hk.restrict (Ioi 0))).coeFn_toLp
  have ht := hr.quasiMeasurePreserving.ae_eq_comp (tensorClass_ae hs U)
  have hu := hr.quasiMeasurePreserving.ae_eq_comp
    ((Measure.quasiMeasurePreserving_fst (ν := shapeMeasure)).ae_eq_comp hU)
  filter_upwards [Lp.coeFn_compMeasurePreserving (tensorClass hs U) hr, ht, hu] with q hc ht' hu'
  change (Lp.compMeasurePreserving regroup hr (tensorClass hs U)) q = _
  rw [hc]
  change tensorClass hs U (regroup q) = _
  rw [show tensorClass hs U (regroup q) = _ from ht']
  exact congrArg (keyShape P z e j q.2.2.1 q.2.2.2 • ·) hu'

private def coefficientMap (G : Feed p P) (z : Slot) (h : ContinuedSquare G z)
    (hk : ∀ j, MemLp (P.packed.key j) 2 volume) : x.H.E →L[ℂ] Coefficients P :=
  ∑ e : PartnerFrame.Signs, ∑ d : Bool, PartnerEntry.scalarFourier e d •
    ∑ j, (coefficientTerm P z e j (hk j)).comp
      ((transformMap G).comp (continuedMap G z h (e.1,d)))

private theorem coefficientSum_ae {ι : Type*} [Fintype ι] (V : ι → Coefficients P)
    (f : ι → PhysicalPolygonRead.Base → x.H.E)
    (h : ∀ i, ⇑(V i) =ᵐ[polygonMeasure P.frame.μ] f i) :
    ⇑(∑ i, V i) =ᵐ[polygonMeasure P.frame.μ] fun q => ∑ i, f i q := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ V, ae_all_iff.mpr h] with q hsum hq
  rw [hsum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hq i

private theorem coefficientMap_ae (G : Feed p P) (z : Slot) (h : ContinuedSquare G z)
    (hk : ∀ j, MemLp (P.packed.key j) 2 volume) (v : x.H.E) :
    ⇑(coefficientMap G z h hk v) =ᵐ[polygonMeasure P.frame.μ]
      synthesis P z (jointContinuation G v z (h v)).transform := by
  let R (a : PartnerFrame.Signs) := transformMap G (continuedMap G z h a v)
  let C (e : PartnerFrame.Signs) (d : Bool) (j : Fin P.packed.n) :=
    coefficientTerm P z e j (hk j) (R (e.1,d))
  have hK (e : PartnerFrame.Signs) (d : Bool) :
      ⇑(∑ j, C e d j) =ᵐ[polygonMeasure P.frame.μ]
        fun q => ∑ j, keyShape P z e j q.2.2.1 q.2.2.2 •
          recoilKey P ((jointContinuation G v z (h v)).transform (e.1,d)) j (q.1,q.2.1) := by
    apply coefficientSum_ae
    intro j
    rw [← transformMap_ae G z h v (e.1,d)]
    exact coefficientTerm_ae P z e j (hk j) (R (e.1,d))
  let U (e : PartnerFrame.Signs) (d : Bool) : Coefficients P :=
    PartnerEntry.scalarFourier e d • ∑ j, C e d j
  have hU (e : PartnerFrame.Signs) (d : Bool) :
      ⇑(U e d) =ᵐ[polygonMeasure P.frame.μ] fun q => PartnerEntry.scalarFourier e d •
        ∑ j, keyShape P z e j q.2.2.1 q.2.2.2 •
          recoilKey P ((jointContinuation G v z (h v)).transform (e.1,d)) j (q.1,q.2.1) :=
    (Lp.coeFn_smul _ _).trans ((hK e d).const_smul _)
  simp only [coefficientMap, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply]
  change ⇑(∑ e, ∑ d, U e d) =ᵐ[_] _
  unfold synthesis
  exact coefficientSum_ae _ _ fun e => coefficientSum_ae _ _ (hU e)

private theorem coefficientMap_identity (G : Feed p P) (z : Slot) (h : ContinuedSquare G z)
    (hk : ∀ j, MemLp (P.packed.key j) 2 volume) (v : x.H.E) :
    CoefficientIdentity G v z (coefficientMap G z h hk v) := by
  let U := jointContinuation G v z (h v)
  have he : coefficientMap G z h hk v = coefficient G U hk :=
    Lp.ext ((coefficientMap_ae G z h hk v).trans ((synthesis_memLp P z U.square hk).coeFn_toLp.symm))
  rw [he]
  exact coefficient_identity G U hk

/-- A nonzero signed key response has the arm, signs, patch and full scalar
fibre of the physical profile. The departed case uses the retained band. -/
theorem keyShape_signedSupport (P : Opening B s) (z : Slot) (e : PartnerFrame.Signs)
    (j : Fin P.packed.n) (ζ : ℝ) (y : Shape41)
    (hk : ζ ∉ Icc (reserve s / 2) (2 * reserve s) → P.packed.key j ζ = 0)
    (hn : keyShape P z e j ζ y ≠ 0) :
    P.polygonChart.armAt y = arm z ∧ P.polygonChart.signs y = e ∧ y ∈ P.polygonChart.patch ∧
      P.polygonChart.hasCoordinates y ζ := by
  cases z with
  | resident a m l =>
    obtain ⟨k, i, hp, hs⟩ : ∃ k i, P.packed.pulse k ζ ≠ 0 ∧ P.polygonShapes.live a e k i y ≠ 0 := by
      by_contra! h
      apply hn
      unfold keyShape Shapes.liveWave
      apply Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
      by_cases hp : P.packed.pulse k ζ = 0
      · rw [hp, mul_zero, zero_mul]
      · rw [h k i hp, mul_zero]
    obtain ⟨ha, he, hpatch, hcoords⟩ := (P.polygonShapes.liveLaw a e k i).2.2.2.1 y
      (subset_closure (show y ∈ Function.support _ from hs))
    exact ⟨ha, he, hpatch, hcoords ζ (subset_closure (show ζ ∈ Function.support _ from hp))⟩
  | departed a t =>
    have hBand : ζ ∈ Icc (reserve s / 2) (2 * reserve s) := by
      by_contra h
      exact hn (by simp only [keyShape, hk h, mul_zero, zero_mul])
    have hs : P.polygonShapes.spent a e t y ≠ 0 := fun h =>
      hn (by simp only [keyShape, h, mul_zero])
    obtain ⟨ha, he, hpatch, hcoords⟩ := (P.polygonShapes.spentLaw a e t).2.2.2 y
      (subset_closure (show y ∈ Function.support _ from hs))
    exact ⟨ha, he, hpatch, hcoords ζ hBand⟩

section Opening

variable {copies : ℕ} (D : PhysicalShapeDyads.Family B copies) (q : Fin copies) (l : D.Late)
  (E : PhysicalStationaryOpening.Inputs B l.val.val)

local notation "O" => (PhysicalStationaryOpening.opening D q l E)

private theorem packed_key_support (j : Fin (O).packed.n) :
    ∀ᵐ ζ ∂(volume : Measure ℝ), ζ ∉ Icc (reserve l.val.val / 2) (2 * reserve l.val.val) →
      (O).packed.key j ζ = 0 := by
  change ∀ᵐ ζ ∂(volume : Measure ℝ), ζ ∉ Icc (reserve l.val.val / 2) (2 * reserve l.val.val) →
    (packedRadialKeys l.val.val
      (PackedRadialBins.reserve_pos ((D.dyad l.val.val.1 l.property).margin ⟨l.val, rfl⟩))).vector j ζ = 0
  exact PackedRadialKeys.support _ j

/-- The bounded complex-linear coefficient map of the original incident vector,
on the original polygon measure and at the specified slot. -/
def orderedCoefficientMap (G : Feed p O) (z : Slot) : x.H.E →L[ℂ] Coefficients O :=
  coefficientMap G z (fun v a => PhysicalSignedAdmissionMeasurable.fieldContinued_memLp D q l E G v a z)
    (PhysicalOpeningContinuation.packed_key_memLp D q l E)

/-- Its probes are exactly the canonical sectionwise probes of the original feed. -/
theorem orderedCoefficientMap_identity (G : Feed p O) (z : Slot) (v : x.H.E) :
    CoefficientIdentity G v z (orderedCoefficientMap D q l E G z v) :=
  coefficientMap_identity G z _ (PhysicalOpeningContinuation.packed_key_memLp D q l E) v

/-- The canonical probe identity at all incident vectors determines the
bounded map uniquely. -/
theorem existsUnique_orderedCoefficientMap (G : Feed p O) (z : Slot) :
    ∃! L : x.H.E →L[ℂ] Coefficients O, ∀ v, CoefficientIdentity G v z (L v) := by
  refine ⟨orderedCoefficientMap D q l E G z, orderedCoefficientMap_identity D q l E G z, ?_⟩
  intro L hL
  exact ContinuousLinearMap.ext fun v =>
    coefficientIdentity_unique G (hL v) (orderedCoefficientMap_identity D q l E G z v)

/-- At almost every original polygon coordinate, only the sign selected
by the chart contributes. Nonzero coefficients have the stated arm,
patch, recoil window and full scalar fibre. -/
theorem orderedCoefficientMap_signedSupport (G : Feed p O) (z : Slot) (v : x.H.E) :
    let U := jointContinuation G v z (fun a =>
      PhysicalSignedAdmissionMeasurable.fieldContinued_memLp D q l E G v a z)
    ∀ᵐ a : PhysicalPolygonRead.Base ∂polygonMeasure (O).frame.μ,
      (let e := (O).polygonChart.signs a.2.2.2
       orderedCoefficientMap D q l E G z v a = ∑ d : Bool, PartnerEntry.scalarFourier e d •
        ∑ j, keyShape O z e j a.2.2.1 a.2.2.2 • recoilKey O (U.transform (e.1,d)) j (a.1,a.2.1)) ∧
      (orderedCoefficientMap D q l E G z v a ≠ 0 →
        (O).polygonChart.armAt a.2.2.2 = arm z ∧ a.2.2.2 ∈ (O).polygonChart.patch ∧
        ‖a.2.1‖ ≤ r l.val.val.1 ^ (3/4 : ℝ) ∧ (O).polygonChart.hasCoordinates a.2.2.2 a.2.2.1) := by
  let : IsProbabilityMeasure (O).frame.μ := (O).frame.uniform.1
  let U := jointContinuation G v z (fun a =>
    PhysicalSignedAdmissionMeasurable.fieldContinued_memLp D q l E G v a z)
  let h := coefficientMap_ae G z
    (fun v a => PhysicalSignedAdmissionMeasurable.fieldContinued_memLp D q l E G v a z)
    (PhysicalOpeningContinuation.packed_key_memLp D q l E) v
  have hBand := ae_all_iff.mpr (packed_key_support D q l E)
  have hLift : ∀ᵐ a : PhysicalPolygonRead.Base ∂polygonMeasure (O).frame.μ,
      ∀ j, a.2.2.1 ∉ Icc (reserve l.val.val / 2) (2 * reserve l.val.val) →
        (O).packed.key j a.2.2.1 = 0 :=
    (regroup_preserving O).quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_snd (μ := frameMomentum (O).frame.μ) (ν := shapeMeasure)).ae
        ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
          (ν := (volume : Measure Shape41))).ae hBand))
  filter_upwards [h, hLift] with a hCa hBandA
  change orderedCoefficientMap D q l E G z v a = synthesis O z U.transform a at hCa
  let e := (O).polygonChart.signs a.2.2.2
  have hKey (d : PartnerFrame.Signs) (j : Fin (O).packed.n)
      (hn : keyShape O z d j a.2.2.1 a.2.2.2 ≠ 0) :
      (O).polygonChart.armAt a.2.2.2 = arm z ∧ e = d ∧ a.2.2.2 ∈ (O).polygonChart.patch ∧
        (O).polygonChart.hasCoordinates a.2.2.2 a.2.2.1 :=
    keyShape_signedSupport O z d j _ _ (hBandA j) hn
  have hSign : orderedCoefficientMap D q l E G z v a =
      ∑ d : Bool, PartnerEntry.scalarFourier e d •
        ∑ j, keyShape O z e j a.2.2.1 a.2.2.2 • recoilKey O (U.transform (e.1,d)) j (a.1,a.2.1) := by
    rw [hCa, synthesis]
    apply Finset.sum_eq_single e
    · intro d _ hde
      have hz (j : Fin (O).packed.n) : keyShape O z d j a.2.2.1 a.2.2.2 = 0 := by
        by_contra hn
        exact hde (hKey d j hn).2.1.symm
      simp only [hz, zero_smul, Finset.sum_const_zero, smul_zero]
    · simp
  refine ⟨hSign, fun hn => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, keyShape O z e j a.2.2.1 a.2.2.2 ≠ 0 := by
    by_contra! hz
    exact hn (by rw [hSign]; simp only [hz, zero_smul, Finset.sum_const_zero, smul_zero])
  have hRecoil : ‖a.2.1‖ ≤ r l.val.val.1 ^ (3/4 : ℝ) := by
    by_contra hcut
    have hz (d : Bool) (j : Fin (O).packed.n) : recoilKey O (U.transform (e.1,d)) j (a.1,a.2.1) = 0 := by
      simp [recoilKey, keyIntegral, guarded, hcut]
    exact hn (by rw [hSign]; simp only [hz, smul_zero, Finset.sum_const_zero])
  exact ⟨(hKey e j hj).1, (hKey e j hj).2.2.1, hRecoil, (hKey e j hj).2.2.2⟩

/-- The existing physical windows suffice for the residual clock screen
on this coefficient. -/
theorem orderedCoefficientMap_clockFree (G : Feed p O) (z : Slot) (v : x.H.E)
    (hw : PhysicalPolygonResidualSupport.Windows l.val.val G.bodies.C) :
    ∀ᵐ a ∂polygonMeasure (O).frame.μ,
      PhysicalPolygonResidualSupport.ClockFree x l.val.val (orderedCoefficientMap D q l E G z v a) :=
  PhysicalPolygonResidualCoefficients.coefficient_clockFree G hw
    (orderedCoefficientMap_identity D q l E G z v)

/-- Ordered insertion of the bounded coefficient satisfies the physical
screen under the existing windows, scalar band and Jacobian hypotheses. -/
theorem orderedCoefficientMap_orderedRaw_admitted (G : Feed p O) (z : Slot) (v : x.H.E)
    (hw : PhysicalPolygonResidualSupport.Windows l.val.val G.bodies.C)
    (hband : PhysicalPolygonOccupationScreen.ScalarClockBand (O).polygonChart)
    (odd : Bool) (n : ℕ)
    (hJ : AEMeasurable (PhysicalPolygonRead.jacobianWeight (O).polygonChart)
      ((rows (O).frame.μ odd).restrict ((O).polygonChart.domain odd))) :
    ∀ᵐ k ∂volume, ∀ σ,
      PhysicalPolygonEmbedding.orderedRaw (O).polygonChart c odd n
        (PhysicalPolygonEmbedding.polygonCoefficient (O).polygonChart c odd n
          (x := PhysicalPolygonJointWave.selectedRealized x)
          z (⇑(orderedCoefficientMap D q l E G z v)) σ) k ≠ 0 →
      PhysicalPolygonOccupationScreen.Admitted (O).polygonChart c odd n k σ :=
  PhysicalPolygonResidualCoefficients.orderedRaw_admitted (P := O) z hband
    (orderedCoefficientMap_clockFree D q l E G z v hw) odd n hJ

end Opening

/-! The signed coordinate support leaves the masked row Gram for distinct
slots on the same arm and the old footprint exclusion as separate premises. -/

end QG.Scalar.Microscopic.PhysicalOrderedCoefficientMap
