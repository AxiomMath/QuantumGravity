import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinStrongMultiplier

/-! Transport of the radial deweighting, tapers and screen between the
component phase chart and vector-valued Cartesian Fourier space. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Records (rotorSpatialInverse)
open private phaseVector phaseVectorL2 phaseVectorL2_ae phaseVectorIso taperedPhase
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPosition
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weakHilbert_mem from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPullback
open private trialDeweightSymbol trialDeweightSymbol_measurable trialDeweightSymbol_bound from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorStrong

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private abbrev V := PiLp 2 (fun _ : Component => ℂ)
private abbrev Wave := Lp V 2 (volume : Measure Space3)
private abbrev pack := phaseVectorIso.toContinuousLinearMap

private theorem complexWeight_measurable {w : Space3 → ℝ} (hm : Measurable w) :
    Measurable (fun k => (w k : ℂ)) := Complex.continuous_ofReal.measurable.comp hm

private theorem complexWeight_bound {w : Space3 → ℝ} {B : ℝ} (hB : ∀ k, |w k| ≤ B) :
    ∀ k, ‖(w k : ℂ)‖ ≤ B := fun k => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hB k

private def vectorRealMul {w : Space3 → ℝ} {B : ℝ} (hm : Measurable w) (hB : ∀ k, |w k| ≤ B) :
    Wave →L[ℝ] Wave :=
  let h := memLp_top_of_bound (μ := volume) (complexWeight_measurable hm).aestronglyMeasurable B
    (Eventually.of_forall (complexWeight_bound hB))
  (((ContinuousLinearMap.lsmul ℂ ℂ (E := V)).holderL volume ∞ 2 2)
    (h.toLp fun k => (w k : ℂ))).restrictScalars ℝ

private theorem vectorRealMul_ae {w : Space3 → ℝ} {B : ℝ}
    (hm : Measurable w) (hB : ∀ k, |w k| ≤ B) (p : Wave) :
    ⇑(vectorRealMul hm hB p) =ᵐ[volume] fun k => (w k : ℂ) • p k := by
  let h := memLp_top_of_bound (μ := volume) (complexWeight_measurable hm).aestronglyMeasurable B
    (Eventually.of_forall (complexWeight_bound hB))
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ (E := V)).coeFn_holder (r := 2)
    (h.toLp fun k => (w k : ℂ)) p, h.coeFn_toLp] with k h₁ h₂
  change vectorRealMul hm hB p k = _ at h₁
  rw [h₁]
  change (h.toLp (fun k => (w k : ℂ))) k • p k = _
  rw [h₂]

private theorem vectorRealMul_norm {w : Space3 → ℝ} {B : ℝ}
    (hm : Measurable w) (hB : ∀ k, |w k| ≤ B) (p : Wave) :
    ‖vectorRealMul hm hB p‖ ≤ B * ‖p‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [vectorRealMul_ae hm hB p] with k hk
  rw [hk, norm_smul]
  exact mul_le_mul_of_nonneg_right (complexWeight_bound hB k) (norm_nonneg _)

private theorem vectorRealMul_inner {w : Space3 → ℝ} {B : ℝ}
    (hm : Measurable w) (hB : ∀ k, |w k| ≤ B) (p q : Wave) :
    ⟪vectorRealMul hm hB p, q⟫_ℝ = ⟪p, vectorRealMul hm hB q⟫_ℝ := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vectorRealMul_ae hm hB p, vectorRealMul_ae hm hB q] with k hp hq
  rw [hp, hq]
  change ⟪w k • p k, q k⟫_ℝ = ⟪p k, w k • q k⟫_ℝ
  rw [real_inner_smul_left, real_inner_smul_right]

private theorem centerMultiply_eq_vectorRealMul {f : Space3 → ℝ} {B : ℝ}
    (hf : trialEinsteinMultiplierBound f B) (p : Wave) :
    trialEinsteinCenterMultiply f p = vectorRealMul hf.1.continuous.measurable
      (fun k => (hf.2.2 k).1) p := by
  apply Lp.ext
  filter_upwards [trialEinsteinCenterMultiply_ae hf p,
    vectorRealMul_ae hf.1.continuous.measurable (fun k => (hf.2.2 k).1) p] with k hp hq
  exact hp.trans ((RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).trans hq.symm)

private def phaseRealMul {w : Space3 → ℝ} {B : ℝ} (hm : Measurable w) (hB : ∀ k, |w k| ≤ B) :
    HilbertPhase →L[ℝ] HilbertPhase :=
  phaseEquiv.symm.toContinuousLinearMap ∘L
    mulPhase (complexWeight_measurable hm) (complexWeight_bound hB) ∘L phaseEquiv.toContinuousLinearMap

private theorem phaseRealMul_ae {w : Space3 → ℝ} {B : ℝ}
    (hm : Measurable w) (hB : ∀ k, |w k| ≤ B) (p : HilbertPhase) (i : Component) :
    ⇑((phaseRealMul hm hB p).ofLp i) =ᵐ[volume] fun k => (w k : ℂ) * p.ofLp i k :=
  mulPhase_ae (complexWeight_measurable hm) (complexWeight_bound hB) (phaseEquiv p) i

private theorem pack_phaseRealMul {w : Space3 → ℝ} {B : ℝ}
    (hm : Measurable w) (hB : ∀ k, |w k| ≤ B) (p : HilbertPhase) :
    pack (phaseRealMul hm hB p) = vectorRealMul hm hB (pack p) := by
  apply Lp.ext
  filter_upwards [phaseVectorL2_ae (phaseRealMul hm hB p), phaseVectorL2_ae p,
    vectorRealMul_ae hm hB (pack p), ae_all_iff.mpr (phaseRealMul_ae hm hB p)] with k hp hq hv hi
  change phaseVectorL2 (phaseRealMul hm hB p) k = _
  change vectorRealMul hm hB (pack p) k = (w k : ℂ) • phaseVectorL2 p k at hv
  rw [hp, hv, hq]
  ext i
  exact hi i

private theorem phaseRealMul_norm {w : Space3 → ℝ} {B : ℝ}
    (hm : Measurable w) (hB : ∀ k, |w k| ≤ B) (p : HilbertPhase) :
    ‖phaseRealMul hm hB p‖ ≤ B * ‖p‖ := by
  have h := vectorRealMul_norm hm hB (pack p)
  rw [← pack_phaseRealMul] at h
  change ‖phaseVectorIso (phaseRealMul hm hB p)‖ ≤ B * ‖phaseVectorIso p‖ at h
  simpa only [LinearIsometry.norm_map] using h

private theorem phaseRealMul_adjoint {w : Space3 → ℝ} {B : ℝ}
    (hm : Measurable w) (hB : ∀ k, |w k| ≤ B) :
    (phaseRealMul hm hB).adjoint = phaseRealMul hm hB := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro p q
  have h (x y : HilbertPhase) : ⟪pack x, pack y⟫_ℝ = ⟪x,y⟫_ℝ := phaseVectorIso.inner_map_map x y
  rw [← h (phaseRealMul hm hB p) q, ← h p (phaseRealMul hm hB q),
    pack_phaseRealMul, pack_phaseRealMul, vectorRealMul_inner]

private theorem phaseRealMul_commute {w z : Space3 → ℝ} {B C : ℝ}
    (hm : Measurable w) (hB : ∀ k, |w k| ≤ B) (hn : Measurable z) (hC : ∀ k, |z k| ≤ C)
    (p : HilbertPhase) :
    phaseRealMul hm hB (phaseRealMul hn hC p) = phaseRealMul hn hC (phaseRealMul hm hB p) := by
  ext i : 2
  filter_upwards [phaseRealMul_ae hm hB (phaseRealMul hn hC p) i,
    phaseRealMul_ae hm hB p i, phaseRealMul_ae hn hC (phaseRealMul hm hB p) i,
    phaseRealMul_ae hn hC p i] with k hw hp hz hq
  rw [hw, hz, hp, hq]
  ring

private theorem pack_adjoint_phaseRealMul {w : Space3 → ℝ} {B : ℝ}
    (hm : Measurable w) (hB : ∀ k, |w k| ≤ B) (p : Wave) :
    phaseRealMul hm hB (pack.adjoint p) = pack.adjoint (vectorRealMul hm hB p) := by
  apply ext_inner_right ℝ
  intro z
  rw [← phaseRealMul_adjoint hm hB, ContinuousLinearMap.adjoint_inner_left]
  rw [ContinuousLinearMap.adjoint_inner_left,
    pack_phaseRealMul, ContinuousLinearMap.adjoint_inner_left, vectorRealMul_inner]

private def deweight (k : Space3) : ℝ := (1 + ‖k‖ ^ 2)⁻¹

private theorem deweight_measurable : Measurable deweight := by unfold deweight; fun_prop

private theorem deweight_bound (k : Space3) : |deweight k| ≤ 1 := by
  unfold deweight
  rw [abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))

private theorem deweight_symbol (k : Space3) : (deweight k : ℂ) = trialDeweightSymbol k := by
  unfold deweight trialDeweightSymbol bracket
  rw [Real.sq_sqrt (by positivity)]

private abbrev deweightPhase := phaseRealMul deweight_measurable deweight_bound
private abbrev deweightWave := vectorRealMul deweight_measurable deweight_bound

private theorem deweightPhase_eq :
    deweightPhase = phaseEquiv.symm.toContinuousLinearMap ∘L
      trialDeweightCoordinates ∘L phaseEquiv.toContinuousLinearMap := by
  ext p i : 3
  change ⇑((deweightPhase p).ofLp i) =ᵐ[volume]
    ⇑((phaseEquiv.symm (mulPhase trialDeweightSymbol_measurable trialDeweightSymbol_bound (phaseEquiv p))).ofLp i)
  filter_upwards [phaseRealMul_ae deweight_measurable deweight_bound p i,
    mulPhase_ae trialDeweightSymbol_measurable trialDeweightSymbol_bound (phaseEquiv p) i] with k h₁ h₂
  change _ = mulPhase trialDeweightSymbol_measurable trialDeweightSymbol_bound (phaseEquiv p) i k
  rw [h₁, h₂, deweight_symbol]
  rfl

private theorem weakHilbert_eq_deweight (z : ↥freeSpace) :
    weakHilbert z = deweightPhase (phaseEquiv.symm z.val) := by
  rw [deweightPhase_eq]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

private theorem deweightPhase_screen {p : HilbertPhase} (hp : p ∈ hilbertFreeSpace) :
    deweightPhase p ∈ hilbertFreeSpace := by
  let z : ↥freeSpace := ⟨phaseEquiv p, hp⟩
  have he := weakHilbert_eq_deweight z
  simp only [z, ContinuousLinearEquiv.symm_apply_apply] at he
  rw [← he]
  exact weakHilbert_mem z

private theorem deweightPhase_screen_commute (p : HilbertPhase) :
    deweightPhase (hilbertFreeSpace.starProjection p) =
      hilbertFreeSpace.starProjection (deweightPhase p) := by
  symm
  apply hilbertFreeSpace.eq_starProjection_of_mem_of_inner_eq_zero
    (deweightPhase_screen (hilbertFreeSpace.starProjection_apply_mem p))
  intro z hz
  rw [← map_sub]
  change ⟪phaseRealMul deweight_measurable deweight_bound
    (p - hilbertFreeSpace.starProjection p), z⟫_ℝ = 0
  rw [← phaseRealMul_adjoint deweight_measurable deweight_bound,
    ContinuousLinearMap.adjoint_inner_left]
  exact hilbertFreeSpace.starProjection_inner_eq_zero _ _ (deweightPhase_screen hz)

private theorem strongFourierRep_deweight (p : Wave) :
    trialEinsteinStrongFourierRep (deweightWave p) =ᵐ[volume] ⇑p := by
  filter_upwards [vectorRealMul_ae deweight_measurable deweight_bound p] with k hk
  rw [trialEinsteinStrongFourierRep, hk, smul_smul, deweight, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_smul]

private theorem deweightWave_strongFourierRep (p : Wave)
    (h : MemLp (trialEinsteinStrongFourierRep p) 2 volume) :
    deweightWave (h.toLp _) = p := by
  apply Lp.ext
  filter_upwards [vectorRealMul_ae deweight_measurable deweight_bound (h.toLp _), h.coeFn_toLp]
    with k hm hp
  rw [hm, hp, trialEinsteinStrongFourierRep, smul_smul, deweight, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_smul]

end QG.Scalar.Scattering
