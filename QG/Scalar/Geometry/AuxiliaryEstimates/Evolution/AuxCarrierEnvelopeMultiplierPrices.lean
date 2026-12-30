import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalCoefficientDerivatives
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicPath
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedJets

/-! First physical envelope derivatives of the actual undivided Taylor
coefficient, with the same derivative on the configuration as price. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 3000
set_option maxHeartbeats 1200000

open private phaseIntegrand phaseIntegrand_section phaseIntegrand_measurable phaseIntegrand_integrable
  norm_phaseIntegrand from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseFourier
open private envelopeDerivative envelopeDerivative_space from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedJets
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

private theorem hasDerivAt_evalMode_angular {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    (h : modeSourceNorm 1 1 f < ∞) (θ : ℝ) (x : Space3) :
    HasDerivAt (fun t => evalMode 0 f t x)
      (evalMode 0 (fun l ξ => (Complex.I * (l : ℂ)) * f l ξ) θ x) θ := by
  let g : ModeDensity := fun l ξ => (Complex.I * (l : ℂ)) * f l ξ
  let F (t : ℝ) := phaseIntegrand 0 t f x
  let D (t : ℝ) := phaseIntegrand 0 t g x
  have hI := phaseFrequencyIntegrable_of_modeNorm hf ((modeSourceNorm_order_mono (Nat.zero_le 1) 1 f).trans_lt h)
  have hDom := (modeIntegrable_phaseFrequency hf h).norm
  have hgm (l : ℤ) : Measurable (g l) := measurable_const.mul (hf l)
  have hG (p : PhaseFrequency) : ‖g p.1 p.2‖ ≤ ‖weightedMode 1 f p.1 p.2‖ := by
    rw [norm_weightedMode]
    simp only [g, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_intCast,
      Complex.norm_real, Real.norm_eq_abs]
    have hl : |(p.1 : ℝ)| ≤ Real.sqrt (1 + (p.1 : ℝ)^2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have hw : |(p.1 : ℝ)| ≤ auxModeWeight 1 p.1 p.2 := by
      unfold auxModeWeight
      rw [pow_one]
      exact hl.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) (QG.Geometry.one_le_bracket _))
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  have hGI : Integrable (fun p : PhaseFrequency => g p.1 p.2) phaseFrequencyMeasure :=
    hDom.mono' (measurable_from_prod_countable_right hgm).aestronglyMeasurable (.of_forall hG)
  have hDeriv (p : PhaseFrequency) (t : ℝ) : HasDerivAt (fun r => F r p) (D t p) t := by
    obtain ⟨l,ξ⟩ := p
    have hlin : HasDerivAt (fun r : ℝ => (l : ℝ) * (r + 0 * x 2) + ⟪ξ, x⟫_ℝ) (l : ℝ) t := by
      simpa only [one_mul,mul_one] using
        (((hasDerivAt_id' t).add_const (0 * x 2)).const_mul (l : ℝ)).add_const ⟪ξ, x⟫_ℝ
    have hd := (hlin.ofReal_comp.const_mul Complex.I).cexp.mul_const (f l ξ)
    simp only [F,D,phaseIntegrand_section,g,cis]
    convert hd using 1; simp only [mul_assoc,Complex.ofReal_intCast]
  have hInt : HasDerivAt (fun t => ∫ p, F t p ∂phaseFrequencyMeasure)
      (∫ p, D θ p ∂phaseFrequencyMeasure) θ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := D) (s := univ) univ_mem
      (.of_forall fun t => (phaseIntegrand_measurable 0 t f hf x).aestronglyMeasurable)
      (phaseIntegrand_integrable 0 θ x hf hI) (phaseIntegrand_measurable 0 θ g hgm x).aestronglyMeasurable
      (.of_forall fun p t _ => ?_) hDom (.of_forall fun p t _ => hDeriv p t)).2
    exact (norm_phaseIntegrand 0 t g x p).trans_le (hG p)
  simpa only [evalMode_eq_phaseFrequencyIntegral 0 _ x hf hI,
    evalMode_eq_phaseFrequencyIntegral 0 θ x hgm hGI,F,D,g] using
    hInt.const_mul (auxFourierNormalization : ℂ)

private def envelopePhasePath (i : Index) (θ : ℝ) (r : ℝ) : ℝ :=
  Fin.cases (θ + r) (fun _ => θ) i

private def envelopeSpacePath (ε : ℝ) (i : Index) (x : Space3) (r : ℝ) : Space3 :=
  Fin.cases x (fun j => x + r • (ε • axis j)) i

private theorem hasDerivAt_evalMode_envelope {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    (h : modeSourceNorm 1 1 f < ∞) (ε : ℝ) (i : Index) (θ : ℝ) (x : Space3) :
    HasDerivAt (fun r => (evalMode 0 f (envelopePhasePath i θ r) (envelopeSpacePath ε i x r)).re)
      (evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some i) f) θ x).re 0 := by
  induction i using Fin.cases with
  | zero =>
      have hp : HasDerivAt (fun r : ℝ => θ + r) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add θ
      have houter : HasDerivAt (fun t => evalMode 0 f t x)
          (evalMode 0 (fun l ξ => (Complex.I * (l : ℂ)) * f l ξ) θ x) (θ + 0) := by
        rw [add_zero]
        exact hasDerivAt_evalMode_angular hf h θ x
      have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (houter.scomp 0 hp)
      have hEnv : cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some (0 : Index)) f =
          fun (l : ℤ) (ξ : Space3) => (Complex.I * (l : ℂ)) * f l ξ := by
        ext l ξ
        simp only [cylinderEnvelopeDifferentiated, Fin.prod_univ_one]
        rfl
      change HasDerivAt (fun r => (evalMode 0 f (θ + r) x).re)
        ((1 : ℝ) • evalMode 0 (fun l ξ => (Complex.I * (l : ℂ)) * f l ξ) θ x).re 0 at hd
      simpa only [envelopePhasePath, envelopeSpacePath, Fin.cases_zero, hEnv, one_smul] using hd
  | succ i =>
      have hI := phaseFrequencyIntegrable_of_modeNorm hf
        ((modeSourceNorm_order_mono (Nat.zero_le 1) 1 f).trans_lt h)
      have hm := phaseFrequency_firstMoment 0 hf h
      have hD := ((contDiff_one_evalMode 0 θ hf hI hm).differentiable one_ne_zero x).hasFDerivAt
      have hL := (Complex.reCLM.hasFDerivAt.comp x hD).hasLineDerivAt (v := ε • axis i)
      have he := fderiv_evalMode_apply_axis 0 θ x i hf hI hm
      have hEnv : cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some i.succ) f =
          fun l ξ => (ε : ℂ) * phaseModeDerivative 0 i f l ξ :=
        (show _ = envelopeDerivative ε i.succ f by
          ext l ξ
          simp only [cylinderEnvelopeDifferentiated,Fin.prod_univ_one,envelopeDerivative]).trans
          (envelopeDerivative_space ε i f)
      simp only [envelopePhasePath,envelopeSpacePath,Fin.cases_succ,hEnv,evalMode_const_mul]
      unfold HasLineDerivAt at hL
      simpa only [ContinuousLinearMap.comp_apply,Function.comp_apply,map_smul,he,Complex.reCLM_apply,
        Complex.real_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        using hL

private theorem modeSourceNorm_undividedCoefficient_one_lt_top {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s : ℕ) (hs : 0 < s) (A : ReducedComponent → HarmonicLp 1)
    (k : Option ReducedCoefficient) :
    modeSourceNorm 1 1 (fun l ξ => cylinderUndividedCoefficient P M s A k (l,ξ)) < ∞ := by
  have h (a : HarmonicLp 1) : modeSourceNorm 1 1 (fun l ξ => normalizedCylinderCoefficient s a (l,ξ)) < ∞ := by
    rw [modeSourceNorm_congr_ae (cylinder_ae_section (normalizedCylinderCoefficient_ae s a)),
      modeSourceNorm_const_mul]
    exact ENNReal.mul_lt_top enorm_lt_top
      (((modeSourceNorm_order_mono hs 1 (sourceDensity s a)).trans_eq
        (modeSourceNorm_sourceDensity s a)).trans_lt enorm_lt_top)
  cases k
  · exact h _
  · exact h _

/-- The physical first envelope derivative of each exact Taylor coefficient
has a uniform analytic price times the same derivative of the real
configuration. The angular row uses the phase derivative itself, with
no ordinary spatial term or factor of the lifted carrier. -/
theorem exists_cylinderUndividedCoefficient_envelope_price (c : Constants) (k : Option ReducedCoefficient) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) (A : ReducedComponent → HarmonicLp 1),
      0 < s → P.Fits s A → M.Fits s A →
      (∀ j, ModeConjugateSymmetric (sourceDensity s (A j))) →
      ∀ (ε : ℝ) (i : Index) (θ : ℝ) (x : Space3),
      let z t y j := (evalMode 0 (sourceDensity s (A j)) t y).re
      ‖z θ x‖ < δ →
      (∀ t y l, z t y ∈ eball (0 : ReducedComponent → ℝ) (P.radius l)) →
      (∀ t y, z t y ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
      ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some i)
        (fun l ξ => cylinderUndividedCoefficient P M s A k (l,ξ))) θ x).re‖ ≤
      K * ‖fun j => (evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some i)
        (sourceDensity s (A j))) θ x).re‖ := by
  obtain ⟨δ,K,hδ,hK,hRead⟩ := exists_hasDerivAt_cylinderUndividedCoefficient_readout_bound c k
  refine ⟨δ,K,hδ,hK,?_⟩
  intro P M s A hs hP hM hReal ε i θ x z hZ hRad hRadM
  let θr := envelopePhasePath i θ
  let xr := envelopeSpacePath ε i x
  let v j := (evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some i)
    (sourceDensity s (A j))) θ x).re
  have hθ : θr 0 = θ := by induction i using Fin.cases <;> simp [θr,envelopePhasePath]
  have hx : xr 0 = x := by induction i using Fin.cases <;> simp [xr,envelopeSpacePath]
  have hz : HasDerivAt (fun r => z (θr r) (xr r)) v 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    apply hasDerivAt_evalMode_envelope (sourceDensity_measurable s (A j))
    exact ((modeSourceNorm_order_mono hs 1 (sourceDensity s (A j))).trans_eq
      (modeSourceNorm_sourceDensity s (A j))).trans_lt enorm_lt_top
  have hSmall : ‖z (θr 0) (xr 0)‖ < δ := by rwa [hθ,hx]
  have hFits : ∀ᶠ r in 𝓝 (0 : ℝ), P.Fits s A ∧ M.Fits s A ∧
      (∀ l, z (θr r) (xr r) ∈ eball (0 : ReducedComponent → ℝ) (P.radius l)) ∧
      z (θr r) (xr r) ∈ eball (0 : ReducedComponent → ℝ) M.radius ∧
      ∀ j, evalMode 0 (sourceDensity s (A j)) (θr r) (xr r) = (z (θr r) (xr r) j : ℂ) :=
    Eventually.of_forall fun r => ⟨hP,hM,hRad (θr r) (xr r),hRadM (θr r) (xr r),
      fun j => evalMode_eq_ofReal_re (hReal j) (θr r) (xr r)⟩
  obtain ⟨_,d,hD,hBound⟩ := hRead P M s 0 (fun _ => A) θr xr
    (fun r => z (θr r) (xr r)) 0 v hSmall hz hFits
  have hf (l : ℤ) : Measurable (fun ξ => cylinderUndividedCoefficient P M s A k (l,ξ)) :=
    (Lp.stronglyMeasurable (cylinderUndividedCoefficient P M s A k)).measurable.comp
      (measurable_const.prodMk measurable_id)
  have hExact := hasDerivAt_evalMode_envelope hf (modeSourceNorm_undividedCoefficient_one_lt_top P M s hs A k)
    ε i θ x
  rw [hExact.unique hD]
  exact hBound

end QG.Scalar.Geometry.AuxiliaryPrice
