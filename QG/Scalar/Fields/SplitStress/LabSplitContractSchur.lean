import QG.Scalar.Fields.SplitStress.LabSplitContractFlight
import QG.Scalar.Fields.SplitStress.LabSplitSchur

/-! Schur marginals of the averaged Wick contraction with opposite open signs. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal
open private schur_marginal from QG.Scalar.Fields.SplitStress.LabSplitSchur

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem contractSchurMomentum {e b : Bool} (he : e ≠ b) (k l : Space3) :
    -(reflectLeg e k) - reflectLeg b l = if e then k - l else l - k := by
  cases e <;> cases b <;> simp_all [reflectLeg, sub_eq_add_neg, add_comm]

/-- The absolute row and column integrals of the limiting mixed contraction
are bounded by the same inverse-cube price on Lebesgue measure. -/
theorem labSplitContractAverage_schur {c : Constants} {cut : ShearCut}
    {K : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 < C)
    (hK : ∀ s, Measurable fun k => K k s)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0) (R : Smoothing) :
    ∃ D ≥ (0 : ℝ), ∀ (ρ : ℝ), 0 < ρ → ∀ (r : Space3) (h : Mat3), h.PosDef →
      (∀ x y, |h x y - (1 : Mat3) x y| ≤ 3 / 16) →
      ∀ (i j : Index) (s t : Spins 3) (e b a : Bool), e ≠ b →
        let G := labSplitContractAverage c K h i j s t e b a R ρ r
          (fun _ => (labSplitFourierNormalization : ℂ))
        (∀ k, Integrable (fun l => ‖G (k, l)‖) volume ∧
          (∫ l, ‖G (k, l)‖) ≤ D * ρ^(-3 : ℤ)) ∧
        (∀ k, Integrable (fun l => ‖G (l, k)‖) volume ∧
          (∫ l, ‖G (l, k)‖) ≤ D * ρ^(-3 : ℤ)) := by
  obtain ⟨A, hA, hMode⟩ := labSplitWickContract_bound (c := c) hC hlog hzero hK
  let F (z : Space3) := A * ‖labSplitNormalizedProfile R z‖
  have hTransform : Integrable (transform R.u) volume := by
    rw [← funext (Labels.transformSchwartz_apply R.u)]
    exact (Labels.transformSchwartz R.u).integrable
  have hProfile : Integrable (labSplitNormalizedProfile R) volume := hTransform.div_const _
  have hF : Integrable F volume := hProfile.norm.const_mul A
  let D := ∫ z, F z
  refine ⟨D, integral_nonneg (fun z => mul_nonneg hA (norm_nonneg _)), ?_⟩
  intro ρ hρ r h hh hClose i j s t e b a he G
  let E (z : Space3) := F (ρ • z)
  have hE : Integrable E volume := hF.comp_smul hρ.ne'
  have hMass : (∫ z, E z) = D * ρ^(-3 : ℤ) := by
    change (∫ z, F (ρ • z)) = _
    rw [Measure.integral_comp_smul_of_nonneg volume F ρ (hR := hρ.le),
      show Module.finrank ℝ Space3 = 3 from finrank_euclideanSpace_fin, smul_eq_mul]
    exact mul_comm _ _
  have hNorm : 0 ≤ labSplitFourierNormalization := by
    unfold labSplitFourierNormalization
    positivity
  obtain ⟨hWick, hWickBound⟩ := hMode h hh hClose i j s t e b a _ measurable_const
    (fun _ => (Complex.norm_real _).trans_le (Real.norm_of_nonneg hNorm).le)
  let ω (p : MomentumPair) := labSplitLegSign e * ‖p.1‖ + labSplitLegSign b * ‖p.2‖
  let m (p : MomentumPair) := -(reflectLeg e p.1) - reflectLeg b p.2
  have hω : Measurable ω :=
    (measurable_const.mul measurable_fst.norm).add (measurable_const.mul measurable_snd.norm)
  have hm : Measurable m :=
    ((reflectLeg e).measurable.comp measurable_fst).neg.sub
      ((reflectLeg b).measurable.comp measurable_snd)
  have hG : Measurable G :=
    (((labSplitTimeFactor_continuous R hρ).measurable.comp hω).mul
      ((labSplitCenterFactor_continuous R ρ r).measurable.comp hm)).mul hWick
  have hDom (p : MomentumPair) : ‖G p‖ ≤ E (m p) := by
    change ‖(labSplitTimeFactor R ρ (ω p) * labSplitCenterFactor R ρ r (m p)) * _‖ ≤ _
    rw [norm_mul, norm_mul, labSplitCenterFactor, norm_mul, labSplitTranslationPhase_norm, one_mul]
    calc
      _ ≤ ‖labSplitNormalizedProfile R (ρ • m p)‖ * A :=
        mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (labSplitTimeFactor_norm_le_one R hρ _))
          (hWickBound p).2.2.1 (norm_nonneg _) (norm_nonneg _)
      _ = E (m p) := mul_comm _ _
  have marginal {Q : Space3 → ℂ} (hQ : Measurable Q) (k : Space3) (forward : Bool)
      (hQBound : ∀ l, ‖Q l‖ ≤ E (if forward then k - l else l - k)) :
      Integrable (fun l => ‖Q l‖) volume ∧ (∫ l, ‖Q l‖) ≤ D * ρ^(-3 : ℤ) := by
    cases forward
    · exact schur_marginal hQ (hE.comp_sub_right k) hQBound
        ((integral_sub_right_eq_self E k).trans hMass)
    · exact schur_marginal hQ (hE.comp_sub_left k) hQBound
        ((integral_sub_left_eq_self E volume k).trans hMass)
  constructor
  · intro k
    refine marginal (hG.comp (measurable_const.prodMk measurable_id)) k e fun l => ?_
    simpa only [m, contractSchurMomentum he] using hDom (k, l)
  · intro k
    refine marginal (hG.comp (measurable_id.prodMk measurable_const)) k (!e) fun l => ?_
    have hp : ‖G (l, k)‖ ≤ E (if e then l - k else k - l) := by
      simpa only [m, contractSchurMomentum he] using hDom (l, k)
    cases e <;> exact hp

end QG.Scalar.Fields
