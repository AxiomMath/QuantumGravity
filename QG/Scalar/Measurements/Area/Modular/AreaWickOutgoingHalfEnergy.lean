import QG.Scalar.Measurements.Area.Modular.AreaWickScaledContraction

/-! The half-energy price on the two outgoing momenta of the actual Wick pair. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Fields

namespace QG.Scalar.Laboratory

open private firstLeg_apply planeCycle from QG.Boson.Removal.Spin
open private areaWick_label_thirdMoment from QG.Scalar.Measurements.Area.Modular.AreaWickScaledContraction

/-- The exact rescaled first-leg contraction in the two original outgoing
momenta with the ordinary half form weight on one of those momenta. -/
def areaWickOutgoingHalfEnergy (L : ℝ) (K : Shell 3 → ℂ) (f : Amp)
    (a : Component) (second : Bool) (q : Space3 × Space3) : ℂ :=
  Real.sqrt (1 + ‖if second then q.2 else q.1‖) •
    firstLeg a (rareReturn_dilatedShell L K) f q

/-- The fibre estimate is unchanged under the volume-preserving cycle
from the incoming chart to the original two outgoing momenta. -/
theorem areaWick_outgoing_halfEnergy_bound (cut : ShearCut) {C : ℝ} (hC : 0 ≤ C)
    {K : Shell 3 → Spins 3 → ℂ} (hMeas : ∀ a, Measurable (fun k => K k a))
    (hK : ∀ k a, ‖K k a‖ ≤ C * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖))
    (hZero : ∀ k a, cut.weight k = 0 → K k a = 0)
    {L : ℝ} (hL : 1 ≤ L) {f : Amp} (hf : Amplitude f) (h₂ : X 2 f)
    (a : Spins 3) (second : Bool) :
    let F := areaWickOutgoingHalfEnergy L (fun k => K k a) f (a 0) second
    MemLp F 2 volume ∧
      (∫ q, ‖F q‖^2) ≤
        (24576 * Real.pi * C^2 * (2 * 9^5 * (1 + Real.log L)^5 / L^2)) *
          ∫ k : Space3, (1 + ‖k‖)^3 * ‖f k (a 0)‖^2 := by
  dsimp only
  let F := areaWickOutgoingHalfEnergy L (fun k => K k a) f (a 0) second
  let j : Fin 3 := if second then 2 else 1
  have hT : MeasurePreserving planeCycle (volume : Measure (Space3 × Space3)) volume :=
    plane_pair 1 2 (by decide)
  have hF : AEStronglyMeasurable F volume := by
    have hWeight : Continuous (fun q : Space3 × Space3 =>
        Real.sqrt (1 + ‖if second then q.2 else q.1‖)) := by
      cases second <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    exact hWeight.aestronglyMeasurable.smul
      (firstLeg_meas _ (rareReturn_dilatedShell_measurable L (hMeas a)) hf)
  have hSq : (fun q => ‖F (planeCycle q)‖^2) = areaWickScaledColumn L K f a j := by
    funext q
    have hp : -q.2 - (-q.1 - q.2) = q.1 := by abel
    have hTriple : (![q.1, q.2, -q.1 - q.2] : Shell 3) = planeTriple q := rfl
    change (‖Real.sqrt (1 + ‖if second then -q.1 - q.2 else q.2‖) •
      firstLeg (a 0) (rareReturn_dilatedShell L (fun k => K k a)) f (q.2, -q.1-q.2)‖ : ℝ)^2 = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity), firstLeg_apply]
    simp only [hp, hTriple, areaWickScaledColumn]
    cases second <;> rfl
  obtain ⟨hi, hb⟩ := areaWick_scaled_column_bound cut hC hMeas hK hZero hL hf a
    (areaWick_label_thirdMoment hf h₂ _) j
  refine ⟨(memLp_two_iff_integrable_sq_norm hF).mpr ?_, ?_⟩
  · apply (hT.integrable_comp_emb planeCycle.measurableEmbedding).mp
    change Integrable (fun q => ‖F (planeCycle q)‖^2)
    rwa [hSq]
  · calc
      _ = ∫ q, ‖F (planeCycle q)‖^2 := (hT.integral_comp' _).symm
      _ ≤ _ := hSq ▸ hb

/-- The pulled-back physical Wick quadratic has the half-energy bound on
each outgoing slot of its exact spin kernel. The incident vector is the
original shift in comoving coordinates. -/
theorem areaWick_actual_outgoing_halfEnergy {c : Constants} (A : Shear c) :
    ∃ D > (0 : ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) (d : realFrameSpace),
      let f := dilate L⁻¹ (frameRep d)
      X 2 f →
      ∃ F : Spins 3 → (Space3 × Space3) → ℂ,
        (∀ u v : realFrameSpace,
          ((A.form d).quadraticPart.pullback (dilationFrame (zero_lt_one.trans_le hL))).B u v =
            3 * ∑ a : Spins 3, (∫ q, F a q * frameRep u q.1 (a 1) * frameRep v q.2 (a 2)).re) ∧
        ∀ a (second : Bool),
          let G := fun q : Space3 × Space3 => Real.sqrt (1 + ‖if second then q.2 else q.1‖) • F a q
          MemLp G 2 volume ∧
            (∫ q, ‖G q‖^2) ≤ D * (1 + Real.log L)^5 / L^2 *
              ∫ k : Space3, (1 + ‖k‖)^3 * ‖f k (a 0)‖^2 := by
  obtain ⟨C, K, hC, hMeas, _, hK, _, hZero, hEval⟩ := rareReturn_supported_shear A
  refine ⟨24576 * Real.pi * C^2 * (2 * 9^5), by positivity [Real.pi_pos], ?_⟩
  intro L hL d
  dsimp only
  intro h₂
  have hL₀ := zero_lt_one.trans_le hL
  let f := dilate L⁻¹ (frameRep d)
  let F (a : Spins 3) := firstLeg (a 0) (rareReturn_dilatedShell L (fun k => K k a)) f
  have hf : Amplitude f := dilate_valid (inv_pos.mpr hL₀) (frameRep_real d).1
  refine ⟨F, ?_, ?_⟩
  · intro u v
    change (A.form d).B (dilationFrame hL₀ u) (dilationFrame hL₀ v) = _
    rw [A.form_B, hEval, Complex.re_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => congrArg Complex.re
      (rareReturn_dilated_pair_symbol hL₀ (fun k => K k a) (a 0) (a 1) (a 2) (frameRep d) u v)
  · intro a second
    obtain ⟨hi, hb⟩ := areaWick_outgoing_halfEnergy_bound A.cut hC.le hMeas hK hZero hL hf h₂ a second
    refine ⟨hi, hb.trans_eq ?_⟩
    ring

end QG.Scalar.Laboratory
