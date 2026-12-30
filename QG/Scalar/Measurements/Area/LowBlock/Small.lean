import QG.Scalar.Measurements.Area.LowBlock.PairSquare
import QG.Scalar.Measurements.Area.Synthesis.PhysicalWhiteColumn
import QG.Scalar.Measurements.Area.Modular.AreaWickScaledAffine

/-! Uniform smallness of the physical two-slot kernel, for all white
inputs in the infrared mask, including its infinite angular part. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.LowBlock

open ScalarModel Boson Boson.Removal Synthesis QG.Scalar.Laboratory
open private areaWick_bare_pair from QG.Scalar.Measurements.Area.Modular.AreaWickScaledAffine
open private frame_normAmp from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {c : Constants} {L θ : ℝ}

def scaledKernel (a : Shear c) (hL : 0 < L) (d : realFrameSpace) : WhiteBilinear :=
  let D := (dilationFrame hL).toContinuousLinearEquiv.toContinuousLinearMap
  (6 * L : ℝ) • (a.A (D d)).bilinearComp D D

theorem scaledKernel_apply (a : Shear c) (hL : 0 < L) (d u v : realFrameSpace) :
    scaledKernel a hL d u v = scaledShear a hL d u v := rfl

theorem scaledKernel_inner (a : Shear c) (hL : 0 < L) (d u v : realFrameSpace) :
    ⟪scaledShearVector a hL d u,v⟫_ℝ = scaledKernel a hL d u v := riesz_apply _ _

private theorem riesz_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E →L[ℝ] ℝ) : ‖riesz f‖ = ‖f‖ :=
  (InnerProductSpace.toDual ℝ E).symm.norm_map f

theorem scaledKernel_vector_bound (a : Shear c) (hL : 0 < L) (d u : realFrameSpace)
    {b : WhiteBasis} {C : ℝ} (h : SquareBound b (scaledKernel a hL d) C) :
    ‖scaledShearVector a hL d u‖ ≤ C * ‖u‖ := by
  exact (riesz_norm (scaledKernel a hL d u)).trans_le (h.apply_le u)

theorem scaledKernel_full (a : Shear c) (hL : 0 < L) (b : WhiteBasis) (d : realFrameSpace) :
    SquareBound b (scaledKernel a hL d) (6*L * (Real.sqrt (contractionCost a.C / 2^a.cut.first) * ‖d‖)) := by
  let D := (dilationFrame hL).toContinuousLinearEquiv.toContinuousLinearMap
  have hD : ‖D‖ ≤ 1 := D.opNorm_le_bound zero_le_one (fun x => by
    rw [one_mul]; exact ((dilationFrame hL).norm_map x).le)
  have hA := a.hs b (D d)
  have h : SquareBound b (a.A (D d)) (Real.sqrt (contractionCost a.C / 2^a.cut.first) * ‖d‖) := by
    refine ⟨by positivity,hA.1,hA.2.trans_eq ?_⟩
    rw [mul_pow,Real.sq_sqrt (div_nonneg (contractionCost_nonneg _) (by positivity)),
      show ‖D d‖ = ‖d‖ from (dilationFrame hL).norm_map d]
  have hs := (h.comp hD hD).smul (6*L)
  rw [one_mul,one_mul,abs_of_pos (show 0 < 6*L by positivity)] at hs
  exact hs

private theorem ball_moment {f : Amp} (hf : Amplitude f)
    (h : ∀ᵐ k ∂volume, 1 < ‖k‖ → f k = 0) :
    X 2 f ∧ ∀ i, (∫ k : Space3, (1 + ‖k‖)^3 * ‖f k i‖^2) ≤ 8 * normAmp f ^ 2 := by
  have hg (k : Space3) : bracket k ^ 2 = 1 + ‖k‖^2 := Real.sq_sqrt (by positivity)
  constructor
  · constructor
    · intro i
      have hm : AEStronglyMeasurable (fun k => xWeight 2 f k i) volume := by
        exact (show Continuous (fun k : Space3 => bracket k ^ 2) by
          dsimp [bracket]; fun_prop).aestronglyMeasurable.smul (hf.1 i).aestronglyMeasurable
      refine ((hf.1 i).const_smul (2 : ℝ)).mono hm ?_
      filter_upwards [h] with k hk
      change ‖(bracket k ^ 2) • f k i‖ ≤ ‖(2 : ℝ) • f k i‖
      rcases le_or_gt ‖k‖ 1 with h₁ | h₁
      · rw [norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _),
          Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),hg]
        exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg k]) (norm_nonneg _)
      · simp [hk h₁]
    · filter_upwards [hf.2] with k hk
      exact screen_smul ((bracket k ^ 2 : ℝ) : ℂ) hk
  · intro i
    have hM := ((hf.1 i).integrable_norm_pow (by decide)).const_mul (8 : ℝ)
    have hle : ∀ᵐ k ∂volume, (1 + ‖k‖)^3 * ‖f k i‖^2 ≤ 8 * ‖f k i‖^2 := by
      filter_upwards [h] with k hk
      rcases le_or_gt ‖k‖ 1 with h₁ | h₁
      · exact mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ (by positivity) (show 1 + ‖k‖ ≤ 2 by linarith) 3).trans_eq (by norm_num))
          (sq_nonneg _)
      · simp [hk h₁]
    have hi : Integrable (fun k : Space3 => (1 + ‖k‖)^3 * ‖f k i‖^2) :=
      hM.mono' (((continuous_const.add continuous_norm).pow 3).aestronglyMeasurable.mul
        ((hf.1 i).aestronglyMeasurable.norm.pow 2))
        (hle.mono fun _ hk => by rw [Real.norm_of_nonneg (by positivity)]; exact hk)
    refine (integral_mono_ae hi hM hle).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (component_sq_le i hf) (by norm_num)

private theorem restricted_lab (a : Shear c) :
    ∃ C > (0 : ℝ), ∀ {θ : ℝ}, 1 ≤ θ → ∀ d : realFrameSpace,
      (∀ᵐ k ∂volume, 1/θ < ‖k‖ → frameRep d k = 0) → ∀ b : WhiteBasis,
      SquareBound b (a.A d) (C * Real.sqrt ((1 + Real.log θ)^5) / θ * ‖d‖) := by
  obtain ⟨K,hK,hKer⟩ := areaWick_actual_outgoing_halfEnergy a
  let n : ℝ := Fintype.card (Spins 3)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨n * Real.sqrt (K*8), by positivity, ?_⟩
  intro θ hθ d hd b
  have ht := zero_lt_one.trans_le hθ
  let f := dilate θ⁻¹ (frameRep d)
  have hf : Amplitude f := dilate_valid (inv_pos.mpr ht) (frameRep_real d).1
  have hs : ∀ᵐ k ∂volume, 1 < ‖k‖ → f k = 0 := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      (inv_ne_zero ht.ne')).ae hd] with k hk h
    have hv : 1/θ < ‖θ⁻¹ • k‖ := by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr ht.le),one_div]
      exact lt_mul_of_one_lt_right (inv_pos.mpr ht) h
    funext i
    simp [f,dilate,hk hv]
  have hfn : normAmp f = ‖d‖ := by
    unfold normAmp f
    rw [dilate_pair (inv_pos.mpr ht)]
    exact frame_normAmp _
  obtain ⟨hx,hm⟩ := ball_moment hf hs
  obtain ⟨F,he,hF⟩ := hKer hθ d hx
  let U := (dilationFrame ht).toContinuousLinearEquiv.toContinuousLinearMap
  let V := (dilationFrame ht).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let B := (a.A d).bilinearComp U U
  let R := Real.sqrt (K*8) * Real.sqrt ((1 + Real.log θ)^5) / θ * ‖d‖
  have hV : ‖V‖ ≤ 1 := V.opNorm_le_bound zero_le_one (fun x => by
    rw [one_mul]; exact ((dilationFrame ht).symm.norm_map x).le)
  have hR : 0 ≤ K*(1 + Real.log θ)^5/θ^2 := by positivity [Real.log_nonneg hθ]
  have hprice (i : Spins 3) : MemLp (F i) 2 volume ∧ (∫ p, ‖F i p‖^2) ≤ R^2 := by
    obtain ⟨hW,hB⟩ := hF i false
    have h₀ := areaWick_bare_pair hW
    refine ⟨h₀,?_⟩
    have h' := (integral_mono (h₀.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
      (hW.integrable_norm_pow (by decide)) (fun p => show ‖F i p‖^2 ≤
        ‖Real.sqrt (1 + ‖p.1‖) • F i p‖^2 from by
          rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
            Real.sq_sqrt (by positivity)]
          exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))))
    refine (h'.trans hB).trans
      ((mul_le_mul_of_nonneg_left (hm (i 0)) hR).trans_eq ?_)
    dsimp only [R]
    rw [hfn,mul_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity [Real.log_nonneg hθ])]
    ring
  have hb : SquareBound b B (n*R) := by
    refine square_of_planes b (show 0 ≤ R by unfold R; positivity)
      F (fun i => i 1) (fun i => i 2) hprice (fun u v => ?_)
    have hh := he u v
    change (a.form d).B (U u) (U v) = _ at hh
    rw [a.form_B] at hh
    exact mul_left_cancel₀ (by norm_num : (3 : ℝ) ≠ 0) hh
  have hs' := hb.comp hV hV
  rw [one_mul,one_mul] at hs'
  rw [show n * Real.sqrt (K * 8) * Real.sqrt ((1 + Real.log θ)^5) / θ * ‖d‖ = n*R by
    unfold R; ring]
  apply hs'.congr
  intro u v
  change a.A d ((dilationFrame ht) ((dilationFrame ht).symm u))
    ((dilationFrame ht) ((dilationFrame ht).symm v)) = _
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The uniform infrared cost uses the actual physical form in all
three slots. The logarithm comes from the original dyadic cutoff. -/
theorem scaledKernel_infrared (a : Shear c) :
    ∃ C > (0 : ℝ), ∀ {L β : ℝ} (hL : 0 < L), 0 < β → β ≤ L →
      ∀ d : realFrameSpace, (∀ᵐ k ∂volume, β < ‖k‖ → frameRep d k = 0) → ∀ b : WhiteBasis,
      SquareBound b (scaledKernel a hL d) (C * β * Real.sqrt ((1 + Real.log (L/β))^5) * ‖d‖) := by
  obtain ⟨C,hC,hc⟩ := restricted_lab a
  refine ⟨6*C, by positivity,?_⟩
  intro L β hL hβ hBL d hd b
  let D := (dilationFrame hL).toContinuousLinearEquiv.toContinuousLinearMap
  have hD : ‖D‖ ≤ 1 := D.opNorm_le_bound zero_le_one (fun x => by
    rw [one_mul]; exact ((dilationFrame hL).norm_map x).le)
  have hs : ∀ᵐ k ∂volume, 1/(L/β) < ‖k‖ → frameRep (D d) k = 0 := by
    filter_upwards [dilationFrame_rep hL d,
      (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hd] with k hk h h₀
    have ht : β < ‖L • k‖ := by
      rw [norm_smul_of_nonneg hL.le,mul_comm]
      rw [one_div,inv_div] at h₀
      exact (div_lt_iff₀ hL).mp h₀
    change frameRep (dilationFrame hL d) k = _
    rw [hk]
    funext i
    simp [dilate,h ht]
  have h := ((hc ((one_le_div hβ).mpr hBL) (D d) hs b).comp hD hD).smul (6*L)
  rw [one_mul,one_mul,abs_of_pos (show 0 < 6 * L by positivity),
    show ‖D d‖ = ‖d‖ from (dilationFrame hL).norm_map d] at h
  exact h.mono (by field_simp; exact le_of_eq (by ring))

end QG.Scalar.Measurements.Area.LowBlock
