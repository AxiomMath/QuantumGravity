import QG.ScalarModel.LabEnclosures
import QG.Boson.AmpSpace

/-! Fourier norms of a bounded multiplier on an aperture component. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Laboratory
open ScalarModel

private theorem scoreAffine_measurePreserving {b : ℝ} (hb : 0 < b) (q : Space3) :
    MeasurePreserving (fun k => b⁻¹ • (k + q)) (volume : Measure Space3)
      (ENNReal.ofReal (b ^ 3) • volume) := by
  let D : Space3 → Space3 := fun k => b⁻¹ • k
  let T : Space3 → Space3 := fun k => k + q
  have hD : Measurable D := measurable_const_smul _
  have hT : MeasurePreserving T (volume : Measure Space3) volume :=
    measurePreserving_add_right volume q
  refine ⟨hD.comp hT.measurable, ?_⟩
  change Measure.map (D ∘ T) volume = _
  rw [← Measure.map_map hD hT.measurable, hT.map_eq]
  dsimp [D]
  rw [Measure.map_addHaar_smul volume (inv_ne_zero hb.ne'), finrank_euclideanSpace_fin,
    inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hb.le _)]

/-- Translating and dilating the argument of a Fourier component gives the
square root of its three-dimensional Jacobian in the Lebesgue L² norm. -/
theorem scoreAffine_eLpNorm_two {f : Space3 → ℂ} (hf : AEStronglyMeasurable f volume)
    {b : ℝ} (hb : 0 < b) (q : Space3) :
    eLpNorm (fun k => f (b⁻¹ • (k + q))) 2 volume =
      ENNReal.ofReal (b ^ (3/2 : ℝ)) * eLpNorm f 2 volume := by
  have hT := scoreAffine_measurePreserving hb q
  rw [show (fun k => f (b⁻¹ • (k + q))) = f ∘ (fun k => b⁻¹ • (k + q)) from rfl,
    eLpNorm_comp_measurePreserving (hf.smul_measure _) hT,
    eLpNorm_smul_measure_of_ne_top (by norm_num) f _ hf]
  have hpow : (ENNReal.ofReal (b ^ 3)) ^ ((1 / (2 : ℝ≥0∞)).toReal) =
      ENNReal.ofReal (b ^ (3/2 : ℝ)) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hb.le _) (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    norm_num
  rw [hpow]
  rfl

/-- An L² component whose shifted and dilated support lies in a ball has
the indicated L² and L¹ bounds after multiplication. -/
theorem scoreMultiplier_norms {f M : Space3 → ℂ} {b C R : ℝ} (q : Space3)
    (hb : 0 < b) (hf : MemLp f 2 volume) (hM : AEStronglyMeasurable M volume)
    (hs : ∀ k, f (b⁻¹ • (k + q)) ≠ 0 → ‖k‖ ≤ R)
    (hC : ∀ k, f (b⁻¹ • (k + q)) ≠ 0 → ‖M k‖ ≤ C) :
    let g := fun k => M k * f (b⁻¹ • (k + q))
    let B := ENNReal.ofReal C * ENNReal.ofReal (b ^ (3/2 : ℝ)) * eLpNorm f 2 volume
    eLpNorm g 2 volume ≤ B ∧
    eLpNorm g 1 volume ≤ B * volume (Metric.closedBall (0 : Space3) R) ^ (1/2 : ℝ) := by
  let F : Space3 → ℂ := fun k => f (b⁻¹ • (k + q))
  let g : Space3 → ℂ := fun k => M k * F k
  let s := Metric.closedBall (0 : Space3) R
  have hT := scoreAffine_measurePreserving hb q
  have hF : AEStronglyMeasurable F volume :=
    (hf.aestronglyMeasurable.smul_measure _).comp_measurePreserving hT
  have hg : AEStronglyMeasurable g volume := hM.mul hF
  have hs' : Function.support g ⊆ s := by
    intro k hk
    have hk' : F k ≠ 0 := fun h => hk (by simp [g, h])
    simpa only [s, Metric.mem_closedBall, dist_zero_right] using hs k hk'
  have hbound : ∀ᵐ k ∂volume, ‖g k‖ ≤ C * ‖F k‖ := by
    exact Eventually.of_forall fun k => by
      by_cases hk : F k = 0
      · simp [g, hk]
      · rw [show g k = M k * F k from rfl, norm_mul]
        exact mul_le_mul_of_nonneg_right (hC k hk) (norm_nonneg _)
  have h₂ := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hg hbound 2
  rw [show F = _ from rfl, scoreAffine_eLpNorm_two hf.aestronglyMeasurable hb q,
    ← mul_assoc] at h₂
  refine ⟨h₂, ?_⟩
  have h₁ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (hg.restrict (s := s))
  rw [eLpNorm_restrict_eq_of_support_subset hg hs', eLpNorm_restrict_eq_of_support_subset hg hs',
    Measure.restrict_apply_univ] at h₁
  have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1/2 : ℝ) := by norm_num
  rw [hexp] at h₁
  change eLpNorm g 1 volume ≤
    ENNReal.ofReal C * ENNReal.ofReal (b ^ (3/2 : ℝ)) * eLpNorm f 2 volume *
      volume s ^ (1/2 : ℝ)
  refine h₁.trans ?_
  gcongr

private theorem component_eLpNorm_le_normAmp {f : Amp} (hf : Amplitude f) (a : Component) :
    eLpNorm (fun k => f k a) 2 volume ≤ ENNReal.ofReal (normAmp f) := by
  open QG.Boson in
  calc
    eLpNorm (fun k => f k a) 2 volume ≤ eLpNorm (packFrame f) 2 volume :=
      eLpNorm_mono (hf.1 a).aestronglyMeasurable
        (fun k => PiLp.norm_apply_le (packFrame f k) a)
    _ = ‖ampLp f‖ₑ := by
      rw [Lp.enorm_def, ampLp, dite_eq_left hf]
      exact (eLpNorm_congr_ae (packFrame_memLp f hf).coeFn_toLp).symm
    _ = ENNReal.ofReal (normAmp f) := by rw [← ofReal_norm, ampLp_norm hf]

open ScalarModel.Lab

/-- Normalization of an aperture mode bounds every component by one in L².
Its demodulated Fourier support is the ball of the aperture's radius. -/
theorem apertureComponent_multiplier_norms {c : Constants} {x : Realized c}
    {w : Field x} {j d : ℕ} (Z : Aperture w j d) (i : Fin d) (a : Component) (z : ℂ)
    {M : Space3 → ℂ} {C : ℝ} (hM : AEStronglyMeasurable M volume)
    (hC : let b := physicalS j * c.length
          let q := (tone (Z.tag i) * physicalS j * carrier j) • axis 2
          ∀ k, Z.f i (b⁻¹ • (k + q)) a ≠ 0 → ‖M k‖ ≤ C) :
    let b := physicalS j * c.length
    let q := (tone (Z.tag i) * physicalS j * carrier j) • axis 2
    let g := fun k => M k * (z * Z.f i (b⁻¹ • (k + q)) a)
    let B := ENNReal.ofReal C * ENNReal.ofReal (b ^ (3/2 : ℝ)) * ‖z‖ₑ
    eLpNorm g 2 volume ≤ B ∧
    eLpNorm g 1 volume ≤ B * volume (Metric.closedBall (0 : Space3) Z.R) ^ (1/2 : ℝ) := by
  let b := physicalS j * c.length
  let q := (tone (Z.tag i) * physicalS j * carrier j) • axis 2
  let f := fun k => Z.f i k a
  let F := fun k => z * f k
  have hb : 0 < b := mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have hA : Amplitude (Z.f i) := (Z.finite.2 i).1.1
  have hf : MemLp f 2 volume := hA.1 a
  have hF : MemLp F 2 volume := hf.const_smul z
  have hs (k : Space3) (hk : F (b⁻¹ • (k + q)) ≠ 0) : ‖k‖ ≤ Z.R := by
    have hn : f (b⁻¹ • (k + q)) ≠ 0 := fun h => hk (by simp only [F, h, mul_zero])
    have hsupport : b⁻¹ • (k + q) ∈ Function.support (Z.f i) :=
      fun h => hn (congrFun h a)
    have hr := ((Z.finite.2 i).2 _ hsupport).1
    change ‖b • (b⁻¹ • (k + q)) - q‖ ≤ Z.R at hr
    rwa [smul_inv_smul₀ hb.ne', add_sub_cancel_right] at hr
  have hC' (k : Space3) (hk : F (b⁻¹ • (k + q)) ≠ 0) : ‖M k‖ ≤ C :=
    hC k (fun h => by
      change f (b⁻¹ • (k + q)) = 0 at h
      exact hk (by simp only [F, h, mul_zero]))
  have hone : normAmp (Z.f i) = 1 := by simp [normAmp, Z.basis]
  have hnorm : eLpNorm F 2 volume ≤ ‖z‖ₑ := by
    change eLpNorm (z • f) 2 volume ≤ _
    rw [eLpNorm_const_smul]
    calc
      _ ≤ ‖z‖ₑ * ENNReal.ofReal (normAmp (Z.f i)) :=
        by gcongr; exact component_eLpNorm_le_normAmp hA a
      _ = _ := by simp [hone]
  obtain ⟨h₂, h₁⟩ := scoreMultiplier_norms q hb hF hM hs hC'
  have hB : ENNReal.ofReal C * ENNReal.ofReal (b ^ (3/2 : ℝ)) * eLpNorm F 2 volume ≤
      ENNReal.ofReal C * ENNReal.ofReal (b ^ (3/2 : ℝ)) * ‖z‖ₑ := by gcongr
  refine ⟨h₂.trans hB, h₁.trans ?_⟩
  gcongr

end QG.Scalar.Laboratory
