import QG.Scalar.Geometry.Normalization.RecenterWhiteSymbol

/-! The integrated two-leg contraction of the exact white symbol. -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Geometry

open ScalarModel Boson Recognition

theorem integral_mul_sqBound {f g : Space3 → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hf₀ : ∀ k, 0 ≤ f k) (hg₀ : ∀ k, 0 ≤ g k) :
    (∫ k, f k * g k) ≤ Real.sqrt (∫ k, f k ^ 2) * Real.sqrt (∫ k, g k ^ 2) := by
  have he : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) volume := he.symm ▸ hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) volume := he.symm ▸ hg
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ hf₀) (ae_of_all _ hg₀) hf' hg'
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using h

set_option maxHeartbeats 1000000 in
private theorem spinTriple_bound_firstLeg
    {K : Shell 3 → ℂ} {M : Space3 → ℝ} {f g h : Amp}
    (a b d : Component) (hK : Measurable K) (hM : MemLp M 2 volume)
    (hM₀ : ∀ k, 0 ≤ M k) (hKM : ∀ k i, ‖K k‖ ≤ M (k i))
    (hf : Amplitude f) (hg : Amplitude g) (hh : Amplitude h) :
    ‖∫ p, spinTriple a b d K f g h p‖ ≤
      normAmp g * normAmp h * ∫ k, M k * ‖f k a‖ := by
  let Z := spinTriple a b d K f g h
  have hZ : Integrable Z volume :=
    spinTriple_integrable a b d hK hM (fun k => hKM k 1) hf hg hh
  let C := normAmp g * normAmp h
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hI : Integrable (fun k => C * (M k * ‖f k a‖)) :=
    (hM.integrable_mul (hf.1 a).norm).const_mul C
  have hinner (k : Space3) :
      (∫ l, ‖Z (k, l)‖) ≤ C * (M k * ‖f k a‖) := by
    let h' (l : Space3) := h (-k - l) d
    have hmp : MeasurePreserving (fun l : Space3 => -k - l) volume volume := by
      convert (measurePreserving_add_left volume (-k)).comp
        (Measure.measurePreserving_neg (volume : Measure Space3)) using 1
      funext l
      simp only [Function.comp_apply, sub_eq_add_neg]
    have hLp : MemLp h' 2 volume := (hh.1 d).comp_measurePreserving hmp
    have hquad : (∫ l, ‖h' l‖ ^ 2) = ∫ l, ‖h l d‖ ^ 2 := by
      have hm := integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ (sqInt (hh.1 d)).aestronglyMeasurable)
      rw [hmp.map_eq] at hm
      exact hm.symm
    have hCs := integral_mul_sqBound (hg.1 b).norm hLp.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hfactor (l : Space3) : ‖Z (k,l)‖ ≤ (M k * ‖f k a‖) * (‖g l b‖ * ‖h' l‖) := by
      simp only [Z, spinTriple, norm_mul]
      rw [← mul_assoc (M k * ‖f k a‖)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hKM (planeTriple (k,l)) 0) (norm_nonneg _))
        (norm_nonneg _)) (norm_nonneg _)
    have hMajor : Integrable (fun l => (M k * ‖f k a‖) * (‖g l b‖ * ‖h' l‖)) :=
      ((hg.1 b).norm.integrable_mul hLp.norm).const_mul _
    have hmeas : AEStronglyMeasurable (fun l => ‖Z (k,l)‖) volume := by
      have hKm : Measurable (fun l : Space3 => K (planeTriple (k,l))) :=
        hK.comp (Measurable.of_eval fun j => by fin_cases j <;> dsimp [planeTriple] <;> fun_prop)
      have heq (l : Space3) :
          Z (k, l) = K (planeTriple (k, l)) * f k a * g l b * h' l := rfl
      simp_rw [heq]
      exact (hKm.aestronglyMeasurable.mul
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Space3 => f k a) volume) |>.mul
        (hg.1 b).aestronglyMeasurable |>.mul hLp.aestronglyMeasurable).norm
    have hZi : Integrable (fun l => ‖Z (k,l)‖) :=
      hMajor.mono' hmeas (ae_of_all _ fun l => (norm_norm _).trans_le (hfactor l))
    refine (integral_mono hZi hMajor hfactor).trans ?_
    rw [integral_const_mul, mul_comm C]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hM₀ _) (norm_nonneg _))
    rw [hquad] at hCs
    refine hCs.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · exact (Real.sqrt_le_sqrt (component_sq_le b hg)).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _))
    · exact (Real.sqrt_le_sqrt (component_sq_le d hh)).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _))
  calc
    _ ≤ ∫ p, ‖Z p‖ := norm_integral_le_integral_norm _
    _ = ∫ k, ∫ l, ‖Z (k,l)‖ := integral_prod _ hZ.norm
    _ ≤ ∫ k, C * (M k * ‖f k a‖) :=
      integral_mono hZ.norm.integral_prod_left hI hinner
    _ = _ := integral_const_mul _ _

theorem shear_firstLeg_bound {c : Constants} (E : Shear c) :
    ∃ C > 0, ∀ u v w : realFrameSpace, |E.A u v w| ≤
      C * (‖v‖ * ‖w‖) * ∑ a : Component, ∫ k, whiteLegMajorant E.cut.first k * ‖frameRep u k a‖ := by
  obtain ⟨B, hB, K, hK, hb, hE⟩ := shear_whiteLeg_kernel E
  let M (k : Space3) := whiteLegMajorant E.cut.first k
  have hM : MemLp M 2 volume := whiteLegMajorant_memLp _
  have hcomp (u : realFrameSpace) : normAmp (frameRep u) = ‖u‖ := by
    change Real.sqrt (pairAmp (frameRep u) (frameRep u)).re = _
    rw [realFrame_pair_rep, Complex.ofReal_re, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨B * (Fintype.card (Spins 3) : ℝ), by positivity, fun u v w => ?_⟩
  let J (a : Component) := ∫ k, M k * ‖frameRep u k a‖
  have hJ (a : Component) : 0 ≤ J a := integral_nonneg fun k =>
    mul_nonneg (whiteLegMajorant_nonneg _ _) (norm_nonneg _)
  have hSpin (a : Spins 3) : ‖∫ p, spinTriple (a 0) (a 1) (a 2)
      (fun k => K k a) (frameRep u) (frameRep v) (frameRep w) p‖ ≤
        B * (‖v‖ * ‖w‖) * J (a 0) := by
    have h := spinTriple_bound_firstLeg (a 0) (a 1) (a 2) (hK a) (hM.const_mul B)
      (fun _ => mul_nonneg hB.le (whiteLegMajorant_nonneg _ _)) (fun k i => hb k a i)
      (frameRep_real u).1 (frameRep_real v).1 (frameRep_real w).1
    simp_rw [hcomp, mul_assoc B, integral_const_mul] at h
    exact h.trans_eq (by dsimp [J, M]; ring)
  rw [hE u v w]
  calc
    _ ≤ ‖∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2)
        (fun k => K k a) (frameRep u) (frameRep v) (frameRep w) p‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ a : Spins 3, ‖∫ p, spinTriple (a 0) (a 1) (a 2)
        (fun k => K k a) (frameRep u) (frameRep v) (frameRep w) p‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Spins 3, B * (‖v‖ * ‖w‖) * ∑ a : Component, J a := by
      apply Finset.sum_le_sum
      intro a _
      exact (hSpin a).trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun a _ => hJ a) (Finset.mem_univ (a 0))) (by positivity))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, J, M]; ring

end QG.Scalar.Geometry
