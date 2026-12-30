import QG.Scalar.Fields.Operators.Contraction
import QG.Scalar.Fields.Returns.Laws.ScalarParity
import QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic

/-! The ordinary comoving shear estimate with a square-integrable majorant
on the shortest momentum leg. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields QG.Scalar.Integration.RegisteredQuiet
open private radial_tail_mem from QG.Scalar.Fields.Operators.Radial
open private planeMajorant planeMajorant_bound component_root_le from QG.Scalar.Fields.Operators.Plane
open private le_responseMinRadius from QG.Scalar.Fields.Probes.Moments.ResponseWeightedSymbol
open private integral_firstLeg from QG.Boson.Removal.Spin
open private frame_normAmp from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 1400000

private def turnMajorant (k : Space3) : ℝ :=
  shellMajorant 0 k + (poly 2 k)⁻¹

private theorem turnMajorant_nonneg (k : Space3) : 0 ≤ turnMajorant k :=
  add_nonneg (shellMajorant_nonneg 0 k) (by unfold poly; positivity)

private theorem turnMajorant_mem : MemLp turnMajorant 2 volume :=
  (shellMajorant_mem 0).add radial_tail_mem

private theorem turn_poly_pos (k : Space3) : 0 < poly 2 k := by
  unfold poly
  positivity

private theorem turn_shortest_leg (k : Shell 3) :
    (Real.sqrt (responseMinRadius k))⁻¹ ≤
      (turnMajorant (k 0) + turnMajorant (k 1) + turnMajorant (k 2)) *
        (poly 2 (k 0) * poly 2 (k 2)) := by
  have hOne (j : Fin 3) : 1 ≤ poly 2 (k j) :=
    one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have hProd := one_le_mul_of_one_le_of_one_le (hOne 0) (hOne 2)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, responseMinRadius k = ‖k j‖ := by
    unfold responseMinRadius
    rcases min_choice ‖k 0‖ (min ‖k 1‖ ‖k 2‖) with h | h
    · exact ⟨0, h⟩
    · rcases min_choice ‖k 1‖ ‖k 2‖ with e | e
      · exact ⟨1, h.trans e⟩
      · exact ⟨2, h.trans e⟩
  have hM : turnMajorant (k j) ≤
      turnMajorant (k 0) + turnMajorant (k 1) + turnMajorant (k 2) := by
    fin_cases j
    · change turnMajorant (k 0) ≤ _
      linarith only [turnMajorant_nonneg (k 1), turnMajorant_nonneg (k 2)]
    · change turnMajorant (k 1) ≤ _
      linarith only [turnMajorant_nonneg (k 0), turnMajorant_nonneg (k 2)]
    · change turnMajorant (k 2) ≤ _
      linarith only [turnMajorant_nonneg (k 0), turnMajorant_nonneg (k 1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hM (by positivity [turn_poly_pos]))
  by_cases h : ‖k j‖ ≤ 1
  · rw [hj]
    rcases eq_or_ne ‖k j‖ 0 with hz | hz
    · simp only [hz, Real.sqrt_zero, inv_zero]
      exact mul_nonneg (turnMajorant_nonneg _) (by positivity [turn_poly_pos])
    have hr : 0 < ‖k j‖ := (norm_nonneg _).lt_of_ne hz.symm
    have hRoot : ‖k j‖ ≤ Real.sqrt ‖k j‖ := by
      nth_rw 1 [← Real.sq_sqrt hr.le]
      rw [pow_two]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt h)
    have hLocal : shellMajorant 0 (k j) = ‖k j‖⁻¹ := by
      have hTwo : ‖k j‖ ≤ 2 := h.trans (by norm_num)
      simp [shellMajorant, hTwo, one_div]
    calc
      _ ≤ ‖k j‖⁻¹ := inv_anti₀ hr hRoot
      _ ≤ turnMajorant (k j) := by
        rw [turnMajorant, hLocal]
        exact le_add_of_nonneg_right (inv_nonneg.mpr (turn_poly_pos _).le)
      _ ≤ _ := le_mul_of_one_le_right (turnMajorant_nonneg _) hProd
  · have hk₀ : ‖k j‖ ≤ ‖k 0‖ := hj ▸ (le_responseMinRadius.mp le_rfl 0)
    have hWeight : poly 2 (k j) ≤ poly 2 (k 0) * poly 2 (k 2) := by
      refine le_trans ?_ (le_mul_of_one_le_right (turn_poly_pos _).le (hOne 2))
      unfold poly
      exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hk₀) 2
    calc
      _ ≤ 1 := by
        rw [hj]
        exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (le_of_not_ge h))
      _ ≤ (poly 2 (k j))⁻¹ * (poly 2 (k 0) * poly 2 (k 2)) := by
        rw [inv_mul_eq_div]
        exact (one_le_div (turn_poly_pos _)).mpr hWeight
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (shellMajorant_nonneg 0 _)) (by positivity [turn_poly_pos])

private theorem turn_spin_bound (a b d : Component) {K : Shell 3 → ℂ} {M : Space3 → ℝ}
    {f g h : Amp} (hK : Measurable K) (hM : MemLp M 2 volume) (hM₀ : ∀ k, 0 ≤ M k)
    (hb : ∀ p : Space3 × Space3, ‖K (planeTriple p)‖ ≤ M p.1 + M p.2 + M (-p.1-p.2))
    (hf : Amplitude f) (hg : Amplitude g) (hh : Amplitude h) :
    ‖∫ p, spinTriple a b d K f g h p‖ ≤
      3 * Real.sqrt (∫ k, M k ^ 2) * normAmp f * normAmp g * normAmp h := by
  let U (i : Fin 3) := planeMajorant i M (fun k => ‖f k a‖) (fun k => ‖g k b‖) (fun k => ‖h k d‖)
  let B := Real.sqrt (∫ k, M k ^ 2) * normAmp f * normAmp g * normAmp h
  have hU (i : Fin 3) (hi : i ≠ 2) : Integrable (U i) ∧ (∫ p, U i p) ≤ B := by
    obtain ⟨hI,hB⟩ := planeMajorant_bound hi hM (hf.1 a).norm (hg.1 b).norm (hh.1 d).norm
      hM₀ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    refine ⟨hI,hB.trans ?_⟩
    dsimp only [B]
    gcongr <;> first | exact component_root_le _ (by assumption) | unfold normAmp; positivity
  have hU₂ : Integrable (U 2) ∧ (∫ p, U 2 p) ≤ B := by
    let V := planeMajorant 0 M (fun k => ‖h k d‖) (fun k => ‖g k b‖) (fun k => ‖f k a‖)
    let T (p : Space3 × Space3) := (-p.1-p.2, p.2)
    have hT : MeasurePreserving T volume volume := plane_pair 2 1 (by decide)
    have hUV : U 2 = V ∘ T := by
      funext p
      have he : -(-p.1-p.2) - p.2 = p.1 := by abel
      change M (-p.1-p.2) * ‖f p.1 a‖ * ‖g p.2 b‖ * ‖h (-p.1-p.2) d‖ =
        M (-p.1-p.2) * ‖h (-p.1-p.2) d‖ * ‖g p.2 b‖ * ‖f (-(-p.1-p.2)-p.2) a‖
      rw [he]
      ring
    obtain ⟨hI,hB⟩ := planeMajorant_bound (i := 0) (by decide) hM (hh.1 d).norm
      (hg.1 b).norm (hf.1 a).norm hM₀ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _)
    change Integrable V at hI
    rw [hUV]
    refine ⟨hT.integrable_comp_of_integrable hI,
      (plane_integral_comp hT hI.aestronglyMeasurable).le.trans (hB.trans ?_)⟩
    dsimp only [B]
    calc
      _ ≤ Real.sqrt (∫ k, M k ^ 2) * normAmp h * normAmp g * normAmp f := by
        gcongr <;> first | exact component_root_le _ (by assumption) | unfold normAmp; positivity
      _ = _ := by ring
  obtain ⟨hI₀,hB₀⟩ := hU 0 (by decide)
  obtain ⟨hI₁,hB₁⟩ := hU 1 (by decide)
  obtain ⟨hI₂,hB₂⟩ := hU₂
  have hm : Measurable (planeTriple : Space3 × Space3 → Shell 3) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
    · exact measurable_fst.neg.sub measurable_snd
  have hZ : AEStronglyMeasurable (spinTriple a b d K f g h) volume :=
    (((hK.comp hm).aestronglyMeasurable.mul
      ((hf.1 a).aestronglyMeasurable.comp_quasiMeasurePreserving (plane_leg_quasiMeasurePreserving 0))).mul
      ((hg.1 b).aestronglyMeasurable.comp_quasiMeasurePreserving (plane_leg_quasiMeasurePreserving 1))).mul
      ((hh.1 d).aestronglyMeasurable.comp_quasiMeasurePreserving (plane_leg_quasiMeasurePreserving 2))
  have hLe (p : Space3 × Space3) : ‖spinTriple a b d K f g h p‖ ≤ U 0 p + U 1 p + U 2 p := by
    simp only [spinTriple, norm_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)).trans_eq ?_
    change _ = M p.1 * ‖f p.1 a‖ * ‖g p.2 b‖ * ‖h (-p.1-p.2) d‖ +
      M p.2 * ‖f p.1 a‖ * ‖g p.2 b‖ * ‖h (-p.1-p.2) d‖ +
      M (-p.1-p.2) * ‖f p.1 a‖ * ‖g p.2 b‖ * ‖h (-p.1-p.2) d‖
    ring
  have hSum := (hI₀.add hI₁).add hI₂
  have hInt := hSum.mono' hZ (ae_of_all _ hLe)
  calc
    _ ≤ ∫ p, ‖spinTriple a b d K f g h p‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p, (U 0 + U 1 + U 2) p := integral_mono hInt.norm hSum hLe
    _ = (∫ p, U 0 p) + (∫ p, U 1 p) + (∫ p, U 2 p) := by
      change (∫ p, (U 0 + U 1) p + U 2 p) = _
      rw [integral_add (hI₀.add hI₁) hI₂]
      congr 1
      exact integral_add hI₀ hI₁
    _ ≤ B + B + B := add_le_add (add_le_add hB₀ hB₁) hB₂
    _ = _ := by dsimp only [B]; ring

private theorem turn_weighted_spin (a b d : Component) {K : Shell 3 → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hK : Measurable K)
    (hb : ∀ k, (∑ j, k j = 0) → ‖K k‖ ≤ C / Real.sqrt (responseMinRadius k))
    {f g h : Amp} (hf : Amplitude (weightAmp (poly 2) f)) (hg : Amplitude g)
    (hh : Amplitude (weightAmp (poly 2) h)) :
    ‖∫ p, spinTriple a b d K f g h p‖ ≤
      3 * C * Real.sqrt (∫ k, turnMajorant k ^ 2) *
        normAmp (weightAmp (poly 2) f) * normAmp g * normAmp (weightAmp (poly 2) h) := by
  let S (k : Shell 3) := K k / ((poly 2 (k 0) : ℂ) * (poly 2 (k 2) : ℂ))
  have hm : Measurable S := by
    have hw : Measurable (poly 2) := by unfold poly; fun_prop
    exact hK.div (((hw.comp (measurable_pi_apply 0)).complex_ofReal).mul
      ((hw.comp (measurable_pi_apply 2)).complex_ofReal))
  have he : (∫ p, spinTriple a b d K f g h p) =
      ∫ p, spinTriple a b d S (weightAmp (poly 2) f) g (weightAmp (poly 2) h) p := by
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      have hp (k : Space3) : (poly 2 k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (turn_poly_pos k).ne'
      simp only [spinTriple, S, weightAmp, Pi.smul_apply, smul_eq_mul]
      change _ = K (planeTriple p) / ((poly 2 p.1 : ℂ) * (poly 2 (-p.1-p.2) : ℂ)) * _ * _ * _
      field_simp [hp]
  have hBound (p : Space3 × Space3) :
      ‖S (planeTriple p)‖ ≤ C * turnMajorant p.1 + C * turnMajorant p.2 +
        C * turnMajorant (-p.1-p.2) := by
    let k := planeTriple p
    have hk : ∑ j, k j = 0 := by
      rw [Fin.sum_univ_three]
      change p.1 + p.2 + (-p.1-p.2) = 0
      abel
    change ‖S k‖ ≤ C * turnMajorant (k 0) + C * turnMajorant (k 1) + C * turnMajorant (k 2)
    dsimp only [S]
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (turn_poly_pos _).le, Real.norm_of_nonneg (turn_poly_pos _).le,
      div_le_iff₀ (mul_pos (turn_poly_pos _) (turn_poly_pos _)), ← mul_add, ← mul_add]
    exact (hb k hk).trans (by
      rw [div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left (turn_shortest_leg k) hC)
  have hRoot : Real.sqrt (∫ k, (C * turnMajorant k)^2) =
      C * Real.sqrt (∫ k, turnMajorant k ^ 2) := by
    simp_rw [mul_pow]
    rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]
  rw [he]
  exact (turn_spin_bound a b d hm (turnMajorant_mem.const_mul C)
    (fun k => mul_nonneg hC (turnMajorant_nonneg k)) hBound hf hg hh).trans_eq (by rw [hRoot]; ring)

/-- Two comoving inputs with an ordinary quadratic weight control the shear
on every unweighted output test. -/
theorem newton_turn_kernel {c : Constants} (A : Shear c) :
    ∃ D ≥ (0 : ℝ), ∀ {L : ℝ} (hL : 0 < L) {f : Amp}, Amplitude f →
      Amplitude (weightAmp (poly 2) f) → ∀ v : realFrameSpace,
      let u := shift (dilate L f)
      |A.A u u (dilationFrame hL v)| ≤ D / L * normAmp (weightAmp (poly 2) f)^2 * ‖v‖ := by
  obtain ⟨C,hC,hKernel⟩ := kernel A
  let P := Real.sqrt (∫ k, turnMajorant k ^ 2)
  let count : ℝ := Fintype.card (Spins 3)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hcount : 0 ≤ count := Nat.cast_nonneg _
  refine ⟨count * 12 * C * P, by positivity, ?_⟩
  intro L hL f hf hfW v u
  obtain ⟨K,hK,hBound,_,hEval⟩ := hKernel hL
  let z := (dilationFrame hL).symm u
  let g := dilate L⁻¹ (frameRep u)
  obtain ⟨hg,hgN⟩ := pullback_shift hL hf (fun k => by simp [poly]) hfW
  have he : g =ᵐ[volume] frameRep z := by
    have he := dilate_congr_amp (inv_pos.mpr hL) (dilationFrame_rep hL z)
    rw [show dilationFrame hL z = u from (dilationFrame hL).apply_symm_apply _] at he
    simpa only [show dilate L⁻¹ (dilate L (frameRep z)) = frameRep z by
      simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) (frameRep z)] using he
  have heW : weightAmp (poly 2) g =ᵐ[volume] weightAmp (poly 2) (frameRep z) :=
    he.mono fun k hk => by simp only [weightAmp, hk]
  have hz := (amplitude_congr heW).mp hg
  have hzN := (normAmp_congr heW).symm.trans_le hgN
  let I (i : Spins 3) := ∫ p, spinTriple (i 0) (i 1) (i 2) (K i) g (frameRep v) (frameRep z) p
  have hTerm (i : Spins 3) : |(I i).re| ≤
      3 * (C/L) * P * (2 * normAmp (weightAmp (poly 2) f)) * ‖v‖ *
        (2 * normAmp (weightAmp (poly 2) f)) := by
    refine (Complex.abs_re_le_norm _).trans ((turn_weighted_spin (i 0) (i 1) (i 2)
      (div_nonneg hC.le hL.le) (hK i) (hBound i) hg (frameRep_real v).1 hz).trans ?_)
    rw [frame_normAmp]
    have hg' : normAmp (weightAmp (poly 2) g) ≤ 2 * normAmp (weightAmp (poly 2) f) := hgN
    gcongr <;> unfold normAmp <;> positivity
  have hEq : 3 * A.A u u (dilationFrame hL v) = ∑ i, (I i).re := by
    have hh := hEval u v z
    rw [A.form_B, show dilationFrame hL z = u from (dilationFrame hL).apply_symm_apply _,
      A.swap₂] at hh
    simpa only [integral_firstLeg, I, g] using hh
  calc
    _ ≤ |3 * A.A u u (dilationFrame hL v)| := by
      rw [abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
    _ = |∑ i, (I i).re| := by rw [hEq]
    _ ≤ ∑ i, |(I i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Spins 3, 3 * (C/L) * P * (2 * normAmp (weightAmp (poly 2) f)) * ‖v‖ *
        (2 * normAmp (weightAmp (poly 2) f)) := Finset.sum_le_sum fun i _ => hTerm i
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, count]
      ring

end QG.Scalar.Laboratory
