import QG.Scalar.Fields.Probes.Moments.ResponseWeightedShear
import QG.Scalar.Fields.Returns.Closing.RareReturnWickCost

/-! A soft deterministic leg in the actual installed shear has a square
integrable free fibre at its own radius, with logarithmic cost. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel Boson WhiteSymbol
open private cutoff_scale from QG.Boson.DyadicBound
open private weightTerm weight_eq scale radius from QG.Boson.Dyadic
open private response_shear_symbol_agrees from QG.Scalar.Fields.Probes.Moments.ResponseWeightedShear
open private le_responseMinRadius from QG.Scalar.Fields.Probes.Moments.ResponseWeightedSymbol
open private ballMajorant ballMajorant_mem ballMajorant_sq
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost

private def freeRatio (t : ℝ) : ℝ := 2 * Real.sqrt (Real.log (2 + 2/t))

private theorem freeRatio_pos {t : ℝ} (ht : 0 < t) : 0 < freeRatio t := by
  unfold freeRatio
  exact mul_pos (by norm_num) (Real.sqrt_pos.2 (Real.log_pos (by linarith [div_pos (by norm_num : (0:ℝ) < 2) ht])))

private theorem signedFree_cutoff_compare (cut : ShearCut) (k : Shell 3)
    (hw : cut.weight k ≠ 0) (i j : Fin 3) :
    ‖k i‖ / freeRatio ‖k i‖ < ‖k j‖ ∧ ‖k j‖ < ‖k i‖ * freeRatio ‖k i‖ := by
  obtain ⟨ρ, hρ', hlarge, hsmall⟩ := cutoff_scale cut k hw
  have hρ : 0 < ρ := (by positivity : 0 < (2 : ℝ)^cut.first).trans_le hρ'
  have hpos (j : Fin 3) : 0 < ‖k j‖ := norm_pos_iff.mpr ((weight_small cut k hw).2 j)
  let t := ‖k i‖
  let D := freeRatio t
  let H := Real.sqrt (Real.log (2 + ρ))
  have ht : 0 < t := hpos i
  have hD : 0 < D := freeRatio_pos ht
  have h₁ : ρ ≤ 2/t := (le_div_iff₀ ht).mpr (hlarge i)
  have h₂ : H ≤ Real.sqrt (Real.log (2 + 2/t)) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (add_le_add_right h₁ 2))
  have h₃ (j : Fin 3) : 1 < (2/t) * Real.sqrt (Real.log (2 + 2/t)) * ‖k j‖ :=
    (hsmall j).trans_le (mul_le_mul_of_nonneg_right
      (mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (by positivity)) (norm_nonneg _))
  refine ⟨(div_lt_iff₀ hD).mpr ?_, ?_⟩
  · have he : (2/t) * Real.sqrt (Real.log (2 + 2/t)) * ‖k j‖ = ‖k j‖ * D / t := by
      unfold D freeRatio
      ring
    have h := h₃ j
    rw [he, lt_div_iff₀ ht, one_mul] at h
    exact h
  · have hH : 0 < H := Real.sqrt_pos.mpr (Real.log_pos (by linarith))
    have hρH : (1 : ℝ) / (H*t) < ρ := by
      apply (div_lt_iff₀ (mul_pos hH ht)).2
      simpa only [mul_assoc] using hsmall i
    have hc : ‖k j‖ / (H*t) < 2 := by
      rw [← mul_one_div, mul_comm ‖k j‖]
      exact (mul_lt_mul_of_pos_right hρH (hpos j)).trans_le (hlarge j)
    have hd := (div_lt_iff₀ (mul_pos hH ht)).mp hc
    refine hd.trans_le ?_
    change 2 * (H*t) ≤ t * (2 * Real.sqrt (Real.log (2 + 2/t)))
    rw [mul_left_comm t 2, mul_comm H t]
    gcongr

private theorem signedFree_weight_permute (cut : ShearCut) (k : Shell 3)
    (σ : Equiv.Perm (Fin 3)) : cut.weight (k ∘ σ) = cut.weight k := by
  have he : radius (k ∘ σ) = radius k :=
    congrArg Real.sqrt (Equiv.sum_comp σ fun i => ‖k i‖ ^ 2)
  simp only [weight_eq, weightTerm, he]
  congr 1
  funext j
  congr 1
  exact Equiv.prod_comp σ fun i =>
    cut.mu (scale cut j * Real.sqrt (Real.log (2 + scale cut j)) * ‖k i‖)

private theorem signedFree_averaged_support {c : Constants} {cut : ShearCut}
    {T : Shell 3 → Spins 3 → ℂ} (k : Shell 3) (a : Spins 3)
    (h : WhiteSymbol.average (scaledSymbol c cut T) k a ≠ 0) : cut.weight k ≠ 0 := by
  intro hw
  have hperm (σ : Equiv.Perm (Fin 3)) : cut.weight (k ∘ σ) = 0 := by
    rw [signedFree_weight_permute, hw]
  apply h
  simp [WhiteSymbol.average, rotate, scaledSymbol, hperm]

set_option maxHeartbeats 1000000 in
/-- The actual installed white symbol has its native-ready soft fibre price.
There is no lower bound on the deterministic momentum. -/
theorem signedFree_installedFibre (c : Constants) :
    ∃ C > (0 : ℝ), ∀ A : Shear c, ∃ K : Shell 3 → Spins 3 → ℂ,
      (∀ a, Measurable fun k => K k a) ∧
      (∀ d u v : realFrameSpace, A.A d u v = (∑ a : Spins 3,
        ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
          (frameRep d) (frameRep u) (frameRep v) p).re) ∧
      ∀ (x : Space3) (a : Spins 3),
        let F (y : Space3) := K (planeTriple (x,y)) a
        MemLp F 2 volume ∧
        (∫ y, ‖F y‖^2) ≤ C * ‖x‖^2 * (Real.log (2 + 2/‖x‖))^2 := by
  obtain ⟨T, C, hC, hm, hT⟩ := cubic_symbol c
  obtain ⟨B, hB, hplane⟩ := response_scaledSymbol_bound c hC (fun k hk => (hT k hk).2)
  obtain ⟨D, hD, hb⟩ := dyadic_bound
  obtain ⟨_, _, hN⟩ := scaledSymbol_bound c hC hD (fun k hk => (hT k hk).2) hb
  let C₀ := B^2 * (4 * Real.pi / 3) * 16
  refine ⟨C₀, by dsimp [C₀]; positivity, fun A => ?_⟩
  let K := WhiteSymbol.average (scaledSymbol c A.cut T)
  have hMeas := measurable_average (fun a => measurable_scaledSymbol c A.cut hm a)
  refine ⟨K, hMeas, response_shear_symbol_agrees A hm (fun k hk => (hT k hk).1)
    (hN A.cut), fun x a => ?_⟩
  let F (y : Space3) := K (planeTriple (x, y)) a
  have hF : Measurable F := (hMeas a).comp (by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i <;> simp only [planeTriple] <;> fun_prop)
  change MemLp F 2 volume ∧ (∫ y, ‖F y‖^2) ≤ _
  by_cases hx : x = 0
  · have hzero : F = 0 := by
      funext y
      by_contra hh
      have h := signedFree_averaged_support (planeTriple (x,y)) a hh
      have hn := (weight_small A.cut _ h).2 0
      exact hn (by simpa [planeTriple] using hx)
    rw [hzero]
    refine ⟨MemLp.zero, ?_⟩
    simp [hx]
  let t := ‖x‖
  let H := freeRatio t
  let J := B / Real.sqrt (t/H)
  have ht : 0 < t := norm_pos_iff.mpr hx
  have hH : 0 < H := freeRatio_pos ht
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let M := ballMajorant J (t*H)
  have hDom (y : Space3) : ‖F y‖ ≤ M y := by
    by_cases hh : F y = 0
    · rw [hh, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hJ) _
    have hw := signedFree_averaged_support (planeTriple (x,y)) a hh
    have hSupport (j : Fin 3) := signedFree_cutoff_compare A.cut (planeTriple (x,y)) hw 0 j
    have hy : y ∈ Metric.ball 0 (t*H) := mem_ball_zero_iff.mpr (hSupport 1).2
    have hi : t/H ≤ responseMinRadius (planeTriple (x,y)) :=
      le_responseMinRadius.mpr fun j => (hSupport j).1.le
    have hp : ∑ j, planeTriple (x,y) j = 0 := by simp [Fin.sum_univ_three, planeTriple]
    rw [show M y = J from Set.indicator_of_mem hy _]
    exact (response_average_bound (hplane A.cut) _ a hp).trans
      (div_le_div_of_nonneg_left hB.le (Real.sqrt_pos.mpr (div_pos ht hH)) (Real.sqrt_le_sqrt hi))
  have hMem : MemLp F 2 volume :=
    (ballMajorant_mem J (t*H)).mono hF.aestronglyMeasurable
      (ae_of_all _ fun y => (hDom y).trans (le_abs_self _))
  refine ⟨hMem, ?_⟩
  have hInt := integral_mono (hMem.integrable_norm_pow (by decide))
    ((memLp_two_iff_integrable_sq
      (ballMajorant_mem J (t*H)).aestronglyMeasurable).mp (ballMajorant_mem J (t*H)))
    (fun y => pow_le_pow_left₀ (norm_nonneg _) (hDom y) 2)
  refine hInt.trans_eq ?_
  rw [ballMajorant_sq J (mul_nonneg ht.le hH.le)]
  have hJ₂ : J^2 = B^2 * H / t := by
    dsimp [J]
    rw [div_pow, Real.sq_sqrt (div_nonneg ht.le hH.le)]
    field_simp
  have hH₄ : H^4 = 16 * (Real.log (2+2/t))^2 := by
    unfold H freeRatio
    rw [mul_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul,
      Real.sq_sqrt (Real.log_nonneg (by linarith [div_pos (by norm_num : (0:ℝ) < 2) ht]))]
    norm_num
  rw [hJ₂]
  change _ = C₀ * t^2 * _
  calc
    _ = (B^2 * (4 * Real.pi / 3)) * t^2 * H^4 := by field_simp
    _ = _ := by rw [hH₄]; unfold C₀; ring


/-- The contracted physical leg weight left by integrating the two free legs. -/
def signedFree_fibreWeight (x : Space3) : ℝ := ‖x‖ * Real.log (2 + 2/‖x‖)

private theorem signedFree_fibreWeight_nonneg (x : Space3) :
    0 ≤ signedFree_fibreWeight x := by
  unfold signedFree_fibreWeight
  have h : 0 ≤ 2/‖x‖ := by positivity
  exact mul_nonneg (norm_nonneg _) (Real.log_nonneg (by linarith))

private theorem signedFree_firstLeg {K : Shell 3 → ℂ} (hK : Measurable K)
    {g : Amp} (hg : Amplitude g)
    (hgW : Amplitude (weightAmp signedFree_fibreWeight g)) (a : Component)
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ x, MemLp (fun y => K (planeTriple (x,y))) 2 volume ∧
      (∫ y, ‖K (planeTriple (x,y))‖^2) ≤ C * (signedFree_fibreWeight x)^2) :
    MemLp (firstLeg a K g) 2 volume ∧
      (∫ p, ‖firstLeg a K g p‖^2) ≤ C * normAmp (weightAmp signedFree_fibreWeight g)^2 := by
  let M (p : Space3 × Space3) := ‖K (planeTriple p)‖^2 * ‖g p.1 a‖^2
  let G (x : Space3) := C * ‖weightAmp signedFree_fibreWeight g x a‖^2
  have hV : Measurable (planeTriple : Space3 × Space3 → Shell 3) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i <;> simp only [planeTriple] <;> fun_prop
  have hM : AEStronglyMeasurable M volume :=
    (((hK.comp hV).norm.pow_const 2).aestronglyMeasurable).mul
      ((hg.1 a).aestronglyMeasurable.norm.pow 2).comp_fst
  have hG : Integrable G volume := ((hgW.1 a).integrable_norm_pow (by decide)).const_mul _
  have hM0 (p : Space3 × Space3) : 0 ≤ M p := by dsimp [M]; positivity
  have hMi (x : Space3) : Integrable (fun y => M (x,y)) volume := by
    change Integrable (fun y => ‖K (planeTriple (x,y))‖^2 * ‖g x a‖^2) volume
    exact ((hBound x).1.integrable_norm_pow (by decide)).mul_const _
  have hLe (x : Space3) : (∫ y, M (x,y)) ≤ G x := by
    change (∫ y, ‖K (planeTriple (x,y))‖^2 * ‖g x a‖^2) ≤ _
    rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right (hBound x).2 (sq_nonneg _)).trans_eq ?_
    dsimp only [G, weightAmp, Pi.smul_apply, smul_eq_mul]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (signedFree_fibreWeight_nonneg x),
      mul_pow, mul_assoc]
  have hInt : Integrable M volume := by
    apply (integrable_prod_iff hM).mpr
    refine ⟨ae_of_all _ hMi, hG.mono' hM.norm.integral_prod_right' (ae_of_all _ fun x => ?_)⟩
    rw [show (∫ y, ‖M (x, y)‖) = ∫ y, M (x,y) from
      integral_congr_ae (ae_of_all _ fun y => Real.norm_of_nonneg (hM0 (x,y))),
      Real.norm_of_nonneg (integral_nonneg fun y => hM0 (x,y))]
    exact hLe x
  let T (p : Space3 × Space3) := (-p.1-p.2,p.1)
  have hT : MeasurePreserving T volume volume := plane_pair 2 0 (by decide)
  have hEq (p : Space3 × Space3) : ‖firstLeg a K g p‖^2 = M (T p) := by
    simp only [firstLeg, M, T, norm_mul, mul_pow]
  have hMem : MemLp (firstLeg a K g) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (firstLeg_meas a hK hg)]
    exact (hT.integrable_comp_of_integrable hInt).congr (ae_of_all _ fun p => (hEq p).symm)
  refine ⟨hMem, ?_⟩
  simp_rw [hEq]
  rw [plane_integral_comp hT hM]
  have hG' : (∫ p, M p) ≤ ∫ x, G x := by
    change (∫ p, M p ∂(volume : Measure Space3).prod volume) ≤ _
    rw [integral_prod _ hInt]
    exact integral_mono hInt.integral_prod_left hG hLe
  refine hG'.trans ?_
  rw [show (∫ x, G x) = C * ∫ x, ‖weightAmp signedFree_fibreWeight g x a‖^2 from
    integral_const_mul _ _]
  exact mul_le_mul_of_nonneg_left (component_sq_le a hgW) hC


/-- Uniform square sum of the installed Wick matrix at the radial price
read from its literal Fourier fibre. -/
theorem signedFree_installedWickSquares (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (A : Shear c) (b : WhiteBasis) (d : realFrameSpace),
      Amplitude (weightAmp signedFree_fibreWeight (frameRep d)) →
      (∑' ij : ℕ × ℕ, (A.form d).matrix b ij.1 ij.2 ^ 2) ≤
        C * normAmp (weightAmp signedFree_fibreWeight (frameRep d))^2 := by
  obtain ⟨C, hC, hF⟩ := signedFree_installedFibre c
  let N : ℝ := Fintype.card (Spins 3)
  refine ⟨9 * (N^2 * C), by dsimp [N]; positivity, fun A b d hd => ?_⟩
  obtain ⟨K, hk, he, hFib⟩ := hF A
  let T (a : Spins 3) (ij : ℕ × ℕ) := ∫ p, spinTriple (a 0) (a 1) (a 2)
    (fun k => K k a) (frameRep d) (frameRep (b ij.1)) (frameRep (b ij.2)) p
  let J := C * normAmp (weightAmp signedFree_fibreWeight (frameRep d))^2
  have hT (a : Spins 3) : Summable (fun ij => ‖T a ij‖^2) ∧
      (∑' ij, ‖T a ij‖^2) ≤ J := by
    have hWeights (x : Space3) :
        MemLp (fun y => K (planeTriple (x,y)) a) 2 volume ∧
        (∫ y, ‖K (planeTriple (x,y)) a‖^2) ≤ C * (signedFree_fibreWeight x)^2 := by
      simpa [signedFree_fibreWeight, mul_pow, mul_assoc] using hFib x a
    obtain ⟨hM, hL⟩ := signedFree_firstLeg (hk a) (frameRep_real d).1 hd (a 0) hC.le hWeights
    obtain ⟨hs, hb⟩ := spinTriple_hs_of_firstLeg (a := a 0) (b := a 1) (d := a 2)
      (frame_real b) hM
    exact ⟨hs, hb.trans hL⟩
  have hPoint (ij : ℕ × ℕ) : (A.form d).matrix b ij.1 ij.2 ^ 2 ≤
      9 * N * ∑ a, ‖T a ij‖^2 := by
    simp only [WickForm.matrix, A.form_B, mul_pow, he]
    have hn : |(∑ a, T a ij).re| ≤ ∑ a, ‖T a ij‖ :=
      (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)
    have h₁ : (∑ a, T a ij).re ^ 2 ≤ (∑ a, ‖T a ij‖)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hn 2
    have h₂ : (∑ a, ‖T a ij‖)^2 ≤ N * ∑ a, ‖T a ij‖^2 := by
      simpa [N] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Spins 3 => (1 : ℝ)) (fun a => ‖T a ij‖)
    simpa only [mul_assoc, show (3 : ℝ)^2 = 9 by norm_num] using
      mul_le_mul_of_nonneg_left (h₁.trans h₂) (by norm_num : 0 ≤ (9 : ℝ))
  have hSum : Summable (fun ij => 9 * N * ∑ a, ‖T a ij‖^2) :=
    (summable_sum fun a _ => (hT a).1).mul_left _
  refine (((A.form d).hs b).tsum_le_tsum hPoint hSum).trans ?_
  rw [tsum_mul_left, Summable.tsum_finsetSum]
  · calc
      _ ≤ (9 * N) * ∑ _a : Spins 3, J :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => (hT a).2) (by positivity)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, J, N]; ring
  · exact fun a _ => (hT a).1

end QG.Scalar.Fields
