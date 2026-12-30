import QG.Boson.Labels.Weights

noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace QG.Boson
open ScalarModel Labels

theorem amplitude_add_label (h : ℝ) (z w : Label) :
    amplitude h (z + w) = amplitude h z + amplitude h w := by
  funext k a
  simp only [amplitude, Prod.fst_add, Prod.snd_add, fourierSlice_add, Pi.add_apply, div_eq_mul_inv]
  ring

theorem amplitude_smul_label (h t : ℝ) (z : Label) :
    amplitude h (t • z) = t • amplitude h z := by
  funext k a
  simp only [amplitude, Prod.smul_fst, Prod.smul_snd, fourierSlice_smul, Pi.smul_apply,
    Complex.real_smul, div_eq_mul_inv]
  ring

theorem fourierSlice_zero : fourierSlice (0 : Slice) = 0 := by
  have ha := Labels.fourierSlice_add (0 : Slice) 0
  rw [add_zero] at ha
  exact add_left_cancel (ha.symm.trans (add_zero _).symm)

theorem amplitude_zero_label (h : ℝ) : amplitude h 0 = 0 := by
  funext k a
  simp [amplitude, fourierSlice_zero]

theorem commutingShift_zero_label : commutingShift 0 = 0 := by
  funext k a
  simp [commutingShift, fourierSlice_zero]

theorem commutingShift_add_label (z w : Label) :
    commutingShift (z + w) = commutingShift z + commutingShift w := by
  funext k a
  by_cases ha : a = sc <;>
    simp [commutingShift, ha, Labels.fourierSlice_add, mul_add]

namespace Labels

def weightedSlice (w : Space3 → ℝ) (s : Slice) : Amp :=
  fun k a => (w k : ℂ) * fourierSlice s k a

def fieldScale (h : ℝ) : ℂ := (Real.sqrt (2 * h) : ℂ)⁻¹

theorem amplitude_eq_weighted {h : ℝ} (hh : 0 < h) (z : Label) :
    amplitude h z = fieldScale h •
      (weightedSlice positionWeight z.1 + Complex.I • weightedSlice momentumWeight z.2) := by
  funext k a
  simp only [amplitude, fieldScale, Pi.add_apply, Pi.smul_apply, smul_eq_mul, weightedSlice,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * h), Complex.ofReal_mul, momentumWeight, Complex.ofReal_inv]
  by_cases hk : k = 0
  · simp [hk, positionWeight]
  · have hsq : (‖k‖ : ℂ) = (positionWeight k : ℂ)^2 := by
      exact_mod_cast (Real.sq_sqrt (norm_nonneg k)).symm
    have hroot : (Real.sqrt (2 * h) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
    have hweight : (positionWeight k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (norm_pos_iff.2 hk)).ne'
    change (_ + _) / ((Real.sqrt (2 * h) : ℂ) * (positionWeight k : ℂ)) = _
    rw [hsq]
    field_simp [hroot, hweight]

private def amplitudeToLp (h : ℝ) (a : Component) (z : Label) : MomentumLp :=
  fieldScale h •
    (positionToLp (transformSchwartz (sliceComponent a z.1)) +
      Complex.I • momentumToLp (transformSchwartz (sliceComponent a z.2)))

private theorem amplitudeToLp_coe {h : ℝ} (hh : 0 < h) (a : Component) (z : Label) :
    (amplitudeToLp h a z : Space3 → ℂ) =ᵐ[volume] fun k => amplitude h z k a := by
  let p := positionToLp (transformSchwartz (sliceComponent a z.1))
  let q := momentumToLp (transformSchwartz (sliceComponent a z.2))
  filter_upwards [positionToLp_coe (transformSchwartz (sliceComponent a z.1)),
    momentumToLp_coe (transformSchwartz (sliceComponent a z.2)),
    Lp.coeFn_smul (fieldScale h) (p + Complex.I • q), Lp.coeFn_add p (Complex.I • q),
    Lp.coeFn_smul Complex.I q] with k hp hq hscale hadd hsmul
  change (fieldScale h • (p + Complex.I • q) : MomentumLp) k = _
  rw [hscale, Pi.smul_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
    show p k = _ from hp, show q k = _ from hq,
    ← fourierSlice_component, ← fourierSlice_component, amplitude_eq_weighted hh]
  rfl

private theorem amplitudeToLp_continuous (h : ℝ) (a : Component) :
    Continuous (fun z => amplitudeToLp h a z) := by
  have hp : Continuous (fun z : Label => positionToLp (transformSchwartz (sliceComponent a z.1))) :=
    positionToLp.continuous.comp <| transformSchwartz.continuous.comp <|
      (sliceComponent a).continuous.comp continuous_fst
  have hq : Continuous (fun z : Label => momentumToLp (transformSchwartz (sliceComponent a z.2))) :=
    momentumToLp.continuous.comp <| transformSchwartz.continuous.comp <|
      (sliceComponent a).continuous.comp continuous_snd
  exact (hp.add (hq.const_smul Complex.I)).const_smul (fieldScale h)

private theorem weightedSlice_screen (w : Space3 → ℝ) (s : Slice) (k : Space3) :
    Screen k (weightedSlice w s k) :=
  screen_smul (w k : ℂ) (fourierSlice_screen s k)

end Labels

theorem amplitude_valid {h : ℝ} (hh : 0 < h) (z : Label) : Amplitude (amplitude h z) := by
  refine ⟨fun a => MemLp.ae_eq (amplitudeToLp_coe hh a z) (Lp.memLp (amplitudeToLp h a z)),
    Filter.Eventually.of_forall fun k => ?_⟩
  rw [amplitude_eq_weighted hh, Pi.smul_apply, Pi.add_apply, Pi.smul_apply]
  exact screen_smul _ (screen_add (weightedSlice_screen _ _ _) (screen_smul _ (weightedSlice_screen _ _ _)))

theorem amplitude_continuous {h : ℝ} (hh : 0 < h) :
    Continuous (fun z : Label => normAmp (amplitude h z)) := by
  have hnorm (z : Label) : normAmp (amplitude h z) =
      Real.sqrt (∑ a : Component, ‖amplitudeToLp h a z‖ ^ 2) := by
    have hpair (a : Component) :
        (∫ k, conj (amplitude h z k a) * amplitude h z k a) =
          ((‖amplitudeToLp h a z‖ ^ 2 : ℝ) : ℂ) := by
      calc
        _ = ⟪amplitudeToLp h a z, amplitudeToLp h a z⟫_ℂ := by
          rw [L2.inner_def]
          apply integral_congr_ae
          filter_upwards [amplitudeToLp_coe hh a z] with k hk
          rw [hk, RCLike.inner_apply']
        _ = _ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).trans (Complex.ofReal_pow _ _).symm
    simp only [normAmp, pairAmp]
    rw [integral_finsetSum]
    · simp only [hpair, Complex.re_sum, Complex.ofReal_re]
    · intro a _
      have hLp := (amplitude_valid hh z).1 a
      exact hLp.star.integrable_mul hLp
  simp_rw [hnorm]
  exact Real.continuous_sqrt.comp <| continuous_finsetSum _ fun a _ =>
    (amplitudeToLp_continuous h a).norm.pow 2

namespace Labels

private theorem positionSlice_valid (s : Slice) : Amplitude (weightedSlice positionWeight s) := by
  refine ⟨fun a => ?_, Filter.Eventually.of_forall (weightedSlice_screen positionWeight s)⟩
  have ha := positionToLp_coe (transformSchwartz (sliceComponent a s))
  simp_rw [← fourierSlice_component] at ha
  exact MemLp.ae_eq ha (Lp.memLp (positionToLp (transformSchwartz (sliceComponent a s))))

private theorem momentumSlice_valid (s : Slice) : Amplitude (weightedSlice momentumWeight s) := by
  refine ⟨fun a => ?_, Filter.Eventually.of_forall (weightedSlice_screen momentumWeight s)⟩
  have ha := momentumToLp_coe (transformSchwartz (sliceComponent a s))
  simp_rw [← fourierSlice_component] at ha
  exact MemLp.ae_eq ha (Lp.memLp (momentumToLp (transformSchwartz (sliceComponent a s))))

private theorem weightedSlice_mate {w : Space3 → ℝ} (hw : ∀ k, w (-k) = w k)
    (s : Slice) : realMate (weightedSlice w s) = weightedSlice w s := by
  funext k a
  have h := congrFun (congrFun (fourierSlice_mate s) k) a
  change conj (fourierSlice s (-k) a) = fourierSlice s k a at h
  simp [realMate, weightedSlice, hw, h]

private theorem pair_mate_im_zero {f g : Amp} (hf : realMate f = f) (hg : realMate g = g) :
    (pairAmp f g).im = 0 := by
  have hconj : conj (pairAmp f g) = pairAmp f g := by
    unfold pairAmp
    rw [← integral_conj, ← integral_neg_eq_self (fun k => ∑ a, conj (f k a) * g k a) volume]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun k => by
      change conj (∑ a, conj (f k a) * g k a) = ∑ a, conj (f (-k) a) * g (-k) a
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro a _
      have hf' := congrFun (congrFun hf (-k)) a
      have hg' := congrFun (congrFun hg (-k)) a
      change conj (f (- -k) a) = f (-k) a at hf'
      change conj (g (- -k) a) = g (-k) a at hg'
      simp only [neg_neg] at hf' hg'
      rw [← hf', ← hg', map_mul]
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

private theorem weighted_cross_pair {w u : Space3 → ℝ} (hwu : ∀ᵐ k ∂volume, w k * u k = 1)
    (s t : Slice) :
    pairAmp (weightedSlice w s) (weightedSlice u t) = pairAmp (fourierSlice s) (fourierSlice t) := by
  unfold pairAmp
  apply integral_congr_ae
  filter_upwards [hwu] with k hk
  apply Finset.sum_congr rfl
  intro a _
  simp only [weightedSlice, map_mul, Complex.conj_ofReal]
  calc
    _ = ((w k * u k : ℝ) : ℂ) * (conj (fourierSlice s k a) * fourierSlice t k a) := by
      push_cast
      ring
    _ = _ := by simp [hk]

private theorem weights_cancel : ∀ᵐ k ∂volume, positionWeight k * momentumWeight k = 1 := by
  have hae : ∀ᵐ k : Space3 ∂volume, k ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [hae] with k hk
  exact mul_inv_cancel₀ (Real.sqrt_pos.2 (norm_pos_iff.2 hk)).ne'

private theorem fourierSlice_pair (s t : Slice) :
    pairAmp (fourierSlice s) (fourierSlice t) = (flat s t : ℂ) := by
  have hreal (a : Test) (b : Test) : Integrable (fun x => a x * b x) volume :=
    (a.memLp 2 volume).integrable_mul (b.memLp 2 volume)
  have hinter (a : Component) :
      Integrable (fun k => conj (fourierSlice s k a) * fourierSlice t k a) volume := by
    simp_rw [fourierSlice_component]
    exact ((transformSchwartz (sliceComponent a s)).memLp 2 volume).star.integrable_mul
      ((transformSchwartz (sliceComponent a t)).memLp 2 volume)
  unfold pairAmp
  rw [integral_finsetSum _ (fun a _ => hinter a)]
  simp_rw [fourierSlice_component, transformSchwartz_parseval, ← Complex.ofReal_sum]
  congr 1
  unfold flat
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, sliceComponent,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr]
  rw [integral_add (hreal s.2 t.2)]
  · simp_rw [integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hreal (s.1.val i j) (t.1.val i j))),
      integral_finsetSum _ (fun j _ => hreal (s.1.val _ j) (t.1.val _ j)), add_comm]
  · exact integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hreal (s.1.val i j) (t.1.val i j)))

end Labels

theorem amplitude_sigma {h : ℝ} (hh : 0 < h) (z w : Label) :
    sigma z w = 2 * h * (pairAmp (amplitude h z) (amplitude h w)).im := by
  let zq := weightedSlice positionWeight z.1
  let zp := weightedSlice momentumWeight z.2
  let wq := weightedSlice positionWeight w.1
  let wp := weightedSlice momentumWeight w.2
  have hzq : Amplitude zq := positionSlice_valid z.1
  have hzp : Amplitude zp := momentumSlice_valid z.2
  have hwq : Amplitude wq := positionSlice_valid w.1
  have hwp : Amplitude wp := momentumSlice_valid w.2
  have hQQ : (pairAmp zq wq).im = 0 :=
    pair_mate_im_zero (weightedSlice_mate (fun k => by simp [positionWeight]) z.1)
      (weightedSlice_mate (fun k => by simp [positionWeight]) w.1)
  have hPP : (pairAmp zp wp).im = 0 :=
    pair_mate_im_zero (weightedSlice_mate (fun k => by simp [momentumWeight, positionWeight]) z.2)
      (weightedSlice_mate (fun k => by simp [momentumWeight, positionWeight]) w.2)
  have hQP : pairAmp zq wp = (flat z.1 w.2 : ℂ) :=
    (weighted_cross_pair weights_cancel z.1 w.2).trans (fourierSlice_pair z.1 w.2)
  have hPQ : pairAmp zp wq = (flat z.2 w.1 : ℂ) :=
    (weighted_cross_pair (weights_cancel.mono fun k hk => by rw [mul_comm, hk]) z.2 w.1).trans
      (fourierSlice_pair z.2 w.1)
  rw [amplitude_eq_weighted hh, amplitude_eq_weighted hh]
  change sigma z w = 2 * h * (pairAmp (fieldScale h • (zq + Complex.I • zp))
    (fieldScale h • (wq + Complex.I • wp))).im
  rw [pair_smul_left, pair_smul_right, pair_add_left hzq (amplitude_smul _ hzp)
    (amplitude_add hwq (amplitude_smul _ hwp)),
    pair_add_right hwq (amplitude_smul _ hwp) hzq, pair_smul_left,
    pair_add_right hwq (amplitude_smul _ hwp) hzp, pair_smul_right, pair_smul_right, hQP, hPQ]
  have hscale : conj (fieldScale h) * fieldScale h = (((2 * h)⁻¹ : ℝ) : ℂ) := by
    rw [fieldScale, ← Complex.ofReal_inv, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← mul_inv_rev, ← sq, Real.sq_sqrt (by positivity)]
  rw [← mul_assoc, hscale]
  simp only [sigma, Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re,
    Complex.conj_I, Complex.neg_im,
    Complex.neg_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hQQ, hPP]
  have hh0 : h ≠ 0 := hh.ne'
  field_simp [hh0]
  ring

end QG.Boson
