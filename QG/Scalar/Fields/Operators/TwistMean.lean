import QG.Scalar.Fields.Operators.Ordinary
import QG.Scalar.Fields.Operators.Translate
import QG.Boson.Generator
import QG.Spectral.Forms
import QG.Witness.Continuum

/-! Ordinary field means in a Wick-twisted vacuum and a cut-displaced vacuum. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel Boson

variable {H : Hilbert} {A : Spectrum H} {f g : Amp}

/-- Conjugating the ordinary displacement through a Wick phase leaves a linear
Wick difference. Its scalar derivative gives the ordinary field mean. -/
theorem twist_mean (S : Sectors H) (b : WhiteBasis) (P : WickForm) (r : ℝ)
    (hf : Amplitude f) (hstone : Stone A (fun t => S.displacement (t • f))) :
    P.action S b r S.vac ∈ A.operator.domain ∧
      rawMean A (P.action S b r S.vac) = -r * P.L (shift f) := by
  let d := shift f
  let T := P.action S b r
  let Q (t : ℝ) := P.sub (P.translated (t • d))
  let U (t : ℝ) := S.displacement (t • f)
  let V (t : ℝ) := (Q t).action S b r
  have hconj (t : ℝ) (w : H.E) : T.symm (U t (T w)) = U t (V t w) := by
    apply T.injective
    rw [T.apply_symm_apply]
    change U t (T w) = P.action S b r (S.displacement (t • f) (V t w))
    have ht : Amplitude (t • f) := amplitude_smul (t : ℂ) hf
    have hs : shift (t • f) = t • d := shift_smul t hf
    rw [P.action_translate S b ht, hs]
    have hsum : (P.translated (t • d)).action S b r (V t w) = T w :=
      (P.translated (t • d)).action_add S b (Q t) P
        (fun n x => by dsimp only [Q]; rw [WickForm.poly_sub]; ring) r w
    rw [hsum]
  have hU0 (w : H.E) : U 0 w = w := by
    dsimp only [U]
    rw [zero_smul, S.displacement_zero]
  have hV0 (w : H.E) : V 0 w = w := by
    simpa only [hU0, T.symm_apply_apply] using (hconj 0 w).symm
  let B : Spectrum H := (Witness.carriedPVM T.symm A).spectral
  have hcarry : Transported A B T.symm := Witness.carried _ _
  have hB : Stone B (fun t => (V t).trans (U t)) := by
    apply Recognition.stoneOfGroup
    intro t w
    obtain ⟨z, rfl⟩ := T.symm.surjective w
    change U t (V t (T.symm z)) = B.bounded (Recognition.wave t) (T.symm z)
    rw [← hconj, T.apply_symm_apply]
    exact (congrArg T.symm (hstone.1 t z)).trans
      (Spectral.transportBounded hcarry (Recognition.waveBB t) z)
  have hL (t : ℝ) : (Q t).L = (-2 * t) • P.B d := by
    ext x
    simp only [Q, WickForm.sub, WickForm.translated, sub_apply, add_apply,
      map_smul, smul_apply, smul_eq_mul]
    ring
  have hR (t : ℝ) : (Q t).r = -t * P.L d - t ^ 2 * P.B d d := by
    simp only [Q, WickForm.sub, WickForm.translated, map_smul, smul_apply, smul_eq_mul]
    ring
  let C := 4 * ‖P.B d‖ ^ 2 + (|P.L d| + |P.B d d|) ^ 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hm : ∀ᶠ t : ℝ in 𝓝 0, (Q t).moment b ≤ C * t ^ 2 := by
    filter_upwards [(continuous_abs.tendsto (0 : ℝ)).eventually
      (gt_mem_nhds (show |(0 : ℝ)| < 1 by norm_num))] with t ht
    have hzero (i j : ℕ) : (Q t).matrix b i j = 0 := by
      change P.B (b i) (b j) - P.B (b i) (b j) = 0
      exact sub_self _
    have he : (Q t).moment b =
        4 * t ^ 2 * ‖P.B d‖ ^ 2 + t ^ 2 * (P.L d + t * P.B d d) ^ 2 := by
      have hnorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
          (L : E →L[ℝ] ℝ) : ‖(-2 * t) • L‖ = |-2 * t| * ‖L‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      simp only [WickForm.moment, hzero, zero_pow (by decide : 2 ≠ 0), tsum_zero,
        mul_zero, zero_add, hL, hR, hnorm, mul_pow, sq_abs]
      ring
    have htB : |t * P.B d d| ≤ |P.B d d| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.le
    have habs : |P.L d + t * P.B d d| ≤ |P.L d| + |P.B d d| :=
      (abs_add_le _ _).trans (add_le_add_right htB _)
    have hs := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hs
    rw [he]
    calc
      _ ≤ 4 * t ^ 2 * ‖P.B d‖ ^ 2 + t ^ 2 * (|P.L d| + |P.B d d|) ^ 2 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hs (sq_nonneg t)) _
      _ = C * t ^ 2 := by dsimp only [C]; ring
  have hVLip : ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝 0, ‖V t S.vac - S.vac‖ ≤ K * |t| := by
    refine ⟨Real.sqrt C * |r|, ?_⟩
    filter_upwards [hm] with t ht
    refine ((Q t).vac_bound S b r).trans ?_
    calc
      _ ≤ Real.sqrt (C * t ^ 2) * |r| :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht) (abs_nonneg _)
      _ = _ := by rw [Real.sqrt_mul hC, Real.sqrt_sq_eq_abs, mul_right_comm]
  have hVderiv : HasDerivAt (fun t => ⟪S.vac, V t S.vac⟫_ℂ)
      (Complex.I * (-r * P.L d : ℝ)) 0 := by
    have hscalar : HasDerivAt (fun t : ℝ => (1 : ℂ) + Complex.I * (r : ℂ) * (Q t).r)
        (Complex.I * (-r * P.L d : ℝ)) 0 := by
      have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
      simp_rw [hR, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
      have hd := (((ht.neg.mul_const (P.L d : ℂ)).sub
        ((ht.pow 2).mul_const (P.B d d : ℂ))).const_mul (Complex.I * (r : ℂ))).const_add 1
      simpa [mul_assoc, mul_neg] using hd
    refine weak_taylor (C := 2 * r ^ 2 * C) hscalar ?_
    filter_upwards [hm] with t ht
    have hb := (Q t).remainder S b 0 r
    simp only [S.M_zero, gaussFactor, WickForm.fourier, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Complex.ofReal_zero, neg_zero, zero_div, Complex.exp_zero, map_zero, mul_zero, sub_zero,
      one_mul] at hb
    rw [← sub_sub, mul_assoc (2 * r ^ 2)]
    exact hb.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have hUderiv : HasDerivAt (fun t => ⟪S.vac, U t S.vac⟫_ℂ) 0 0 := by
    simpa [pairAmp, U, Sectors.vac] using
      S.displacement_derivative hf zero_amplitude zero_amplitude
  obtain ⟨z, hz, _⟩ := ordinary_vacuum_graph S hf hstone
  have hUcont : ContinuousAt (fun t => U t S.vac) 0 :=
    ((hstone.2 S.vac z).mpr hz).continuousAt
  obtain ⟨w, hw, hweak⟩ := stone_product U V hB hU0 hV0 S.vac
    (S.displacement_local hf zero_amplitude) hVLip
  have hgraph : Graph A.operator (T S.vac) (T w) := by
    apply (Spectral.transportGraph hcarry Recognition.freqMeas _ _).mpr
    change Graph B.operator (T.symm (T S.vac)) (T.symm (T w))
    simpa only [T.symm_apply_apply] using hw
  have hpair : ⟪S.vac, w⟫_ℂ = (-r * P.L d : ℝ) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    simpa only [zero_add] using hweak S.vac 0 _ hUcont hUderiv hVderiv
  refine ⟨hgraph.choose, ?_⟩
  change (∫ e, e ∂A.law (T S.vac)) = _
  rw [← Spectral.operatorPair hgraph, T.inner_map_map,
    hpair, Complex.ofReal_re]

set_option maxHeartbeats 550000 in
/-- The ordinary field mean in a cut-displaced vacuum consists of the Weyl
scalar and the linear Wick coefficient of the shear. -/
theorem cut_displaced_mean {c : Constants} (a : Shear c) (S : Sectors H) (b : WhiteBasis)
    (hf : Amplitude f) (hg : Amplitude g) (hstone : Stone A (fun t => S.displacement (t • f))) :
    a.W S b g S.vac ∈ A.operator.domain ∧ rawMean A (a.W S b g S.vac) =
      2 * (pairAmp g f).im + (3 / c.hbar) * a.A (shift g) (shift g) (shift f) := by
  let v := a.twist S b (shift g) S.vac
  obtain ⟨hv, hm⟩ := twist_mean S b (a.form (shift g)) (-1 / c.hbar) hf hstone
  have hgraph : Graph A.operator v (A.operator ⟨v, hv⟩) := ⟨hv, rfl⟩
  have hd := weyl_graph (W := S.displacement) (fun ha hb u => S.displacement_mul ha hb u)
    S.displacement_zero hstone hf hg hgraph
  change S.displacement g v ∈ A.operator.domain ∧ rawMean A (S.displacement g v) = _
  refine ⟨hd.choose, ?_⟩
  have hnorm : ‖v‖ = 1 :=
    ((a.twist S b (shift g)).norm_map S.vac).trans S.vac_norm
  rw [weyl_rawMean_unit (W := S.displacement) (fun ha hb u => S.displacement_mul ha hb u) S.displacement_zero
    hstone hf hg hgraph hnorm]
  change rawMean A ((a.form (shift g)).action S b (-1 / c.hbar) S.vac) + _ = _
  rw [hm, a.form_L]
  ring

end QG.Scalar.Fields
