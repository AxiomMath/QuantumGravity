import QG.ScalarModel.Amplitudes
import QG.Boson.Cut

/-! Weyl displacement of the generator graph, centered norms and first moments. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Fields
open ScalarModel Boson

variable {H : Hilbert} {W : Amp → Unitary H H} {A : Spectrum H} {f g : Amp}
    {v y : H.E}

/-- Displacing the input translates the Stone generator by the scalar
determined by the Weyl commutation law. -/
theorem weyl_graph
    (hmul : ∀ {a b : Amp}, Amplitude a → Amplitude b → ∀ u : H.E,
      W a (W b u) = ordinaryPhase a b • W (a + b) u)
    (hzero : ∀ u : H.E, W 0 u = u)
    (hstone : Stone A (fun t => W (t • f))) (hf : Amplitude f) (hg : Amplitude g)
    (h : Graph A.operator v y) :
    Graph A.operator (W g v) (W g (y + (2 * (pairAmp g f).im) • v)) := by
  let c : ℝ := 2 * (pairAmp g f).im
  let e (t : ℝ) : ℂ := Complex.exp (Complex.I * (t * c : ℝ))
  have hcomm (t : ℝ) : W (t • f) (W g v) = e t • W g (W (t • f) v) := by
    have ht : Amplitude (t • f) := amplitude_smul (t : ℂ) hf
    have hphase : ordinaryPhase (t • f) g = e t * ordinaryPhase g (t • f) := by
      dsimp only [e]
      rw [ordinaryPhase_eq, ordinaryPhase_eq, ← Complex.exp_add]
      congr 1
      change (pairAmp g ((t : ℂ) • f) - pairAmp ((t : ℂ) • f) g) / 2 =
        Complex.I * (t * c : ℝ) +
          (pairAmp ((t : ℂ) • f) g - pairAmp g ((t : ℂ) • f)) / 2
      simp only [pair_smul_left, pair_smul_right, Complex.conj_ofReal, c]
      push_cast
      linear_combination -(t : ℂ) * pair_skew g f
    rw [hmul ht hg, hmul hg ht, add_comm g (t • f), smul_smul, hphase]
  have he : HasDerivAt e (Complex.I * (c : ℂ)) 0 := by
    simpa [e, mul_comm] using
      (((((hasDerivAt_id' (0 : ℝ)).mul_const c).ofReal_comp).const_mul Complex.I).cexp)
  let T := ((W g).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)
  have hd := T.hasFDerivAt.comp_hasDerivAt 0 ((hstone.2 v y).mpr h)
  change HasDerivAt (fun t => W g (W (t • f) v)) (W g (Complex.I • y)) 0 at hd
  apply (hstone.2 _ _).mp
  simp_rw [hcomm]
  have hp := he.fun_smul hd
  have he0 : e 0 = 1 := by simp [e]
  rw [he0, one_smul, zero_smul, hzero] at hp
  simpa only [map_add, ← Complex.coe_smul, map_smul, smul_add, ← mul_smul] using hp

/-- A translation of the center leaves the exact graph residual norm invariant. -/
theorem weyl_centered_norm (W : Amp → Unitary H H) (f g : Amp) (v y : H.E) (a : ℝ) :
    ‖W g (y + (2 * (pairAmp g f).im) • v) -
      (a + 2 * (pairAmp g f).im) • W g v‖ = ‖y - a • v‖ := by
  rw [← map_real_smul (W g) (W g).continuous, ← map_sub, LinearIsometryEquiv.norm_map,
    add_smul, add_sub_add_right_eq_sub]

theorem weyl_rms
    (hmul : ∀ {a b : Amp}, Amplitude a → Amplitude b → ∀ u : H.E,
      W a (W b u) = ordinaryPhase a b • W (a + b) u)
    (hzero : ∀ u : H.E, W 0 u = u)
    (hstone : Stone A (fun t => W (t • f))) (hf : Amplitude f) (hg : Amplitude g)
    {a δ : ℝ} (h : rms A v a δ) :
    rms A (W g v) (a + 2 * (pairAmp g f).im) δ := by
  obtain ⟨y, hy, hδ⟩ := h
  exact ⟨_, weyl_graph hmul hzero hstone hf hg hy,
    (weyl_centered_norm W f g v y a).trans_lt hδ⟩

/-- The first moment of the generator shifts by the Weyl scalar times the
mass of the vector's spectral law. -/
theorem weyl_rawMean
    (hmul : ∀ {a b : Amp}, Amplitude a → Amplitude b → ∀ u : H.E,
      W a (W b u) = ordinaryPhase a b • W (a + b) u)
    (hzero : ∀ u : H.E, W 0 u = u)
    (hstone : Stone A (fun t => W (t • f))) (hf : Amplitude f) (hg : Amplitude g)
    (h : Graph A.operator v y) :
    rawMean A (W g v) = rawMean A v + (2 * (pairAmp g f).im) * ‖v‖ ^ 2 := by
  have hpair {u w : H.E} (huw : Graph A.operator u w) :
      (⟪u, w⟫_ℂ).re = rawMean A u := by
    rw [Recognition.graphDiag A Recognition.freqMeas huw]
    change (∫ e : ℝ, (e : ℂ) ∂A.law u).re = ∫ e, e ∂A.law u
    rw [integral_complex_ofReal, Complex.ofReal_re]
  have hnorm : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  rw [← hpair (weyl_graph hmul hzero hstone hf hg h), ← hpair h,
    LinearIsometryEquiv.inner_map_map, inner_add_right, ← Complex.coe_smul, inner_smul_right,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hnorm]

theorem weyl_rawMean_unit
    (hmul : ∀ {a b : Amp}, Amplitude a → Amplitude b → ∀ u : H.E,
      W a (W b u) = ordinaryPhase a b • W (a + b) u)
    (hzero : ∀ u : H.E, W 0 u = u)
    (hstone : Stone A (fun t => W (t • f))) (hf : Amplitude f) (hg : Amplitude g)
    (h : Graph A.operator v y) (hv : ‖v‖ = 1) :
    rawMean A (W g v) = rawMean A v + 2 * (pairAmp g f).im := by
  rw [weyl_rawMean hmul hzero hstone hf hg h, hv, one_pow, mul_one]

end QG.Scalar.Fields
