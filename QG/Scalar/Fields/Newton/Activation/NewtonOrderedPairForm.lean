import QG.Scalar.Fields.Newton.Cubic.NewtonCubicPairForm
import QG.Scalar.Fields.Operators.Translate

/-! Imaginary paired-power estimates for one ordered product of ordinary Stone generators. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral
open private cubic_pair_power_pairing from QG.Scalar.Fields.Newton.Cubic.NewtonCubicPairForm
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private labelWeight_nonneg labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem ordinary_pair_im {H : Hilbert} (S : Sectors H) {a b : Amp}
    (ha : Amplitude a) (hb : Amplitude b) {X Y : Spectrum H}
    (hX : Stone X (fun t => S.displacement (t • a)))
    (hY : Stone Y (fun t => S.displacement (t • b)))
    {v u z r : H.E} (hXu : Graph X.operator v u)
    (hYz : Graph Y.operator v z) (hYr : Graph Y.operator u r) :
    (⟪u,z⟫_ℂ).im = (pairAmp a b).im * ‖v‖^2 := by
  let W (t : ℝ) := S.displacement (t • b)
  let c : ℝ := 2 * (pairAmp b a).im
  have hScalar (t : ℝ) : 2 * (pairAmp (t • b) a).im = t * c := by
    simp only [← Complex.coe_smul, pair_smul_left, Complex.conj_ofReal, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, c]
    ring
  have hXSym := symmetricOfSelfAdjoint (X.real id measurable_id)
  have hEq (t : ℝ) : ⟪u, W t v⟫_ℂ =
      ⟪v, W t u⟫_ℂ + ((t * c : ℝ) : ℂ) * ⟪v, W t v⟫_ℂ := by
    have hTranslated := weyl_graph (W := S.displacement)
      (fun hf hg w => S.displacement_mul hf hg w) S.displacement_zero hX ha
      (line_valid hb t) hXu
    rw [hScalar t] at hTranslated
    calc
      _ = ⟪v, W t (u + (t * c) • v)⟫_ℂ := symmetricPair hXSym hXu hTranslated
      _ = _ := by rw [map_add, ← Complex.coe_smul, map_smul, inner_add_right, inner_smul_right]
  have hW0 (w : H.E) : W 0 w = w := by simp only [W, zero_smul, S.displacement_zero]
  have hv : HasDerivAt (fun t => W t v) (Complex.I • z) 0 := (hY.2 _ _).mpr hYz
  have hu : HasDerivAt (fun t => W t u) (Complex.I • r) 0 := (hY.2 _ _).mpr hYr
  have hLeft := (hasDerivAt_const (0 : ℝ) u).inner ℂ hv
  have hRight := ((hasDerivAt_const (0 : ℝ) v).inner ℂ hu).add
    ((((hasDerivAt_id' (0 : ℝ)).mul_const c).ofReal_comp).mul
      ((hasDerivAt_const (0 : ℝ) v).inner ℂ hv))
  have hDeriv := hLeft.unique (hRight.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => hEq t))
  simp only [hW0, inner_zero_left, add_zero, inner_smul_right, one_mul, zero_mul,
    Complex.ofReal_zero] at hDeriv
  have hYSym := symmetricOfSelfAdjoint (Y.real id measurable_id)
  rw [← symmetricPair hYSym hYz hYr, ← inner_conj_symm z u, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at hDeriv
  have hReal := congrArg Complex.re hDeriv
  have hSwap : (pairAmp b a).im = -(pairAmp a b).im := by
    rw [← pair_conj a b, Complex.conj_im]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_im, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_sub, sub_zero,
    c, hSwap] at hReal
  linarith

private theorem ordered_pair_bare_le {f : Amp} (hf : Amplitude f) {m : ℕ}
    (hw : Amplitude (weightAmp (labelWeight m) f)) :
    normAmp f ≤ normAmp (weightAmp (labelWeight m) f) := by
  apply normAmp_le_of_component_le hf hw
  intro k i
  simp only [weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (labelWeight_nonneg m k)]
  exact le_mul_of_one_le_left (norm_nonneg _) (labelWeight_ge_one m k)

/-- The half-order imaginary bound for a single ordered Stone product. -/
theorem newton_ordered_pair_form {H : Hilbert} (S : Sectors H) (c : Constants) (p : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a b : Amp}, Amplitude a → Amplitude b →
      (∀ k, Amplitude (weightAmp (labelWeight k) a)) →
      (∀ k, Amplitude (weightAmp (labelWeight k) b)) →
      ∀ {X Y : Spectrum H}, Stone X (fun t => S.displacement (t • a)) →
      Stone Y (fun t => S.displacement (t • b)) →
      let J := S.jointEnergy c.hbar 1
      ∀ (U V : Module.End ℂ (movingEnergyCore J)),
        (∀ v, Graph X.operator v.val (U v).val) →
        (∀ v, Graph Y.operator v.val (V v).val) →
        ∀ (v : movingEnergyCore J) {y w : H.E},
          Graph (J.power p) v.val y → Graph (J.power ((p : ℝ)+p)) v.val w →
          |(⟪w, ((U*V) v).val⟫_ℂ).im| ≤
            C * normAmp (weightAmp (labelWeight (p+1)) a) *
              normAmp (weightAmp (labelWeight (p+1)) b) * ‖y‖^2 := by
  obtain ⟨K, hK, hAction⟩ := newton_cubic_pair_action S c p
  refine ⟨K+1, by positivity, ?_⟩
  intro a b ha hb hwa hwb X Y hX hY J U V hU hV v y w hy hw
  have hJ : J.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  let yCore : movingEnergyCore J := ⟨y, (Submodule.mem_iInf _).mpr fun n =>
    ((powerProduct hJ hy n (movingCorePower J (p+n) v)).mpr
      (by simpa only [Nat.cast_add] using movingCorePower_graph J (p+n) v)).1⟩
  obtain ⟨T, Q, hQ, hAct, hComm⟩ := hAction ha hb hwa hwb hX hY
  have hPair := cubic_pair_power_pairing hJ p hU hV hAct hComm v yCore hy hw
  have hOrd := symmetricPair (symmetricOfSelfAdjoint (X.real id measurable_id))
    (hU yCore) (hU (V yCore))
  have hCCR := ordinary_pair_im S ha hb hX hY (hU yCore) (hV yCore) (hV (U yCore))
  let A := normAmp (weightAmp (labelWeight (p+1)) a)
  let B := normAmp (weightAmp (labelWeight (p+1)) b)
  have hWeight : |(pairAmp a b).im| ≤ A * B :=
    (Complex.abs_im_le_norm _).trans ((pair_bound ha hb).trans
      (mul_le_mul (ordered_pair_bare_le ha (hwa (p+1))) (ordered_pair_bare_le hb (hwb (p+1)))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hQPrice : |(⟪yCore.val, Q yCore.val⟫_ℂ).im| ≤ K * A * B * ‖y‖^2 := by
    change |(⟪y, Q y⟫_ℂ).im| ≤ _
    calc
      _ ≤ ‖⟪y, Q y⟫_ℂ‖ := Complex.abs_im_le_norm _
      _ ≤ ‖y‖ * ‖Q y‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (K * A * B * ‖y‖) :=
        mul_le_mul_of_nonneg_left ((Q.le_opNorm y).trans
          (mul_le_mul_of_nonneg_right hQ (norm_nonneg y))) (norm_nonneg y)
      _ = _ := by ring
  change |(⟪w, (U (V v)).val⟫_ℂ).im| ≤ (K+1)*A*B*‖y‖^2
  rw [hPair, ← hOrd, Complex.add_im, hCCR]
  calc
    _ ≤ |(pairAmp a b).im| * ‖y‖^2 + |(⟪yCore.val, Q yCore.val⟫_ℂ).im| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖yCore.val‖)]
    _ ≤ A*B*‖y‖^2 + K*A*B*‖y‖^2 :=
      add_le_add (mul_le_mul_of_nonneg_right hWeight (sq_nonneg _)) hQPrice
    _ = _ := by ring

end QG.Scalar.Fields
