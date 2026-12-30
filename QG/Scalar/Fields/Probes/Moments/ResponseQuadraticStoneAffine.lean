import QG.Scalar.Fields.Probes.Moments.ResponseQuadraticTransport
import QG.Scalar.Fields.Returns.Closing.RareReturnWickProduct
import QG.Scalar.Fields.Operators.Lines

/-! Affine action on an ordinary Stone column at a fixed input vector. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Boson

open ScalarModel Recognition
open QG.Scalar.Fields (ordinary_continuous ordinary_line line_valid)
open scoped ComplexConjugate
open private moving_action_derivative from QG.Scalar.Fields.Returns.Closing.RareReturnWickProduct
open private riesz from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

variable {H : Hilbert}

private theorem stone_scaled_label {S : Sectors H} {f : Amp}
    {X : Spectrum H} (hX : Stone X (fun p => S.displacement (p • f)))
    {v y : H.E} (hy : Graph X.operator v y) (t : ℝ) :
    HasDerivAt (fun p : ℝ => S.displacement (p • (t • f)) v)
      (Complex.I • (t • y)) 0 := by
  have h₀ : HasDerivAt (fun p : ℝ => S.displacement (p • f) v) (Complex.I • y) (0*t) := by
    rw [zero_mul]
    exact (hX.2 v y).mpr hy
  have h := h₀.scomp 0 (hasDerivAt_id' (0 : ℝ) |>.mul_const t)
  simpa only [id_eq, Function.comp_def, one_mul, mul_smul, smul_comm t Complex.I] using h

theorem ordinary_stone_affine_label (S : Sectors H) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) {X Y : Spectrum H}
    (hX : Stone X (fun p => S.displacement (p • f)))
    (hY : Stone Y (fun p => S.displacement (p • g)))
    {v y z : H.E} (hy : Graph X.operator v y) (hz : Graph Y.operator v z) (t : ℝ) :
    HasDerivAt (fun p : ℝ => S.displacement (p • (f + t • g)) v)
      (Complex.I • (y + t • z)) 0 := by
  let U (p : ℝ) := S.displacement (p • f)
  let V (p : ℝ) := S.displacement (p • (t • g))
  have hv₀ : V 0 v = v := by simp only [V, zero_smul, S.displacement_zero]
  have hu₀ (w : H.E) : U 0 w = w := by simp only [U, zero_smul, S.displacement_zero]
  have hC (w : H.E) : ContinuousAt (fun p => U p w) 0 := (ordinary_continuous S hf w).continuousAt
  have hU : HasDerivAt (fun p => U p (V 0 v)) (Complex.I • y) 0 := by
    rw [hv₀]
    exact (hX.2 v y).mpr hy
  have hV : HasDerivAt (fun p => V p v) (Complex.I • (t • z)) 0 :=
    stone_scaled_label hY hz t
  have hUV := moving_action_derivative U hC hV hU
  rw [hu₀, ← smul_add] at hUV
  let phase (p : ℝ) := Complex.exp (Complex.I * (((p^2 * t) * (pairAmp f g).im : ℝ) : ℂ))
  have hPhase : HasDerivAt phase 0 0 := by
    dsimp only [phase]
    have hsq : HasDerivAt (fun p : ℝ => p^2) 0 0 := by
      have h := (hasDerivAt_id' (0 : ℝ)).pow 2
      change HasDerivAt (fun p : ℝ => p^2) ((2 : ℝ) * 0^1 * 1) 0 at h
      simpa only [pow_one, mul_zero, zero_mul] using h
    have h := ((((hsq.mul_const t).mul_const (pairAmp f g).im).ofReal_comp).const_mul
      Complex.I).cexp
    simpa using h
  have hPhase₀ : phase 0 = 1 := by simp [phase]
  have hprod := hPhase.smul hUV
  rw [hPhase₀, one_smul, zero_smul, add_zero] at hprod
  refine hprod.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
  change S.displacement ((p : ℂ) • (f + (t : ℂ) • g)) v =
    phase p • S.displacement ((p : ℂ) • f)
      (S.displacement ((p : ℂ) • ((t : ℂ) • g)) v)
  symm
  dsimp only [phase]
  rw [S.displacement_mul (amplitude_smul _ hf) (amplitude_smul _ (amplitude_smul _ hg)),
    smul_smul, ordinaryPhase, pair_smul_left, pair_smul_right, pair_smul_right]
  have he : (conj (p : ℂ) * ((p : ℂ) * ((t : ℂ) * pairAmp f g))).im =
      p^2 * t * (pairAmp f g).im := by simp [Complex.mul_im]; ring
  rw [he, ← Complex.exp_add]
  have hzero : Complex.I * ((((p^2*t)*(pairAmp f g).im : ℝ)) : ℂ) +
      -Complex.I * ((((p^2*t)*(pairAmp f g).im : ℝ)) : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero, one_smul, smul_add]

namespace WickForm

/-- The quadratic shear keeps the exact ordinary Stone graph and adds one
    affine correction, with the sign for the conjugated energy calculation. -/
theorem quadratic_action_stone_affine (P : WickForm) (S : Sectors H) (B : WhiteBasis)
    (hLin : P.L = 0) (hScalar : P.r = 0)
    {f : Amp} (hf : Amplitude f) {X Y : Spectrum H}
    (hX : Stone X (fun p => S.displacement (p • f)))
    (hY : Stone Y (fun p => S.displacement
      (p • configuration ((P.translated (shift f)).drift 1))))
    {v y z : H.E} (hy : Graph X.operator v y) (hz : Graph Y.operator v z) (t : ℝ) :
    Graph X.operator (P.action S B t v) (P.action S B t (y - t • z)) := by
  let Q := P.action S B t
  let R := P.action S B (-t)
  let g := configuration ((P.translated (shift f)).drift 1)
  let a := f + (-t) • g
  have hg : Amplitude g := config_valid _
  have ha : Amplitude a := amplitude_add hf (line_valid hg _)
  have he : P.quadraticShearLabel (-t) f =ᵐ[volume] a := by
    have hd (b : ℝ) : (P.translated (shift f)).drift b =
        b • (P.translated (shift f)).drift 1 := by
      change (-b) • (riesz (P.translated (shift f)).L : realFrameSpace) =
        b • (-1 : ℝ) • (riesz (P.translated (shift f)).L : realFrameSpace)
      rw [smul_smul, mul_neg, mul_one]
    rw [quadraticShearLabel, hd]
    exact EventuallyEq.rfl.add (config_smul _ _)
  obtain ⟨A, hA⟩ := stone_exists _ (ordinary_line S (P.quadraticShearLabel_valid (-t) hf))
    (ordinary_continuous S (P.quadraticShearLabel_valid (-t) hf))
  have hAffine := ordinary_stone_affine_label S hf hg hX hY hy hz (-t)
  have hp : Graph A.operator v (y - t • z) := by
    apply (hA.2 _ _).mp
    rw [sub_eq_add_neg, ← neg_smul]
    refine hAffine.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    exact congrArg (fun T : Unitary H H => T v)
      (S.displacement_congr (amplitude_smul (p : ℂ) (P.quadraticShearLabel_valid _ hf))
        (amplitude_smul (p : ℂ) ha) (he.const_smul (p : ℂ)))
  have hInv : ∀ w, R (Q w) = w := by
    intro w
    change P.action S B (-t) (P.action S B t w) = _
    rw [P.group, neg_add_cancel, P.action_zero]
  have hPush : Graph A.operator (R (Q v)) (R (Q (y - t • z))) := by
    rw [hInv, hInv]
    exact hp
  exact (P.quadratic_action_ordinary_graph S B hLin hScalar (-t) hf hX hA).mpr hPush

end WickForm
end QG.Boson
