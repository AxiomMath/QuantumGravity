import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsAxial
import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularShift
import QG.Boson.Primitive
import QG.Boson.WhiteActions
import QG.ScalarModel.Amplitudes
import QG.Cosmology.Model.Parity

/-! The literal fixed-annulus inverse shear fixes the translated scalar radial orbit. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Boson

open private screenPair from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsAxial
open private even_diag from QG.Boson.Primitive
open private space_congr from QG.Boson.WhiteActions

set_option maxHeartbeats 900000

private def fixedAnnularMatterCoefficient (c : Constants) (lo hi a b d : ℝ) : ℂ :=
  if a ∈ Icc lo hi ∧ b ∈ Icc lo hi ∧ d ∈ Icc lo hi then
    (c.kappa * ((2 * Real.pi) ^ (-3/2 : ℝ) : ℝ) : ℂ) /
      ((2 * (a * b * d) : ℝ) : ℂ) / ((a + b + d : ℝ) : ℂ)
  else 0

private def fixedAnnularMatter (c : Constants) (lo hi : ℝ) (f g : Amp)
    (p : Space3 × Space3) : ℂ :=
  let q := -p.1 - p.2
  (fixedAnnularMatterCoefficient c lo hi ‖p.1‖ ‖p.2‖ ‖q‖ *
    white c.hbar f p.2 sc * white c.hbar f q sc) *
      screenPair (white c.hbar g p.1) p.2 q

private theorem fixedAnnularMatter_polarize (c : Constants) (lo hi : ℝ) (f g : Amp)
    (hf : ∀ k i j, f k (tt i j) = 0) (p : Space3 × Space3) :
    regularEnergyAnnularCubicDensity c lo hi (g+f) p +
      regularEnergyAnnularCubicDensity c lo hi (g-f) p -
        2 * regularEnergyAnnularCubicDensity c lo hi g p =
      2 * fixedAnnularMatter c lo hi f g p := by
  have hAdd (k : Space3) :
      waveTensor (white c.hbar (g+f)) k = waveTensor (white c.hbar g) k := by
    funext x
    ext i j
    simp only [waveTensor, Matrix.of_apply, white, Pi.add_apply, hf, add_zero]
  have hSub (k : Space3) :
      waveTensor (white c.hbar (g-f)) k = waveTensor (white c.hbar g) k := by
    funext x
    ext i j
    simp only [waveTensor, Matrix.of_apply, white, Pi.sub_apply, hf, sub_zero]
  have hAnn : planeTriple p ∈ regularEnergyAnnularShell lo hi ↔
      ‖p.1‖ ∈ Icc lo hi ∧ ‖p.2‖ ∈ Icc lo hi ∧ ‖-p.1-p.2‖ ∈ Icc lo hi := by
    change (∀ i, ‖planeTriple p i‖ ∈ Icc lo hi) ↔ _
    refine ⟨fun h => ⟨h 0, h 1, h 2⟩, ?_⟩
    rintro ⟨h₀, h₁, h₂⟩ i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  unfold regularEnergyAnnularCubicDensity
  by_cases hp : planeTriple p ∈ regularEnergyAnnularShell lo hi
  · simp only [indicator_of_mem hp]
    simp only [cubicKernel, hAdd, hSub, fixedAnnularMatter, fixedAnnularMatterCoefficient,
      ite_eq_left (hAnn.mp hp), Fin.prod_univ_three, Fin.sum_univ_three, planeTriple,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    simp only [white, Pi.add_apply, Pi.sub_apply, hf, add_zero, sub_zero, screenPair, Fin.sum_univ_three]
    push_cast
    ring
  · have hn := mt hAnn.mpr hp
    simp only [indicator_of_notMem hp, fixedAnnularMatter, fixedAnnularMatterCoefficient,
      ite_eq_right hn, zero_mul, mul_zero, add_zero, sub_zero]

private theorem fixedAnnularMatter_integral_zero (c : Constants) (lo hi : ℝ) (f g : Amp)
    (hg : Amplitude g) (hI : Integrable (fixedAnnularMatter c lo hi f g))
    (a : Space3) (F : ℝ → ℂ)
    (hf : ∀ p, f p sc = Complex.exp (Complex.I * (-⟪p,a⟫_ℝ : ℝ)) * F ‖p‖) :
    (∫ p, fixedAnnularMatter c lo hi f g p) = 0 := by
  have hProduct : (volume : Measure (Space3 × Space3)) = volume.prod volume := rfl
  rw [hProduct] at hI ⊢
  rw [integral_prod _ hI]
  apply integral_eq_zero_of_ae
  filter_upwards [hg.2, Measure.ae_ne volume (0 : Space3)] with p hp hp₀
  have hScreen : Screen p (white c.hbar g p) := by
    refine ⟨fun i j => by simp only [white, hp.1 i j], ?_, fun j => ?_⟩
    · simp only [white, ← Finset.mul_sum, hp.2.1, mul_zero]
    · simp only [white]
      calc
        _ = (Real.sqrt (c.hbar * ‖p‖ / 2) : ℂ) *
            ∑ i, (p i : ℂ) * g p (tt i j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hp.2.2, mul_zero]
  let weight (r s : ℝ) := fixedAnnularMatterCoefficient c lo hi ‖p‖ r s *
    (Complex.exp (Complex.I * (⟪p,a⟫_ℝ : ℝ))) *
    ((Real.sqrt (c.hbar * r / 2) : ℂ) * F r) * ((Real.sqrt (c.hbar * s / 2) : ℂ) * F s)
  have hFactor (q : Space3) : fixedAnnularMatter c lo hi f g (p,q) =
      weight ‖q‖ ‖-p-q‖ * screenPair (white c.hbar g p) q (-p-q) := by
    have hPhase : Complex.exp (Complex.I * (-⟪q,a⟫_ℝ : ℝ)) *
        Complex.exp (Complex.I * (-⟪-p-q,a⟫_ℝ : ℝ)) =
          Complex.exp (Complex.I * (⟪p,a⟫_ℝ : ℝ)) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [inner_sub_left, inner_neg_left]
      push_cast
      ring
    simp only [fixedAnnularMatter, weight, white, hf]
    rw [← hPhase]
    ring
  simp_rw [hFactor]
  exact regularEnergy_integral_axial_screenPair_eq_zero hp₀ hScreen weight

private theorem regularEnergyAnnularCubicDensity_congr (c : Constants) (lo hi : ℝ)
    {f g : Amp} (h : f =ᵐ[volume] g) :
    regularEnergyAnnularCubicDensity c lo hi f =ᵐ[volume]
      regularEnergyAnnularCubicDensity c lo hi g := by
  have hlegs : ∀ᵐ p ∂volume, ∀ i, f (planeTriple p i) = g (planeTriple p i) :=
    ae_all_iff.mpr (plane_leg_congr h)
  filter_upwards [hlegs] with p hp
  have hw (i : Fin 3) :
      waveTensor (white c.hbar f) (planeTriple p i) =
        waveTensor (white c.hbar g) (planeTriple p i) := by
    funext x
    simp only [waveTensor, white, hp]
  unfold regularEnergyAnnularCubicDensity
  by_cases hmem : planeTriple p ∈ regularEnergyAnnularShell lo hi
  · simp only [indicator_of_mem hmem, cubicKernel, hw, white, hp]
  · simp only [indicator_of_notMem hmem]

/-- The literal cubic's contraction of two translated radial scalar
amplitudes with any screened real-frame test is zero. -/
theorem regularEnergyAnnularForm_translated_radial_eq_zero
    {c : Constants} {lo hi : ℝ} (A : RegularEnergyAnnularCubic c lo hi)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (u v : realFrameSpace) {f : Amp}
    (hf : Amplitude f) (hRep : frameRep u =ᵐ[volume] f)
    (hTT : ∀ k i j, f k (tt i j) = 0)
    (a : Space3) (F : ℝ → ℂ)
    (hScalar : ∀ p, f p sc = Complex.exp (Complex.I * (-⟪p,a⟫_ℝ : ℝ)) * F ‖p‖) :
    A.form u u v = 0 := by
  let g := frameRep v
  let D := regularEnergyAnnularCubicDensity c lo hi
  let M := fixedAnnularMatter c lo hi f g
  have hg : Amplitude g := (frameRep_real v).1
  have hPlus : Integrable (D (g+f)) :=
    regularEnergyAnnularCubicDensity_integrable c hlo hhi (amplitude_add hg hf)
  have hMinus : Integrable (D (g-f)) :=
    regularEnergyAnnularCubicDensity_integrable c hlo hhi (amplitude_sub hg hf)
  have hBase : Integrable (D g) :=
    regularEnergyAnnularCubicDensity_integrable c hlo hhi hg
  have hRaw : Integrable (fun p => (2 : ℂ) * M p) :=
    ((hPlus.add hMinus).sub (hBase.const_mul 2)).congr (Eventually.of_forall
      (fixedAnnularMatter_polarize c lo hi f g hTT))
  have hMixed : Integrable M := by
    convert hRaw.const_mul (1 / 2 : ℂ) using 1
    funext p
    change M p = (1 / 2 : ℂ) * (2 * M p)
    ring
  have hZero : (∫ p, M p) = 0 :=
    fixedAnnularMatter_integral_zero c lo hi f g hg hMixed a F hScalar
  have hCombined : (∫ p, D (g+f) p + D (g-f) p - (2 : ℂ) * D g p) =
      ∫ p, (2 : ℂ) * M p :=
    integral_congr_ae (Eventually.of_forall (fixedAnnularMatter_polarize c lo hi f g hTT))
  have hiAdd := integral_add hPlus hMinus
  have hiSub := integral_sub (hPlus.add hMinus) (hBase.const_mul (2 : ℂ))
  simp only [Pi.add_apply] at hiSub
  rw [hiSub, hiAdd, integral_const_mul, integral_const_mul, hZero, mul_zero] at hCombined
  have hePlus : A.form (v+u) (v+u) (v+u) = (∫ p, D (g+f) p).re := by
    rw [A.diagonal]
    have hFrame : frameRep (v+u : realFrameSpace) =ᵐ[volume] g+f :=
      (frameRep_add (v : RealFrameAmbient) (u : RealFrameAmbient)).trans
        (EventuallyEq.rfl.add hRep)
    exact congrArg Complex.re
      (integral_congr_ae (regularEnergyAnnularCubicDensity_congr c lo hi hFrame))
  have heMinus : A.form (v-u) (v-u) (v-u) = (∫ p, D (g-f) p).re := by
    rw [A.diagonal]
    exact congrArg Complex.re (integral_congr_ae
      (regularEnergyAnnularCubicDensity_congr c lo hi
        ((frameRep_sub v u).trans (EventuallyEq.rfl.sub hRep))))
  have hEven := even_diag A.form A.swap₁ A.swap₂ v u
  rw [hePlus, heMinus, A.diagonal v] at hEven
  have hRe := congrArg Complex.re hCombined
  norm_num [Complex.sub_re, Complex.add_re, Complex.mul_re] at hRe
  have hForm : A.form v u u = 0 := by linarith only [hRe, hEven]
  rw [A.swap₂ u u v, A.swap₁ u v u, hForm]

/-- The reference shift is zero almost everywhere for every spatial
translate of a scalar radial amplitude, with respect to ordinary
Cartesian momentum Lebesgue measure. -/
theorem regularEnergyAnnularShift_translated_radial_eq_zero
    {c : Constants} {lo hi : ℝ} (A : RegularEnergyAnnularCubic c lo hi)
    (hlo : 0 < lo) (hhi : lo ≤ hi) {w : Amp} (hw : Amplitude w) (hs : ScalarOnly w)
    (F : ℝ → ℂ) (hF : ∀ᵐ k ∂volume, w k sc = F ‖k‖) (a : Space3) :
    regularEnergyAnnularShift A (DS.translate a w) =ᵐ[volume] 0 := by
  let w' : Amp := fun k i => if i = sc then F ‖k‖ else 0
  have hEq : w =ᵐ[volume] w' := by
    filter_upwards [hs,hF] with k hsk hFk
    funext i
    rcases i with ⟨i,j⟩ | ⟨⟩
    · simpa [w', sc, tt] using hsk i j
    · exact hFk
  have hw' : Amplitude w' :=
    ⟨fun i => (hw.1 i).ae_eq (hEq.mono fun k hk => congrFun hk i), by
      filter_upwards [hw.2, hEq] with k hk he
      exact he ▸ hk⟩
  have hTranslate : DS.translate a w = spaceAmp a w := by
    funext k i
    simp [DS.translate, spaceAmp, cis, real_inner_comm k a, mul_neg, neg_mul]
  let z := spaceAmp a w'
  let f := spaceAmp a (shiftAmp w')
  have hz : Amplitude z := space_valid a hw'
  have hf : Amplitude f := space_valid a (shift_real hw').1
  have hRep : frameRep (shift (DS.translate a w)) =ᵐ[volume] f := by
    rw [hTranslate, shift_congr (space_valid a hw) hz (space_congr a hEq)]
    exact (shift_rep hz).trans (EventuallyEq.of_eq (space_shiftAmp a w'))
  have hTT (k : Space3) (i j : Axis) : f k (tt i j) = 0 := by
    simp [f, spaceAmp, shiftAmp, rotateScalar, undoScalar, signAmp, realMate, w', sc, tt]
  let G (r : ℝ) := -Complex.I * (Complex.I * F r - conj (Complex.I * F r))
  have hG (p : Space3) : f p sc = Complex.exp (Complex.I * (-⟪p,a⟫_ℝ : ℝ)) * G ‖p‖ := by
    simp only [f, G, spaceAmp, shiftAmp, rotateScalar, undoScalar, signAmp, realMate, w',
      ite_true, neg_mul, neg_neg, norm_neg, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Complex.ofReal_neg, mul_neg, real_inner_comm a p]
  let U := shift (DS.translate a w)
  have hRiesz : regularEnergyAnnularRiesz A U U = 0 := by
    have h := regularEnergyAnnularRiesz_inner A U U (regularEnergyAnnularRiesz A U U)
    rw [regularEnergyAnnularForm_translated_radial_eq_zero A hlo hhi U _ hf hRep hTT a G hG,
      mul_zero, real_inner_self_eq_norm_sq] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  exact (regularEnergyAnnularShift_rep A _).trans (hRiesz ▸ config_zero)

end QG.Scalar.Fields
