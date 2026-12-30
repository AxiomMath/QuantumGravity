import QG.Scalar.Geometry.Normalization.PriorGaussianCoordinates
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Gaussian averages of Weyl entries in the actual finite Fock carrier. -/

noncomputable section

open Filter MeasureTheory Matrix GaussianFourier
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration

variable {m n : ℕ} {p : Prior} {S : Tangent} {H : Hilbert} {ħ : ℝ}

def carrierRadius (z : PhaseLabel m) : ℝ := ∑ i, z i ^ 2

theorem carrierRadius_nonneg (z : PhaseLabel m) : 0 ≤ carrierRadius z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem carrierRadius_norm (z : PhaseLabel m) :
    ‖complexLabel z‖ ^ 2 = carrierRadius z := by
  rw [complexLabel_norm_sq]
  simp only [dotProduct, carrierRadius, pow_two]

private theorem complexLabel_real_smul (t : ℝ) (z : PhaseLabel m) :
    complexLabel (t • z) = (t : ℂ) • complexLabel z := by
  apply PiLp.ext
  intro i
  change complexLabel (t • z) i = (t : ℂ) * complexLabel z i
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Pi.smul_apply, smul_eq_mul]

private theorem fock_coherent_pair (F : Fock H ħ) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    ⟪F.expVec f,F.expVec g⟫_ℂ = Complex.exp (pairAmp f g) := by
  apply (F.inner _ _).unique
  exact (exponential_sum f g).congr_fun fun n =>
    sectorInner_congr (F.exponential f hf n) (F.exponential g hg n)

theorem fock_coherent_entry (F : Fock H ħ) {f g a : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (ha : Amplitude a) :
    ⟪F.expVec f,F.D a (F.expVec g)⟫_ℂ =
      Complex.exp (pairAmp f g - pairAmp a a / 2 + (pairAmp f a - pairAmp a g)) := by
  rw [F.ordinary _ _ ha hg, inner_smul_right, fock_coherent_pair F hf (amplitude_add ha hg),
    ← Complex.exp_add, pair_add_right ha hg hf]
  congr 1
  ring

private def entryCoeff (u v : EuclideanSpace ℂ (Fin m)) : PhaseIndex m → ℂ :=
  Sum.elim (fun i => conj (u i) - v i) (fun i => Complex.I * (conj (u i) + v i))

private theorem entryCoeff_eval (u v : EuclideanSpace ℂ (Fin m)) (z : PhaseLabel m) :
    ⟪u,complexLabel z⟫_ℂ - ⟪complexLabel z,v⟫_ℂ =
      ∑ i, entryCoeff u v i * (z i : ℂ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hz : complexLabel z i = (z (.inl i) : ℂ) + Complex.I * (z (.inr i) : ℂ) := by
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  rw [RCLike.inner_apply', RCLike.inner_apply', hz, map_add, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_ofReal]
  change _ = (conj (u i) - v i) * _ + (Complex.I * (conj (u i) + v i)) * _
  ring

private theorem entryCoeff_square (u v : EuclideanSpace ℂ (Fin m)) :
    (∑ i, entryCoeff u v i ^ 2) = -4 * ⟪u,v⟫_ℂ := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [entryCoeff, Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply']
  calc
    (conj (u i) - v i) ^ 2 + (Complex.I * (conj (u i) + v i)) ^ 2 =
        (conj (u i) - v i) ^ 2 + Complex.I ^ 2 * (conj (u i) + v i) ^ 2 := by ring
    _ = _ := by rw [Complex.I_sq]; ring

def gaussianWeylWeight (z : PhaseLabel m) : ℝ := Real.exp (-carrierRadius z)

def gaussianWeylRate (t : ℝ) : ℝ := 1 - t ^ 2 / (1 + t ^ 2 / 2)

/-- In coherent matrix entries the Gaussian Weyl average is a scalar
multiple of the ordinary occupation damping kernel. The averaging
measure here is Lebesgue measure on all real label coordinates. -/
theorem carrier_gaussianWeyl_coherent (F : Fock H ħ) (D : Difference p n S)
    (b : OrthonormalBasis (Fin m) ℂ (carrier D)) (t : ℝ) (x y : PhaseLabel m) :
    (∫ z : PhaseLabel m, (gaussianWeylWeight z : ℂ) *
      ⟪F.expVec (ampLabel D b x), F.D (ampLabel D b (t • z)) (F.expVec (ampLabel D b y))⟫_ℂ) =
      ((Real.pi / (1 + t ^ 2 / 2)) ^ m : ℝ) *
        Complex.exp ((gaussianWeylRate t : ℂ) * pairAmp (ampLabel D b x) (ampLabel D b y)) := by
  let B : ℝ := 1 + t ^ 2 / 2
  have hB : 0 < B := by dsimp [B]; positivity
  let u := complexLabel x
  let v := complexLabel y
  let c := fun i => (t : ℂ) * entryCoeff u v i
  have hBsum (z : PhaseLabel m) : ((carrierRadius z : ℝ) : ℂ) = ∑ i, (z i : ℂ) ^ 2 := by
    simp [carrierRadius]
  have hself (z : PhaseLabel m) : pairAmp (ampLabel D b (t • z)) (ampLabel D b (t • z)) =
      (t : ℂ) ^ 2 * (carrierRadius z : ℂ) := by
    rw [ampLabel_inner, inner_self_eq_norm_sq_to_K, complexLabel_real_smul, norm_smul,
      Complex.norm_real, Real.norm_eq_abs]
    have he : (|t| * ‖complexLabel z‖) ^ 2 = t ^ 2 * carrierRadius z := by
      rw [mul_pow, sq_abs, carrierRadius_norm]
    change ((|t| * ‖complexLabel z‖ : ℝ) : ℂ) ^ 2 = _
    rw [← Complex.ofReal_pow, he, Complex.ofReal_mul, Complex.ofReal_pow]
  have hlinear (z : PhaseLabel m) :
      pairAmp (ampLabel D b x) (ampLabel D b (t • z)) -
        pairAmp (ampLabel D b (t • z)) (ampLabel D b y) =
      ∑ i, c i * (z i : ℂ) := by
    rw [ampLabel_inner, ampLabel_inner, complexLabel_real_smul, inner_smul_right,
      inner_smul_left, Complex.conj_ofReal, ← mul_sub, entryCoeff_eval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (mul_assoc _ _ _).symm
  have hfun (z : PhaseLabel m) : (gaussianWeylWeight z : ℂ) *
        ⟪F.expVec (ampLabel D b x), F.D (ampLabel D b (t • z)) (F.expVec (ampLabel D b y))⟫_ℂ =
      Complex.exp (pairAmp (ampLabel D b x) (ampLabel D b y)) *
        Complex.exp (-(B : ℂ) * ∑ i, (z i : ℂ) ^ 2 + ∑ i, c i * z i) := by
    rw [fock_coherent_entry F (ampLabel_valid D b x) (ampLabel_valid D b y)
      (ampLabel_valid D b (t • z)), gaussianWeylWeight, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add, hself, hlinear]
    congr 1
    simp only [B, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_ofNat, hBsum]
    ring
  simp_rw [hfun]
  rw [integral_const_mul, integral_cexp_neg_mul_sum_add (show 0 < (B : ℂ).re by simpa) c]
  have hm : (Fintype.card (PhaseIndex m) : ℂ) / 2 = (m : ℂ) := by
    simp [PhaseIndex]
  rw [hm, Complex.cpow_natCast, ← Complex.ofReal_div, ← Complex.ofReal_pow]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  have hcs : (∑ i, c i ^ 2) = (t : ℂ) ^ 2 * (-4 * ⟪u,v⟫_ℂ) := by
    simp only [c, mul_pow, ← Finset.mul_sum, entryCoeff_square]
  rw [hcs, ampLabel_inner D b x y]
  change ⟪u,v⟫_ℂ + (t : ℂ) ^ 2 * (-4 * ⟪u,v⟫_ℂ) / (4 * (B : ℂ)) =
    (gaussianWeylRate t : ℂ) * ⟪u,v⟫_ℂ
  have hBc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  simp only [gaussianWeylRate, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
    Complex.ofReal_pow]
  change _ = (1 - (t : ℂ) ^ 2 / (B : ℂ)) * _
  field_simp
  ring

end QG.Scalar.Geometry.PriorGaussian
