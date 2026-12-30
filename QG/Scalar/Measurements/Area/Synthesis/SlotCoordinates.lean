import QG.Scalar.Measurements.Area.Synthesis.SlotWickIdentity
import QG.Scalar.Measurements.Area.Synthesis.SlotScales
import QG.Scalar.Measurements.Area.Synthesis.MeshJetCoordinates

/-! The conditional exponent and the marked derivatives expressed in
deterministic white-linear labels and centred Wick kernels. -/

noncomputable section

open Filter MeasureTheory Finset QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition
open QG.Scalar.Laboratory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

structure SlotCoordinateData (ι : Type) where
  realLinear : ι → realFrameSpace
  wickLinear : ι → WickForm
  hessian : ι → ι → realFrameSpace
  symmetric : ∀ i j, hessian i j = hessian j i

namespace SlotCoordinateData

variable {ι : Type} [Fintype ι]

def realValue (E : SlotCoordinateData ι) (v : ι → ℝ) : realFrameSpace :=
  ∑ i, v i • E.realLinear i

def hessianRow (E : SlotCoordinateData ι) (v : ι → ℝ) (i : ι) : realFrameSpace :=
  ∑ j, v j • E.hessian i j

def hessianValue (E : SlotCoordinateData ι) (v w : ι → ℝ) : realFrameSpace :=
  ∑ i, v i • E.hessianRow w i

/-- The imaginary part of the physical Hessian keeps the exact
normalization inherited from the Weyl column. -/
def imaginaryRead (L hbar : ℝ) (x : ℝ) : ℂ := Complex.I * ((x / (L*hbar) : ℝ) : ℂ)

def linearCoeff (E : SlotCoordinateData ι) (b : WhiteBasis) (L : ℝ) (y : ℕ → ℝ) (i : ι) : ℂ :=
  ((whiteLinear b (E.realLinear i) y / 2 : ℝ) : ℂ) +
    Complex.I * (((E.wickLinear i).quadraticPart.random b y / L : ℝ) : ℂ)

def hessianCoeff (E : SlotCoordinateData ι) (b : WhiteBasis) (L hbar : ℝ)
    (y : ℕ → ℝ) (i j : ι) : ℂ :=
  imaginaryRead L hbar (whiteLinear b (E.hessian i j) y)

def exponent (E : SlotCoordinateData ι) (b : WhiteBasis) (L hbar : ℝ)
    (y : ℕ → ℝ) : AffineQuadratic (ι → ℝ) :=
  AffineQuadratic.ofCoordinates 0 (E.linearCoeff b L y) (E.hessianCoeff b L hbar y)
    (fun i j => by rw [hessianCoeff, hessianCoeff, E.symmetric i j])

open private coordinateHessian_apply from QG.Scalar.Measurements.Area.Synthesis.MeshJetCoordinates

theorem exponent_hessian (E : SlotCoordinateData ι) (b : WhiteBasis) (L hbar : ℝ)
    (y : ℕ → ℝ) (v w : ι → ℝ) :
    (E.exponent b L hbar y).hessian v w =
      ∑ i, ∑ j, (v i : ℂ) * w j * E.hessianCoeff b L hbar y i j := by
  exact coordinateHessian_apply _ _ _

theorem hessianRow_ae (E : SlotCoordinateData ι) (b : WhiteBasis) (v : ι → ℝ) :
    ∀ᵐ y ∂Gaussian.law, ∀ i,
      whiteLinear b (E.hessianRow v i) y = ∑ j, v j * whiteLinear b (E.hessian i j) y :=
  ae_all_iff.mpr fun i => whiteLinear_finset_smul_ae b (E.hessian i) v univ

theorem hessianValue_ae (E : SlotCoordinateData ι) (b : WhiteBasis) (v w : ι → ℝ) :
    ∀ᵐ y ∂Gaussian.law, whiteLinear b (E.hessianValue v w) y =
      ∑ i, ∑ j, v i * w j * whiteLinear b (E.hessian i j) y := by
  filter_upwards [whiteLinear_finset_smul_ae b (E.hessianRow w) v univ, E.hessianRow_ae b w]
    with y hy hRows
  simp only [hessianValue, hy, hRows, mul_sum, mul_assoc]

theorem exponent_hessian_ae (E : SlotCoordinateData ι) (b : WhiteBasis) (L hbar : ℝ)
    (v w : ι → ℝ) :
    ∀ᵐ y ∂Gaussian.law, (E.exponent b L hbar y).hessian v w =
      imaginaryRead L hbar (whiteLinear b (E.hessianValue v w) y) := by
  filter_upwards [E.hessianValue_ae b v w] with y hy
  rw [E.exponent_hessian, hy]
  simp only [hessianCoeff, imaginaryRead, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sum,
    mul_sum, sum_div]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

open private coordinateLinear_apply from QG.Scalar.Measurements.Area.Synthesis.MeshJetCoordinates

theorem exponent_linear_ae (E : SlotCoordinateData ι) (b : WhiteBasis) (L hbar : ℝ)
    (v : ι → ℝ) : ∀ᵐ y ∂Gaussian.law,
    (E.exponent b L hbar y).linear v =
      ((whiteLinear b (E.realValue v) y / 2 : ℝ) : ℂ) +
      Complex.I * ((((∑ i, v i * (E.wickLinear i).quadraticPart.random b y) / L : ℝ)) : ℂ) := by
  filter_upwards [whiteLinear_finset_smul_ae b E.realLinear v univ] with y hy
  change whiteLinear b (E.realValue v) y = _ at hy
  rw [exponent, AffineQuadratic.ofCoordinates, coordinateLinear_apply, hy]
  simp only [linearCoeff, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat, sum_div, mul_add, sum_add_distrib, mul_sum]
  congr 1 <;> exact sum_congr rfl (fun i _ => by ring)

private theorem physicalWick_sub_linear {c : Constants} {L : ℝ} (A : Shear c) (hL : 0 < L)
    (b : WhiteBasis) (E : SlotCoordinateData ι) (v : ι → ℝ)
    (uV : realFrameSpace) (Q : WickForm)
    (hWick : ∀ x y : realFrameSpace,
      (-L/c.hbar) * (areaComovingWickForm A hL (whiteShiftAmplitude uV)).B x y - Q.B x y =
        ∑ i, v i * (E.wickLinear i).B x y) :
    ∀ᵐ y ∂Gaussian.law, physicalCenteredWick A hL b uV y - Q.quadraticPart.random b y =
      ∑ i, v i * (E.wickLinear i).quadraticPart.random b y := by
  let form : Bool ⊕ ι → WickForm := Sum.elim
    (fun e => if e then Q else areaComovingWickForm A hL (whiteShiftAmplitude uV)) E.wickLinear
  let coef : Bool ⊕ ι → ℝ := Sum.elim (fun e => if e then -1 else -L/c.hbar) (fun i => -v i)
  have hB (x y : realFrameSpace) : (∑ j, coef j * (form j).B x y) =
      ∑ j : Fin 0, (0 : ℝ) * ((⟪(0 : realFrameSpace),x⟫_ℝ * ⟪(0 : realFrameSpace),y⟫_ℝ +
        ⟪(0 : realFrameSpace),x⟫_ℝ * ⟪(0 : realFrameSpace),y⟫_ℝ) / 2) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, coef, form, Sum.elim_inl, Sum.elim_inr,
      ↓reduceIte, Bool.false_eq_true, neg_mul, sum_neg_distrib, Finset.univ_eq_empty, sum_empty]
    linarith only [hWick x y]
  filter_upwards [slot_Wick_kernel_ae b form coef (fun _ : Fin 0 => 0) (fun _ => 0) (fun _ => 0) hB]
    with y hy
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, coef, form, Sum.elim_inl, Sum.elim_inr,
    ↓reduceIte, Bool.false_eq_true, neg_mul, sum_neg_distrib, Finset.univ_eq_empty, sum_empty] at hy
  unfold physicalCenteredWick
  linarith only [hy]

/-- For a deterministic argument, three deterministic label identities
give the exact conditional exponent on the original law. -/
theorem conditional_exponent_ae {c : Constants} {L : ℝ} (A : Shear c) (hL : 0 < L)
    (b : WhiteBasis) (E : SlotCoordinateData ι) (v : ι → ℝ)
    (uU uV corrected : realFrameSpace) (Q : WickForm)
    (hReal : uV-uU = E.realValue v)
    (hWick : ∀ x y : realFrameSpace,
      (-L/c.hbar) * (areaComovingWickForm A hL (whiteShiftAmplitude uV)).B x y - Q.B x y =
        ∑ i, v i * (E.wickLinear i).B x y)
    (hHessian : scaledShearVector A hL uV uV-corrected = E.hessianValue v v) :
    ∀ᵐ y ∂Gaussian.law, conditionalExponent A hL b uU uV corrected Q y =
      (E.exponent b L c.hbar y).value v := by
  filter_upwards [E.physicalWick_sub_linear A hL b v uV Q hWick,
    E.exponent_linear_ae b L c.hbar v, E.exponent_hessian_ae b L c.hbar v v]
    with y hW hLin hHess
  rw [conditionalExponent, hReal, hHessian, hW, AffineQuadratic.value, hLin, hHess]
  change _ = 0 + _ + _
  simp only [zero_add, imaginaryRead, add_div, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  push_cast
  field_simp [hL.ne', c.quantum.ne']
  ring

/-- The marked Wick cancellation is a deterministic identity of
symmetric kernels. Its trace is the exact sum of the pairings of the
corrected centre labels with the part used for cancellation. -/
def markedTrace (E : SlotCoordinateData ι) (u : ι → realFrameSpace) (r : ι → ℝ)
    (tiny : ι → realFrameSpace) : ℝ :=
  ∑ i, ⟪u i,E.hessianRow r i - tiny i⟫_ℝ

theorem marked_wick_ae (E : SlotCoordinateData ι) (b : WhiteBasis) {hbar : ℝ}
    (u : ι → realFrameSpace) (r : ι → ℝ) (tiny : ι → realFrameSpace) (residual : WickForm)
    (hB : ∀ x y : realFrameSpace, residual.B x y - (∑ i, r i * (E.wickLinear i).B x y) =
      ∑ i, (1/hbar) *
        ((⟪u i,x⟫_ℝ * ⟪E.hessianRow r i - tiny i,y⟫_ℝ +
          ⟪E.hessianRow r i - tiny i,x⟫_ℝ * ⟪u i,y⟫_ℝ) / 2)) :
    ∀ᵐ y ∂Gaussian.law,
      residual.quadraticPart.random b y - (∑ i, r i * (E.wickLinear i).quadraticPart.random b y) =
        (∑ i, whiteLinear b (u i) y *
          (whiteLinear b (E.hessianRow r i) y - whiteLinear b (tiny i) y)) / hbar -
          E.markedTrace u r tiny / hbar := by
  let forms := Option.elim' residual E.wickLinear
  let coeff := Option.elim' (1 : ℝ) (fun i => -r i)
  have h : ∀ x y : realFrameSpace,
      (∑ j, coeff j * ((forms j : WickForm).B x y)) =
        ∑ i, (1/hbar) *
          ((⟪u i,x⟫_ℝ * ⟪E.hessianRow r i - tiny i,y⟫_ℝ +
            ⟪E.hessianRow r i - tiny i,x⟫_ℝ * ⟪u i,y⟫_ℝ) / 2) := by
    intro x y
    simpa only [Fintype.sum_option, coeff, forms, Option.elim'_none, Option.elim'_some,
      one_mul, neg_mul, sum_neg_distrib, ← sub_eq_add_neg] using hB x y
  filter_upwards [slot_Wick_kernel_ae b forms coeff u (fun i => E.hessianRow r i - tiny i)
    (fun _ => 1/hbar) h, ae_all_iff.mpr fun i => whiteLinear_sub_ae b (E.hessianRow r i) (tiny i)]
    with y hy hSub
  simp only [Fintype.sum_option, coeff, forms, Option.elim'_none, Option.elim'_some,
    one_mul, neg_mul, sum_neg_distrib, ← sub_eq_add_neg, hSub] at hy
  rw [hy, markedTrace]
  simp only [div_eq_mul_inv, ← sub_mul, ← sum_sub_distrib, sum_mul]
  exact sum_congr rfl fun i _ => by ring

end SlotCoordinateData

end QG.Scalar.Measurements.Area.Synthesis
