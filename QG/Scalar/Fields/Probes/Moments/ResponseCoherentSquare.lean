import QG.ScalarModel.Amplitudes
import QG.Boson.Ordinary
import QG.Scalar.Fields.Probes.Moments.ResponseWeakPlacement
import QG.Scalar.Fields.Operators.Poisson
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick

/-! Exponential tests for the squared-momentum law of a cut coherent column. -/

noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Nat

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private sq_real_smul from QG.Scalar.Fields.Operators.Poisson

private def squareExp (t a e : ℝ) : ℂ := Real.exp (t * (e - a))

private theorem squareExp_measurable (t a : ℝ) : Measurable (squareExp t a) := by
  unfold squareExp
  fun_prop

private def squareExpAmp (g : Amp) (t : ℝ) : Amp :=
  weightedAmp g fun k => Real.exp (t * ‖k‖ ^ 2)

private theorem coherent_squareExp_graph {H : Hilbert} (S : Sectors H) {g : Amp}
    (hg : Amplitude g) {t a : ℝ} (ht : Amplitude (squareExpAmp g t)) :
    Graph ((responseSquareObservable.spectral S).mult (squareExp t a))
      (S.displacement g S.vac)
      ((Real.exp (-t * a) : ℂ) •
        (Complex.exp (-pairAmp g g / 2) • S.expVec (squareExpAmp g t))) := by
  let z : ℂ := Complex.exp (-pairAmp g g / 2)
  rw [Sectors.vac, S.displacement_vac hg]
  refine (responseSquareObservable.spectral_graph S (squareExp_measurable t a) _ _).mpr
    fun n => ?_
  filter_upwards [S.wave_smul n (Real.exp (-t * a) : ℂ) (z • S.expVec (squareExpAmp g t)),
    S.wave_smul n z (S.expVec (squareExpAmp g t)), S.wave_smul n z (S.expVec g),
    S.exponential hg n, S.exponential ht n] with k h₁ h₂ h₃ he he'
  rw [h₁]
  change (Real.exp (-t * a) : ℂ) • S.wave n (z • S.expVec (squareExpAmp g t)) k =
    squareExp t a (responseSquareObservable.value n k) • S.wave n (z • S.expVec g) k
  rw [h₂, h₃]
  simp only [Pi.smul_apply, he, he']
  funext σ
  have hProd : squareExp t a (responseSquareObservable.value n k) =
      (Real.exp (-t * a) : ℂ) * ∏ j, (Real.exp (t * ‖k j‖ ^ 2) : ℂ) := by
    unfold squareExp
    change (Real.exp (t * ((∑ j : Fin n, ‖k j‖ ^ 2) - a)) : ℂ) = _
    rw [mul_sub, sub_eq_neg_add, neg_mul, Finset.mul_sum, Real.exp_add, Real.exp_sum]
    simp only [Complex.ofReal_mul, Complex.ofReal_prod]
  simp only [hProd, Pi.smul_apply, smul_eq_mul, exponentialSector, squareExpAmp, weightedAmp,
    Pi.smul_apply, Complex.real_smul, Finset.prod_mul_distrib, ← mul_div_assoc]
  ring

private theorem integral_sq_eq {g : Amp} (hg : Amplitude g) :
    (∫ k, ScalarModel.sq g k) = normAmp g ^ 2 := by
  calc
    _ = (pairAmp g g).re := by
      simp only [pairAmp, ScalarModel.sq, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
        integral_complex_ofReal, Complex.ofReal_re]
    _ = _ := by rw [pair_norm_sq hg, ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem sq_squareExpAmp (g : Amp) (t : ℝ) (k : Space3) :
    ScalarModel.sq (squareExpAmp g t) k = Real.exp (2*t*‖k‖^2) * ScalarModel.sq g k := by
  unfold ScalarModel.sq squareExpAmp weightedAmp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
  rw [← Real.exp_nat_mul]
  norm_num
  ring_nf
  simp

private theorem coherent_squareExp_norm {H : Hilbert} (S : Sectors H) {g : Amp}
    (hg : Amplitude g) {t a : ℝ} (ht : Amplitude (squareExpAmp g t)) :
    ∃ u, Graph ((responseSquareObservable.spectral S).mult (squareExp t a))
      (S.displacement g S.vac) u ∧ ‖u‖ =
        Real.exp ((normAmp (squareExpAmp g t)^2 - normAmp g^2) / 2 - t*a) := by
  refine ⟨_, coherent_squareExp_graph S hg ht, ?_⟩
  have hExp : ‖S.expVec (squareExpAmp g t)‖ =
      Real.exp (normAmp (squareExpAmp g t)^2 / 2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
    have hn := norm_sq_eq_re_inner (𝕜 := ℂ) (S.expVec (squareExpAmp g t))
    change ‖S.expVec (squareExpAmp g t)‖ ^ 2 =
      (⟪S.expVec (squareExpAmp g t), S.expVec (squareExpAmp g t)⟫_ℂ).re at hn
    rw [hn, S.coherent_pair ht ht, pair_norm_sq ht,
      ← Complex.ofReal_pow, ← Complex.ofReal_exp, Complex.ofReal_re, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [norm_smul, norm_smul, hExp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    pair_norm_sq hg, show -(normAmp g : ℂ)^2 / 2 = ((-normAmp g^2 / 2 : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_exp_ofReal, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The square drift of the physical coherent label. -/
def responseCoherentSquareCenter (g : Amp) : ℝ := ∫ k, ‖k‖^2 * ScalarModel.sq g k

private theorem sq_nonnegative (g : Amp) (k : Space3) : 0 ≤ ScalarModel.sq g k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem sq_integrable {g : Amp} (hg : Amplitude g) : Integrable (ScalarModel.sq g) volume :=
  integrable_finsetSum _ fun i _ => sqInt (hg.1 i)

private theorem squareExpAmp_valid {g : Amp} (hg : Amplitude g) {R : ℝ}
    (hSupport : ∀ᵐ k ∂volume, R < ‖k‖ → g k = 0) (t : ℝ) :
    Amplitude (squareExpAmp g t) := by
  let D := Real.exp (|t| * R^2)
  refine ⟨fun i => ?_, ?_⟩
  · refine ((hg.1 i).const_smul (D : ℂ)).mono ?_ ?_
    · change AEStronglyMeasurable (fun k : Space3 =>
        (Real.exp (t * ‖k‖ ^ 2) : ℂ) * g k i) volume
      exact (show Measurable (fun k : Space3 => (Real.exp (t * ‖k‖ ^ 2) : ℂ)) by
        fun_prop).aestronglyMeasurable.mul (hg.1 i).aestronglyMeasurable
    · filter_upwards [hSupport] with k hk
      change ‖(Real.exp (t * ‖k‖ ^ 2) : ℂ) * g k i‖ ≤ ‖(D : ℂ) * g k i‖
      by_cases h : R < ‖k‖
      · simp [hk h]
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      dsimp only [D]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_right (le_abs_self t) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt h) 2) (abs_nonneg _))
  · filter_upwards [hg.2] with k hk
    exact screen_smul (Real.exp (t * ‖k‖ ^ 2) : ℂ) hk

private theorem response_square_center_integrable {g : Amp} (hg : Amplitude g) {R : ℝ}
    (hSupport : ∀ᵐ k ∂volume, R < ‖k‖ → g k = 0) :
    Integrable (fun k => ‖k‖^2 * ScalarModel.sq g k) volume := by
  refine ((sq_integrable hg).const_mul (R^2)).mono' ?_ ?_
  · exact (continuous_norm.pow 2).aestronglyMeasurable.mul (sq_integrable hg).aestronglyMeasurable
  · filter_upwards [hSupport] with k hk
    by_cases h : R < ‖k‖
    · simp [ScalarModel.sq, hk h]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonnegative _ _))]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt h) 2) (sq_nonnegative _ _)

/-- An upper momentum edge bounds the exact coherent square drift by
    the square of the edge times the label norm squared. -/
theorem response_coherent_square_center_le {g : Amp} (hg : Amplitude g) {R : ℝ}
    (hSupport : ∀ᵐ k ∂volume, R < ‖k‖ → g k = 0) :
    responseCoherentSquareCenter g ≤ R^2 * normAmp g^2 := by
  have hi := response_square_center_integrable hg hSupport
  have hsq := sq_integrable hg
  have hb := integral_mono_ae hi (hsq.const_mul (R^2)) (by
    filter_upwards [hSupport] with k hk
    by_cases h : R < ‖k‖
    · simp [ScalarModel.sq, hk h]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt h) 2) (sq_nonnegative _ _))
  rw [integral_const_mul, integral_sq_eq hg] at hb
  exact hb

private theorem response_coherent_squareExp_bound {H : Hilbert} (S : Sectors H)
    {g : Amp} (hg : Amplitude g) {L R F t : ℝ} (hL : 1 ≤ L)
    (hRadius : 2 * R^2 ≤ L) (hMass : normAmp g ≤ F * L)
    (hSupport : ∀ᵐ k ∂volume, R / L < ‖k‖ → g k = 0) (ht : |t| ≤ L) :
    ∃ u, Graph ((responseSquareObservable.spectral S).mult
      (squareExp t (responseCoherentSquareCenter g))) (S.displacement g S.vac) u ∧
        ‖u‖ ≤ Real.exp (2 * R^4 * F^2) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hWeighted := squareExpAmp_valid hg hSupport t
  obtain ⟨u, hu, hun⟩ := coherent_squareExp_norm S hg hWeighted
  refine ⟨u, hu, ?_⟩
  rw [hun]
  apply Real.exp_le_exp.mpr
  let m (k : Space3) := ‖k‖^2 * ScalarModel.sq g k
  let Q := (2 * R^2 / L)^2
  have hm : Integrable m volume := response_square_center_integrable hg hSupport
  have hexp := sq_integrable hWeighted
  have hsq := sq_integrable hg
  have hInt : Integrable (fun k => ScalarModel.sq (squareExpAmp g t) k - ScalarModel.sq g k - (2*t) * m k) volume :=
    (hexp.sub hsq).sub (hm.const_mul (2*t))
  have hBound := integral_mono_ae hInt (hsq.const_mul Q) (by
    filter_upwards [hSupport] with k hk
    by_cases h : R / L < ‖k‖
    · simp [m, ScalarModel.sq, squareExpAmp, weightedAmp, hk h]
    let b := 2 * t * ‖k‖^2
    have hb : |b| ≤ 2 * R^2 / L := by
      dsimp [b]
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖k‖), abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      calc
        _ ≤ 2 * L * (R / L)^2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num))
            (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt h) 2)
            (sq_nonneg _) (by positivity)
        _ = _ := by field_simp
    have hb' : |b| ≤ 1 := hb.trans ((div_le_iff₀ hLp).mpr (by simpa using hRadius))
    have hrem : Real.exp b - 1 - b ≤ Q :=
      (le_abs_self _).trans ((Real.abs_exp_sub_one_sub_id_le hb').trans
        (by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2))
    calc
      _ = (Real.exp b - 1 - b) * ScalarModel.sq g k := by rw [sq_squareExpAmp]; dsimp [m, b]; ring
      _ ≤ Q * ScalarModel.sq g k := mul_le_mul_of_nonneg_right hrem (sq_nonnegative _ _))
  have hSub : (∫ k, ScalarModel.sq (squareExpAmp g t) k - ScalarModel.sq g k - (2*t) * m k) =
      (∫ k, ScalarModel.sq (squareExpAmp g t) k - ScalarModel.sq g k) - (∫ k, (2*t) * m k) := by
    simpa only [Pi.sub_apply] using (integral_sub (hexp.sub hsq) (hm.const_mul (2*t)))
  rw [hSub, integral_sub hexp hsq, integral_const_mul, integral_const_mul,
    integral_sq_eq hWeighted, integral_sq_eq hg] at hBound
  have hScale : Q * normAmp g ^2 ≤ 4 * R^4 * F^2 := by
    calc
      _ ≤ Q * (F * L)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hMass 2) (sq_nonneg _)
      _ = _ := by dsimp [Q]; field_simp; ring
  have hDrift : responseCoherentSquareCenter g = ∫ k, m k := rfl
  rw [hDrift]
  linarith [hBound.trans hScale]

/-- The actual coherent vacuum column in the cut has all centered
    squared-momentum graph moments. An upper momentum edge of `R / L`
    and amplitude norm of at most `F * L` give a moment of order `k`
    bounded by a constant times `L⁻ᵏ`, uniformly in the supported label. -/
theorem response_coherent_square_moment {H : Hilbert} (S : Sectors H)
    {g : Amp} (hg : Amplitude g) {L R F : ℝ} (hL : 1 ≤ L)
    (hRadius : 2 * R^2 ≤ L) (hMass : normAmp g ≤ F * L)
    (hSupport : ∀ᵐ k ∂volume, R / L < ‖k‖ → g k = 0) (k : ℕ) :
    ∃ u, Graph (responseSquareMoment S (responseCoherentSquareCenter g) k)
      (S.displacement g S.vac) u ∧ ‖u‖ ≤
        (2 * (k ! : ℝ) * Real.exp (2 * R^4 * F^2)) / L^k := by
  let a := responseCoherentSquareCenter g
  let A := responseSquareObservable.spectral S
  let f (e : ℝ) : ℂ := (((e - a)^k : ℝ) : ℂ)
  let M : ℝ := (k ! : ℝ) / L^k
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have ha : |L| ≤ L := (abs_of_nonneg hLp.le).le
  have hb : |(-L)| ≤ L := by rwa [abs_neg]
  obtain ⟨v, hv, hvn⟩ :=
    response_coherent_squareExp_bound S hg hL hRadius hMass hSupport ha
  obtain ⟨w, hw, hwn⟩ :=
    response_coherent_squareExp_bound S hg hL hRadius hMass hSupport hb
  have hPlus := squareExp_measurable L a
  have hMinus := squareExp_measurable (-L) a
  have hSum := graphAdd hPlus hMinus hv hw
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hDom : ∀ᵐ e ∂A.law (S.displacement g S.vac),
      ‖f e‖ ≤ M * ‖(squareExp L a + squareExp (-L) a) e‖ := by
    apply ae_of_all
    intro e
    let x := L * (e - a)
    have hExp : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
      by_cases hx : 0 ≤ x
      · rw [abs_of_nonneg hx]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_neg (lt_of_not_ge hx)]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    have hX : |x|^k ≤ (k ! : ℝ) * (Real.exp x + Real.exp (-x)) := by
      have hFact : 0 < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have h := (div_le_iff₀ hFact).mp (Real.pow_div_factorial_le_exp (x := |x|) (abs_nonneg x) k)
      rw [mul_comm] at h
      exact h.trans (mul_le_mul_of_nonneg_left hExp hFact.le)
    have hScale : |e-a|^k ≤ M * (Real.exp x + Real.exp (-x)) := by
      apply (mul_le_mul_iff_right₀ (pow_pos hLp k)).mp
      calc
        L^k * |e-a|^k = |x|^k := by
          dsimp only [x]
          rw [abs_mul, abs_of_nonneg hLp.le, mul_pow]
        _ ≤ (k ! : ℝ) * (Real.exp x + Real.exp (-x)) := hX
        _ = _ := by dsimp [M]; field_simp
    simpa only [f, squareExp, Pi.add_apply, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_pow, abs_of_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      x, neg_mul] using hScale
  obtain ⟨u, hu, hun⟩ := graphOfDomination hf (hPlus.add hMinus) hSum hM hDom
  refine ⟨u, hu, hun.trans ?_⟩
  calc
    _ ≤ M * (‖v‖ + ‖w‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hM
    _ ≤ M * (Real.exp (2 * R^4 * F^2) + Real.exp (2 * R^4 * F^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hvn hwn) hM
    _ = _ := by dsimp [M]; ring

private theorem square_dilate_sq {L : ℝ} (hL : 0 < L) (g : Amp) (k : Space3) :
    ScalarModel.sq (dilate L g) k = L^3 * ScalarModel.sq g (L • k) := by
  have hp : (L ^ (3 / 2 : ℝ))^2 = L^3 := by
    rw [← Real.rpow_mul_natCast hL.le]
    norm_num
  unfold ScalarModel.sq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [dilate, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hL.le _), mul_pow, hp]

/-- Under the installed dilation and strength, the physical square
    center is exactly the squared strength times its comoving value. -/
theorem response_coherent_square_center_dilate {L : ℝ} (hL : 0 < L) (b : ℝ) (f : Amp) :
    responseCoherentSquareCenter ((L*b) • dilate L f) = b^2 * responseCoherentSquareCenter f := by
  let p (k : Space3) := ‖k‖^2 * ScalarModel.sq f k
  have hPoint (k : Space3) : ‖k‖^2 * ScalarModel.sq ((L*b) • dilate L f) k =
      b^2 * L^3 * p (L • k) := by
    rw [sq_real_smul, square_dilate_sq hL]
    dsimp only [p]
    rw [norm_smul, Real.norm_of_nonneg hL.le]
    ring
  unfold responseCoherentSquareCenter
  simp_rw [hPoint]
  rw [integral_const_mul]
  have hScale := Measure.integral_comp_smul_of_nonneg volume p L (hR := hL.le)
  rw [finrank_euclideanSpace_fin] at hScale
  rw [hScale]
  simp only [smul_eq_mul]
  field_simp
  rfl

/-- The exact scaled coherent column with an annular label obeys the
    centered graph bounds in physical coordinates. -/
theorem response_dilated_coherent_square_moment {H : Hilbert} (S : Sectors H)
    {f : Amp} (hf : Amplitude f) {L R : ℝ} (hL : 1 ≤ L) (hRadius : 2 * R^2 ≤ L)
    (hSupport : ∀ᵐ k ∂volume, R < ‖k‖ → f k = 0) (b : ℝ) (k : ℕ) :
    ∃ u, Graph (responseSquareMoment S (b^2 * responseCoherentSquareCenter f) k)
      (S.displacement ((L*b) • dilate L f) S.vac) u ∧ ‖u‖ ≤
        (2 * (k ! : ℝ) * Real.exp (2 * R^4 * (|b| * normAmp f)^2)) / L^k := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let g := (L*b) • dilate L f
  have hDil := dilate_valid hLp hf
  have hg : Amplitude g := amplitude_smul ((L*b : ℝ) : ℂ) hDil
  have hMass : normAmp g = (|b| * normAmp f) * L := by
    change normAmp (((L*b : ℝ) : ℂ) • dilate L f) = _
    rw [← ampLp_norm (amplitude_smul _ hDil), ampLp_smul _ hDil, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hLp.le, ampLp_norm hDil]
    have hN : normAmp (dilate L f) = normAmp f := by
      simp only [normAmp, dilate_pair hLp]
    rw [hN]
    ring
  have hSupp : ∀ᵐ k ∂volume, R/L < ‖k‖ → g k = 0 := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hLp.ne').ae hSupport]
       with k hk h
    have hArg : R < ‖L • k‖ := by
      rw [norm_smul, Real.norm_of_nonneg hLp.le, mul_comm]
      exact (div_lt_iff₀ hLp).mp h
    funext i
    simp [g, dilate, hk hArg]
  obtain ⟨u, hu, hun⟩ := response_coherent_square_moment S hg hL hRadius hMass.le hSupp k
  rw [show g = (L*b) • dilate L f from rfl, response_coherent_square_center_dilate hLp] at hu
  exact ⟨u, hu, hun⟩

/-- The first installed commuting annular kick on the cut vacuum
    satisfies all centered squared-momentum estimates. The argument of
    the graph is the exact physical output pulled back by the installed
    field map. -/
theorem response_commuting_first_kick_square_moment {c : Constants} {x : Realized c}
    (w : Field x) (S : Sectors x.H) (a : Shear c) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (z : Label) (hz : commutingShift z = 0)
    {L R : ℝ} (hL : 1 ≤ L) (hRadius : 2 * R^2 ≤ L)
    (hSupport : ∀ᵐ k ∂volume, R < ‖k‖ → amplitude c.hbar z k = 0) (b : ℝ) (k : ℕ) :
    let f := amplitude c.hbar z
    let ψ := x.J.symm (w.W ((L*b) • dilate L f) (x.J S.vac))
    ∃ u, Graph (responseSquareMoment S (b^2 * responseCoherentSquareCenter f) k) ψ u ∧
      ‖u‖ ≤ (2 * (k ! : ℝ) * Real.exp (2 * R^4 * (|b| * normAmp f)^2)) / L^k := by
  dsimp only
  rw [sharpReturn_firstKick_eq_ordinary a S B hx w z hz (zero_lt_one.trans_le hL),
    x.J.symm_apply_apply]
  exact response_dilated_coherent_square_moment S (amplitude_valid c.quantum z) hL hRadius hSupport b k

end QG.Scalar.Fields
