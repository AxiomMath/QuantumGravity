import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarTensorWickSymbol
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFrame

/-! The tensor-marked mixed Hilbert--Schmidt upper cost on the scalar core annulus. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Boson

namespace QG.Scalar.Binding.ReceiptTensorCoreUpper

open ReceiptWickExteriorSlice (screenedRatio)
open private screenedRatio_sq numerator_sq_le screenedRatio_measurable mixedNormalization
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice
open private firstLeg_mem_bound from QG.Boson.PlaneSquare
open QG.Recognition QG.Scalar.Fields

/-- The screened tensor-marked ratio is uniformly bounded when the
two scalar legs lie in the prescribed larger core. -/
theorem core_ratio_sq {δ Q : ℝ} (hδ : 0 < δ) (hQ : 0 < Q) {k l : Space3}
    (ht : δ ≤ ‖-k-l‖) (hk : Q / 2 ≤ ‖k‖ ∧ ‖k‖ ≤ 3 * Q)
    (hl : Q / 2 ≤ ‖l‖ ∧ ‖l‖ ≤ 3 * Q) (i j : Axis) :
    screenedRatio k l i j ^ 2 ≤ 6 / δ := by
  have hnorm : ‖k‖ / 6 ≤ ‖l‖ := by linarith [hk.2, hl.1]
  have hS : ‖k‖ ≤ ‖k‖ + ‖l‖ + ‖-k-l‖ := by linarith [norm_nonneg l, norm_nonneg (-k-l)]
  have hk₀ : 0 < ‖k‖ := by linarith [hk.1]
  have hd : ‖k‖ ^ 4 * δ / 6 ≤
      ‖k‖ * ‖l‖ * ‖-k-l‖ * (‖k‖ + ‖l‖ + ‖-k-l‖)^2 := by
    calc
      _ = ‖k‖ * (‖k‖ / 6) * δ * ‖k‖^2 := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hnorm hk₀.le) ht (by positivity) (by positivity))
        (pow_le_pow_left₀ hk₀.le hS 2) (by positivity) (by positivity)
  rw [screenedRatio_sq]
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hd).trans ?_
  refine (div_le_div_of_nonneg_right (numerator_sq_le (le_refl ‖k‖) i j) (by positivity)).trans_eq ?_
  field_simp [hδ.ne', hk₀.ne']

/-- A tensor-marked mixed shell kernel with the two scalar legs in the
core and the marked leg bounded below in the comoving band. -/
def coreMixedCoefficient (c : Constants) (cut : ShearCut) (L δ Q : ℝ) (O₁ O₂ : Set Space3)
    (i j : Axis) (p : Shell 3) : ℂ :=
  if (δ ≤ ‖-p 1-p 2‖ ∧
      (Q / 2 ≤ ‖p 1‖ ∧ ‖p 1‖ ≤ 3 * Q) ∧ (Q / 2 ≤ ‖p 2‖ ∧ ‖p 2‖ ≤ 3 * Q)) ∧
      p 1 ∈ O₁ ∧ p 2 ∈ O₂ then
    (mixedNormalization c / L * cut.weight (fun a => L⁻¹ • p a) *
      screenedRatio (p 1) (p 2) i j : ℝ)
  else 0

private theorem coreMixedCoefficient_measurable (c : Constants) (cut : ShearCut)
    (L δ Q : ℝ) {O₁ O₂ : Set Space3} (h₁ : MeasurableSet O₁) (h₂ : MeasurableSet O₂)
    (i j : Axis) : Measurable (coreMixedCoefficient c cut L δ Q O₁ O₂ i j) := by
  unfold coreMixedCoefficient
  apply Measurable.ite
  · have hscale (a : Fin 3) : Measurable (fun p : Shell 3 => ‖p a‖) :=
      (measurable_pi_apply a).norm
    have ht : Measurable (fun p : Shell 3 => ‖-p 1-p 2‖) :=
      ((measurable_pi_apply 1).neg.sub (measurable_pi_apply 2)).norm
    exact ( (measurableSet_le measurable_const ht).inter
      (((measurableSet_le measurable_const (hscale 1)).inter (measurableSet_le (hscale 1) measurable_const)).inter
      ((measurableSet_le measurable_const (hscale 2)).inter (measurableSet_le (hscale 2) measurable_const)))).inter
      ((h₁.preimage (measurable_pi_apply 1)).inter (h₂.preimage (measurable_pi_apply 2)))
  · have hCut : Measurable (fun p : Shell 3 => cut.weight (fun a => L⁻¹ • p a)) :=
      (measurable_weight cut).comp (measurable_pi_iff.mpr fun a => by fun_prop)
    exact ((measurable_const.mul hCut).mul
      ((screenedRatio_measurable i j).comp ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2)))).complex_ofReal
  · exact measurable_const

/-- The squared Lebesgue slice cost in the larger core is bounded by its
three-dimensional volume, with the exact inverse physical length. -/
theorem coreMixed_firstLeg {δ : ℝ} (hδ : 0 < δ) (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (cut : ShearCut) {L Q : ℝ}, 0 < L → 0 < Q →
      ∀ {O₁ O₂ : Set Space3}, MeasurableSet O₁ → MeasurableSet O₂ →
      ∀ (i j : Axis) (f : Amp), Amplitude f →
      let K := firstLeg (tt i j) (coreMixedCoefficient c cut L δ Q O₁ O₂ i j) f
      MemLp K 2 volume ∧ (∫ p, ‖K p‖ ^ 2) ≤ C * Q ^ 3 / L ^ 2 * normAmp f ^ 2 := by
  refine ⟨(mixedNormalization c)^2 * (6 / δ) * (36 * Real.pi), by positivity, ?_⟩
  intro cut L Q hL hQ O₁ O₂ hO₁ hO₂ i j f hf
  let S := Metric.closedBall (0 : Space3) (3 * Q)
  let a := |mixedNormalization c / L| * Real.sqrt (6 / δ)
  let E : Space3 → ℝ := S.indicator (fun _ => a)
  have hS : MeasurableSet S := measurableSet_closedBall
  have hE : MemLp E 2 volume :=
    memLp_indicator_const _ hS.nullMeasurableSet _ (.inr measure_closedBall_lt_top.ne)
  have hEnv (p : Shell 3) : ‖coreMixedCoefficient c cut L δ Q O₁ O₂ i j p‖ ≤ E (p 1) := by
    unfold coreMixedCoefficient
    split
    · rename_i h
      have hBall : p 1 ∈ S := by
        simpa only [S, Metric.mem_closedBall, dist_zero_right] using h.1.2.1.2
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (weight_bounds cut _).1,
        show E (p 1) = S.indicator (fun _ => a) (p 1) from rfl, indicator_of_mem hBall]
      have hr := Real.sqrt_le_sqrt (core_ratio_sq hδ hQ h.1.1 h.1.2.1 h.1.2.2 i j)
      rw [Real.sqrt_sq_eq_abs] at hr
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (weight_bounds cut _).2)
        (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hr (abs_nonneg _))
    · rw [norm_zero]
      exact Set.indicator_nonneg (fun k _ => by dsimp [a]; positivity) _
  have hM : (∫ k, E k ^ 2) = (mixedNormalization c)^2 * (6 / δ) * (36 * Real.pi) * Q ^ 3 / L ^ 2 := by
    have hpow : (fun k => E k ^ 2) = S.indicator (fun _ => a ^ 2) := by
      funext k
      by_cases h : k ∈ S <;> simp [E, h]
    have hvolume : volume.real S = 36 * Real.pi * Q ^ 3 := by
      change volume.real (Metric.closedBall (0 : Space3) (3 * Q)) = _
      rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_three,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)]
      ring
    rw [hpow, integral_indicator hS, integral_const, measureReal_restrict_apply_univ, hvolume,
      smul_eq_mul]
    dsimp [a]
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    ring
  obtain ⟨hm, hb⟩ := firstLeg_mem_bound (tt i j) (coreMixedCoefficient_measurable c cut L δ Q hO₁ hO₂ i j)
    hE hEnv hf
  refine ⟨hm, hb.trans ?_⟩
  rw [hM]
  exact mul_le_mul_of_nonneg_left (component_sq_le (tt i j) hf) (by positivity)


open ReceiptFarTensorWickSymbol (TensorIndex markedEntry markedContraction markedEntry_factor screenedFactor)
open ReceiptFarWickSymbol (markedPlane_pair dyadicFactor)

def coreMask (δ Q : ℝ) (O₁ O₂ : Set Space3) : Set (Space3 × Space3) :=
  {p | (δ ≤ ‖-p.1-p.2‖ ∧
      (Q / 2 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 3 * Q) ∧ (Q / 2 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 3 * Q)) ∧
      p.1 ∈ O₁ ∧ p.2 ∈ O₂}

private theorem coreEntry_eq (c : Constants) (cut : ShearCut) {L : ℝ}
    (hL : 0 < L) (δ Q : ℝ) (O₁ O₂ : Set Space3) (a : TensorIndex) (f : Amp)
    (k l : Space3) :
    firstLeg (tt a.1 a.2) (coreMixedCoefficient c cut L δ Q O₁ O₂ a.1 a.2) f (k,l) =
      (coreMask δ Q O₁ O₂).indicator
        (fun p => markedEntry c cut L a (fun t => f t (tt a.1 a.2)) p.1 p.2) (k,l) := by
  rw [firstLeg, coreMixedCoefficient]
  have hplane : planeTriple (-k-l,k) = (![-k-l,k,l] : Shell 3) := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · change -(-k-l)-k = l
      abel
  have h1 : planeTriple (-k-l,k) 1 = k := rfl
  have h2 : planeTriple (-k-l,k) 2 = l := by change -(-k-l)-k = l; abel
  rw [h1, h2, hplane]
  by_cases h : (k,l) ∈ coreMask δ Q O₁ O₂
  · rw [indicator_of_mem h, markedEntry_factor c cut hL, screenedFactor, dyadicFactor, markedPlane_pair]
    have hp : (δ ≤ ‖-k-l‖ ∧ (Q / 2 ≤ ‖k‖ ∧ ‖k‖ ≤ 3 * Q) ∧
        (Q / 2 ≤ ‖l‖ ∧ ‖l‖ ≤ 3 * Q)) ∧ k ∈ O₁ ∧ l ∈ O₂ := h
    rw [ite_eq_left hp]
    have hk : (![-k-l,k,l] : Shell 3) 1 = k := rfl
    have hl : (![-k-l,k,l] : Shell 3) 2 = l := rfl
    rw [hk, hl]
    push_cast
    ring
  · rw [indicator_of_notMem h]
    have hp : ¬((δ ≤ ‖-k-l‖ ∧ (Q / 2 ≤ ‖k‖ ∧ ‖k‖ ≤ 3 * Q) ∧
        (Q / 2 ≤ ‖l‖ ∧ ‖l‖ ≤ 3 * Q)) ∧ k ∈ O₁ ∧ l ∈ O₂) := h
    rw [ite_eq_right hp, zero_mul]

/-- The exact restricted tensor-marked mixed contraction has Hilbert--Schmidt
square at most `C Q³/L²` times the marked norm squared. The two extra masks
can restrict independently to either core or any measurable subset. -/
theorem coreMarkedContraction_square {δ : ℝ} (hδ : 0 < δ) (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (cut : ShearCut) {L Q : ℝ}, 0 < L → 0 < Q →
      ∀ {O₁ O₂ : Set Space3}, MeasurableSet O₁ → MeasurableSet O₂ →
      ∀ (f : Amp), Amplitude f →
      let K := (coreMask δ Q O₁ O₂).indicator (fun p => markedContraction c cut L
        (fun a t => f t (tt a.1 a.2)) p.1 p.2)
      MemLp K 2 volume ∧ (∫ p, ‖K p‖ ^ 2) ≤ C * Q ^ 3 / L ^ 2 * normAmp f ^ 2 := by
  obtain ⟨C, hC, hB⟩ := coreMixed_firstLeg hδ c
  let N : ℝ := Fintype.card TensorIndex
  refine ⟨N^2 * C, by positivity, ?_⟩
  intro cut L Q hL hQ O₁ O₂ hO₁ hO₂ f hf
  let K (a : TensorIndex) := firstLeg (tt a.1 a.2) (coreMixedCoefficient c cut L δ Q O₁ O₂ a.1 a.2) f
  let A := (coreMask δ Q O₁ O₂).indicator (fun p => markedContraction c cut L
    (fun a t => f t (tt a.1 a.2)) p.1 p.2)
  have hEq : A = fun p => ∑ a, K a p := by
    funext p
    rcases p with ⟨k,l⟩
    simp only [K, coreEntry_eq c cut hL δ Q O₁ O₂ _ f k l]
    by_cases hp : (k,l) ∈ coreMask δ Q O₁ O₂ <;> simp [A, hp, markedContraction]
  have hTerm (a : TensorIndex) := hB cut hL hQ hO₁ hO₂ a.1 a.2 f hf
  have hSum : MemLp A 2 volume := by
    rw [hEq]
    exact memLp_finsetSum _ fun a _ => (hTerm a).1
  have hPoint (p : Space3 × Space3) : ‖A p‖ ^ 2 ≤ N * ∑ a, ‖K a p‖ ^ 2 := by
    rw [hEq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans (by
      simpa [N] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : TensorIndex => (1 : ℝ))
        (fun a => ‖K a p‖))
  have hInt (a : TensorIndex) : Integrable (fun p => ‖K a p‖ ^ 2) volume :=
    (hTerm a).1.integrable_norm_pow (by norm_num)
  have hS : Integrable (fun p => N * ∑ a, ‖K a p‖ ^ 2) volume :=
    (integrable_finsetSum Finset.univ (fun a _ => hInt a)).const_mul N
  refine ⟨hSum, (integral_mono (hSum.integrable_norm_pow (by norm_num)) hS hPoint).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun a _ => hInt a)]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => (hTerm a).2)) (by positivity)).trans_eq
    (by simp [N]; ring)


open private physicalLength_pos from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFrame
open private frame_normAmp from QG.Boson.SpinForm

/-- Every interaction between a marked momentum of norm at most `M`
and the smaller core has its other scalar leg inside the larger core. -/
theorem other_leg_in_core {M Q : ℝ} (hQ : 2 * M ≤ Q) {t k : Space3}
    (ht : ‖t‖ ≤ M) (hk : Q < ‖k‖ ∧ ‖k‖ < 2 * Q) :
    Q / 2 < ‖-t-k‖ ∧ ‖-t-k‖ < 3 * Q := by
  have ha := norm_add_le (-t-k) t
  rw [show -t-k+t = -k by abel, norm_neg] at ha
  have hb := norm_sub_le (-t) k
  rw [norm_neg] at hb
  constructor <;> linarith [hk.1, hk.2, norm_nonneg t]

/-- The core upper bound on the real white space, with the physical
radius restored. It applies to every superposition of marked directions. -/
theorem coreWhiteContraction_square {δ : ℝ} (hδ : 0 < δ) (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (cut : ShearCut) {R Q : ℝ}, 0 < R → 0 < Q →
      ∀ {O₁ O₂ : Set Space3}, MeasurableSet O₁ → MeasurableSet O₂ →
      ∀ (f : realFrameSpace),
      let K := (coreMask δ Q O₁ O₂).indicator (fun p => markedContraction c cut (length c R)
        (fun a t => frameRep f t (tt a.1 a.2)) p.1 p.2)
      MemLp K 2 volume ∧ (∫ p, ‖K p‖ ^ 2) ≤ C * Q ^ 3 / R ^ 2 * ‖f‖ ^ 2 := by
  obtain ⟨C, hC, hBound⟩ := coreMarkedContraction_square hδ c
  have hPhys : 0 < c.G * c.hbar := mul_pos c.gravity c.quantum
  refine ⟨C / (c.G * c.hbar), div_nonneg hC hPhys.le, ?_⟩
  intro cut R Q hR hQ O₁ O₂ hO₁ hO₂ f
  obtain ⟨hmem, hnorm⟩ :=
    hBound cut (physicalLength_pos c hR) hQ hO₁ hO₂ (frameRep f) (frameRep_real f).1
  refine ⟨hmem, hnorm.trans_eq ?_⟩
  rw [frame_normAmp, show (length c R) ^ 2 = R ^ 2 * (c.G * c.hbar) by
    unfold length
    rw [mul_pow]
    change R ^ 2 * (Real.sqrt (c.G * c.hbar)) ^ 2 = _
    rw [Real.sq_sqrt hPhys.le]]
  ring

end QG.Scalar.Binding.ReceiptTensorCoreUpper
