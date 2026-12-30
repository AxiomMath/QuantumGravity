import QG.Scalar.Scattering.Trees.Vertices.TreeWardLinearJet

/-! Null free modes, gauge shifts, and the de Donder inverse for the flat action. -/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

def flatGauge (p b : Index → ℂ) : CTensor :=
  Matrix.of fun i j => p i * b j + b i * p j

def deDonderSymbol (p : Index → ℂ) (H : CTensor) (j : Index) : ℂ :=
  flatDivergence p H j - ((2 : ℂ)⁻¹ * p j * flatTrace H)

def linearEulerSymbol (p : Index → ℂ) (U : Mode) : Mode :=
  ((-2 : ℂ) • flatRaise (flatTraceReverse (linearRicciSymbol p U.1)), waveSquare p * U.2)

@[simp] theorem wardSign_square (i : Index) : wardSign i * wardSign i = 1 := by
  by_cases hi : i = 0 <;> simp [wardSign, hi]

theorem flatRaise_involution (H : CTensor) : flatRaise (flatRaise H) = H := by
  ext i j
  rw [flatRaise_apply, flatRaise_apply]
  calc
    _ = (wardSign i * wardSign i) * H i j * (wardSign j * wardSign j) := by ring
    _ = _ := by simp

theorem flatTrace_flatRaise (H : CTensor) : flatTrace (flatRaise H) = flatTrace H := by
  unfold flatTrace
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [flatRaise_apply]
  calc
    _ = (wardSign i * wardSign i) * (wardSign i * H i i) := by ring
    _ = _ := by simp

theorem flatTrace_sub (H J : CTensor) : flatTrace (H - J) = flatTrace H - flatTrace J := by
  simp only [flatTrace, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem flatTrace_smul (c : ℂ) (H : CTensor) : flatTrace (c • H) = c * flatTrace H := by
  simp only [flatTrace, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem flatDivergence_sub (p : Index → ℂ) (H J : CTensor) (j : Index) :
    flatDivergence p (H - J) j = flatDivergence p H j - flatDivergence p J j := by
  simp only [flatDivergence, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem flatDivergence_smul (p : Index → ℂ) (c : ℂ) (H : CTensor) (j : Index) :
    flatDivergence p (c • H) j = c * flatDivergence p H j := by
  simp only [flatDivergence, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem flatTrace_eta : flatTrace metricEta = 4 := by
  simp [flatTrace, metricEta_apply_sign]

theorem flatDivergence_eta (p : Index → ℂ) (j : Index) : flatDivergence p metricEta j = p j := by
  simp only [flatDivergence, metricEta_apply_sign, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  calc
    _ = (wardSign j * wardSign j) * p j := by ring
    _ = _ := by simp

theorem flatTraceReverse_involution (H : CTensor) : flatTraceReverse (flatTraceReverse H) = H := by
  have h (x : ℂ) : x - 2⁻¹ * x * 4 = -x := by ring
  simp only [flatTraceReverse, flatTrace_sub, flatTrace_smul, flatTrace_eta, h, mul_neg,
    neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem flatTraceReverse_sub (H J : CTensor) :
    flatTraceReverse (H - J) = flatTraceReverse H - flatTraceReverse J := by
  unfold flatTraceReverse
  rw [flatTrace_sub, mul_sub, sub_smul]
  abel

theorem flatTraceReverse_smul (c : ℂ) (H : CTensor) :
    flatTraceReverse (c • H) = c • flatTraceReverse H := by
  unfold flatTraceReverse
  rw [flatTrace_smul, smul_sub, smul_smul, mul_left_comm]

theorem flatRaise_sub (H J : CTensor) : flatRaise (H - J) = flatRaise H - flatRaise J := by
  simp only [flatRaise, Matrix.mul_sub, Matrix.sub_mul]

theorem flatRaise_smul (c : ℂ) (H : CTensor) : flatRaise (c • H) = c • flatRaise H := by
  simp only [flatRaise, Matrix.mul_smul, Matrix.smul_mul]

theorem deDonderSymbol_sub (p : Index → ℂ) (H J : CTensor) (j : Index) :
    deDonderSymbol p (H - J) j = deDonderSymbol p H j - deDonderSymbol p J j := by
  simp only [deDonderSymbol, flatDivergence_sub, flatTrace_sub]
  ring

theorem deDonderSymbol_smul (p : Index → ℂ) (c : ℂ) (H : CTensor) (j : Index) :
    deDonderSymbol p (c • H) j = c * deDonderSymbol p H j := by
  simp only [deDonderSymbol, flatDivergence_smul, flatTrace_smul]
  ring

def wardDot (p b : Index → ℂ) : ℂ := ∑ i, wardSign i * p i * b i

theorem flatTrace_gauge (p b : Index → ℂ) : flatTrace (flatGauge p b) = 2 * wardDot p b := by
  simp only [flatTrace, flatGauge, Matrix.of_apply, wardDot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem flatDivergence_gauge (p b : Index → ℂ) (j : Index) :
    flatDivergence p (flatGauge p b) j = waveSquare p * b j + p j * wardDot p b := by
  simp only [flatDivergence, flatGauge, Matrix.of_apply, waveSquare, wardDot, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem deDonderSymbol_gauge (p b : Index → ℂ) (j : Index) :
    deDonderSymbol p (flatGauge p b) j = waveSquare p * b j := by
  simp only [deDonderSymbol, flatDivergence_gauge, flatTrace_gauge]
  ring

theorem linearRicciSymbol_gauge (p b : Index → ℂ) : linearRicciSymbol p (flatGauge p b) = 0 := by
  ext i j
  simp only [linearRicciSymbol, Matrix.of_apply, Matrix.zero_apply,
    flatDivergence_gauge, flatTrace_gauge]
  simp only [flatGauge, Matrix.of_apply]
  ring

theorem linearRicciSymbol_sub (p : Index → ℂ) (H J : CTensor) :
    linearRicciSymbol p (H - J) = linearRicciSymbol p H - linearRicciSymbol p J := by
  ext i j
  simp only [linearRicciSymbol, Matrix.of_apply, Matrix.sub_apply, flatDivergence_sub, flatTrace_sub]
  ring

theorem linearRicciSymbol_smul (p : Index → ℂ) (c : ℂ) (H : CTensor) :
    linearRicciSymbol p (c • H) = c • linearRicciSymbol p H := by
  ext i j
  simp only [linearRicciSymbol, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    flatDivergence_smul, flatTrace_smul]
  ring

theorem linearRicciSymbol_deDonder (p : Index → ℂ) (H : CTensor)
    (hd : ∀ j, deDonderSymbol p H j = 0) :
    linearRicciSymbol p H = (-(2 : ℂ)⁻¹ * waveSquare p) • H := by
  have he (j : Index) := sub_eq_zero.mp (hd j)
  ext i j
  simp only [linearRicciSymbol, Matrix.of_apply, he, Matrix.smul_apply, smul_eq_mul]
  ring

theorem linearEulerSymbol_sub (p : Index → ℂ) (U V : Mode) :
    linearEulerSymbol p (U - V) = linearEulerSymbol p U - linearEulerSymbol p V := by
  apply Prod.ext
  · simp only [linearEulerSymbol, Prod.fst_sub, linearRicciSymbol_sub, flatTraceReverse_sub,
      flatRaise_sub, smul_sub]
  · simp only [linearEulerSymbol, Prod.snd_sub, mul_sub]

theorem linearEulerSymbol_gauge (p b : Index → ℂ) :
    linearEulerSymbol p (flatGauge p b, 0) = 0 := by
  simp [linearEulerSymbol, linearRicciSymbol_gauge, flatTraceReverse, flatTrace, flatRaise]

theorem linearEulerSymbol_deDonder (p : Index → ℂ) (U : Mode)
    (hd : ∀ j, deDonderSymbol p U.1 j = 0) :
    linearEulerSymbol p U = waveSquare p • (flatRaise (flatTraceReverse U.1), U.2) := by
  simp only [linearEulerSymbol, linearRicciSymbol_deDonder p U.1 hd, flatTraceReverse_smul,
    flatRaise_smul, smul_smul]
  have hc : (-2 : ℂ) * (-(2 : ℂ)⁻¹ * waveSquare p) = waveSquare p := by ring
  rw [hc]
  rfl

theorem linearEulerSymbol_null (p : Index → ℂ) (U : Mode) (hp : waveSquare p = 0)
    (ht : flatTrace U.1 = 0) (htr : ∀ j, flatDivergence p U.1 j = 0) :
    linearEulerSymbol p U = 0 := by
  rw [linearEulerSymbol_deDonder p U (by simp [deDonderSymbol, ht, htr]), hp, zero_smul]

theorem deDonderSymbol_traceReverse (p : Index → ℂ) (H : CTensor) (j : Index) :
    deDonderSymbol p (flatTraceReverse H) j = flatDivergence p H j := by
  have he (x : ℂ) : x - 2⁻¹ * x * 4 = -x := by ring
  simp only [deDonderSymbol, flatTraceReverse, flatDivergence_sub, flatDivergence_smul,
    flatDivergence_eta, flatTrace_sub, flatTrace_smul, flatTrace_eta, he]
  ring

theorem flatRaisedDivergence (p : Index → ℂ) (J : CTensor) (j : Index) :
    flatDivergence p (flatRaise J) j = wardSign j * ∑ i, p i * J i j := by
  simp only [flatDivergence, flatRaise_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = (wardSign i * wardSign i) * (wardSign j * (p i * J i j)) := by ring
    _ = _ := by simp

theorem jetDeDonder_symbol (w : ℂ) (J : Mode) :
    jetDeDonder (2 : ℂ)⁻¹ w J = w • (flatTraceReverse (flatRaise J.1), J.2) := by
  have h : (∑ i, ∑ j, (metricEta : CTensor) i j * J.1 i j) =
      flatTrace (flatRaise J.1) := (contract_metricEta J.1).trans (flatTrace_flatRaise J.1).symm
  simp only [jetDeDonder, flatTraceReverse, h, flatRaise]

/-- The actual correction's flat linear equation, including the sign of
the inverse wave multiplier. -/
theorem linearEulerSymbol_deDonder_inverse (p : Index → ℂ) (J : Mode)
    (hp : waveSquare p ≠ 0) (hJ : ∀ j, (∑ i, p i * J.1 i j) = 0) :
    linearEulerSymbol p (jetDeDonder (2 : ℂ)⁻¹ (-(waveSquare p)⁻¹) J) = -J := by
  rw [jetDeDonder_symbol]
  rw [linearEulerSymbol_deDonder]
  · let w := -(waveSquare p)⁻¹
    let V : Mode := w • (flatTraceReverse (flatRaise J.1), J.2)
    change waveSquare p • (flatRaise (flatTraceReverse V.1), V.2) = -J
    have he : (flatRaise (flatTraceReverse V.1), V.2) = w • J := by
      refine Prod.ext ?_ rfl
      simp only [V, Prod.smul_fst, flatTraceReverse_smul, flatTraceReverse_involution,
        flatRaise_smul, flatRaise_involution]
    rw [he, smul_smul]
    dsimp only [w]
    rw [mul_neg, mul_inv_cancel₀ hp, neg_smul, one_smul]
  · intro j
    simp only [Prod.smul_fst, deDonderSymbol_smul, deDonderSymbol_traceReverse,
      flatRaisedDivergence, hJ, mul_zero]

/-- Off the null cone the entire flat homogeneous kernel is metric gauge. -/
theorem linearEulerSymbol_kernel (p : Index → ℂ) (U : Mode) (hp : waveSquare p ≠ 0)
    (hU : linearEulerSymbol p U = 0) : ∃ b, U = (flatGauge p b, 0) := by
  let b := fun j => (waveSquare p)⁻¹ * deDonderSymbol p U.1 j
  let V : Mode := U - (flatGauge p b, 0)
  have hV : linearEulerSymbol p V = 0 := by
    simp only [V, linearEulerSymbol_sub, hU, linearEulerSymbol_gauge, sub_zero]
  have hd (j : Index) : deDonderSymbol p V.1 j = 0 := by
    simp only [V, Prod.fst_sub, deDonderSymbol_sub, deDonderSymbol_gauge, b,
      ← mul_assoc, mul_inv_cancel₀ hp, one_mul, sub_self]
  rw [linearEulerSymbol_deDonder p V hd] at hV
  have hz : (flatRaise (flatTraceReverse V.1), V.2) = (0 : Mode) :=
    (smul_eq_zero.mp hV).resolve_left hp
  have hm := congrArg (fun U : Mode => flatTraceReverse (flatRaise U.1)) hz
  have hs := congrArg Prod.snd hz
  simp only [flatRaise_involution, flatTraceReverse_involution, Prod.fst_zero] at hm
  have hzero : flatTraceReverse (flatRaise 0) = 0 := by simp [flatTraceReverse, flatRaise, flatTrace]
  rw [hzero] at hm
  exact ⟨b, sub_eq_zero.mp (show V = 0 from Prod.ext hm hs)⟩

end QG.Scalar.Scattering
