import QG.Scalar.Measurements.Area.Exterior.ShellContractionIntegral

/-! Reduction of the separated shell coefficient to its single momentum integral. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson QG.Boson.Removal
open QG.Boson.TensorTests QG.Scalar.Barriers QG.Scalar.Measurements.Area.LowBlock
open scoped ComplexConjugate Polynomial

namespace QG.Scalar.Measurements.Area.Exterior

set_option maxHeartbeats 1000000

open private shellTensorTerm shellScalarTerm integrate_shellKernel reduction_zero_of_density
  from QG.Scalar.Measurements.Area.Exterior.ShellContractionIntegral

variable {d : ℕ}

private theorem jointScreen_scalarPart (j l : ModeIndex) (Q : ℝ[X]) {k x : Space3}
    (hy : -k-x ≠ 0) :
    (∑ a : Axis, ∑ b : Axis,
      (jointValue j Q (tt a b) k x : ℂ) * shellScreen l (tt a b) k x) =
      ((‖k‖^(harmonicLiftDegree j) * Q.eval (‖k‖^2) : ℝ) : ℂ) *
        (shellScalarTerm j l k x : ℂ) := by
  let A := ((‖k‖^(harmonicLiftDegree j) * Q.eval (‖k‖^2) : ℝ) : ℂ)
  let J : ℂ := angularFiber modes j (‖k‖⁻¹ • k) sc
  let L : ℂ := angularFiber modes l (‖k‖⁻¹ • k) sc
  let y := -k-x
  calc
    _ = A * J * L * (2 * (‖y‖ : ℂ)^4 *
      (∑ a : Axis, ∑ b : Axis, ∑ i : Axis, ∑ q : Axis,
        (x a : ℂ) * x b * x i * x q * screenCoordinate (tt a b) y (tt i q))) := by
      simp only [jointValue, shellScreen, tt, A, J, L, y]
      push_cast
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
      ring
    _ = _ := by
      rw [screenCoordinate_quartic hy x, planeGram_closing]
      unfold shellScalarTerm
      dsimp only [A,J,L]
      push_cast
      ring

private theorem jointScreen_tensorPart (j l : ModeIndex) (Q : ℝ[X]) (k x : Space3) :
    (jointValue j Q sc k x : ℂ) * shellScreen l sc k x =
      ((‖k‖^(harmonicLiftDegree j) * Q.eval (‖k‖^2) : ℝ) : ℂ) *
        (shellTensorTerm j l k x : ℂ) := by
  simp only [jointValue, shellScreen, shellTensorTerm, sc]
  push_cast
  ring

private theorem jointScreen_sum (j l : ModeIndex) (Q : ℝ[X]) {k x : Space3}
    (hy : -k-x ≠ 0) :
    (∑ b : Component, (jointValue j Q b k x : ℂ) * shellScreen l b k x) =
      ((‖k‖^(harmonicLiftDegree j) * Q.eval (‖k‖^2) : ℝ) : ℂ) *
        ((shellTensorTerm j l k x + shellScalarTerm j l k x : ℝ) : ℂ) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique]
  change (∑ a : Axis, ∑ b : Axis, (jointValue j Q (tt a b) k x : ℂ) *
    shellScreen l (tt a b) k x) + (jointValue j Q sc k x : ℂ) * shellScreen l sc k x = _
  rw [jointScreen_scalarPart j l Q hy, jointScreen_tensorPart, Complex.ofReal_add, mul_add, add_comm]

private def shellContracted (j l : ModeIndex) (s : ℕ) (Q : ℝ[X]) (p : MomentumPair) : ℂ :=
  conj (Complex.I * whiteSlotAxis j) * (Complex.I * whiteSlotAxis l) *
    ((‖p.1‖^s / ‖p.1‖ * ‖p.1‖^(harmonicLiftDegree j) * Q.eval (‖p.1‖^2) : ℝ) : ℂ) *
      ((pairWeight p.1 p.2 * (shellTensorTerm j l p.1 p.2 + shellScalarTerm j l p.1 p.2) : ℝ) : ℂ)

private theorem shellContracted_zero_of_weight {j l : ModeIndex} {s : ℕ} {Q : ℝ[X]}
    {p : MomentumPair} (hp : pairWeight p.1 p.2 = 0) : shellContracted j l s Q p = 0 := by
  simp [shellContracted, hp]

private theorem shellContracted_integral (j l : ModeIndex) (s : ℕ) (Q : ℝ[X]) (k : Space3) :
    (∫ x, shellContracted j l s Q (k,x)) = reduction j l s Q k := by
  by_cases hk : k = 0
  · have hp : ¬ bandCore 1 k := by
      intro h
      have hl := h.1
      simp [hk] at hl
      linarith
    have he (x : Space3) : shellContracted j l s Q (k,x) = 0 :=
      shellContracted_zero_of_weight (pairWeight_eq_zero_of_not_bandCore_left hp)
    simp [he, reduction_zero_of_density (pairDensity_eq_zero_of_not_bandCore hp)]
  simp only [shellContracted, integral_const_mul]
  rw [integral_complex_ofReal, integrate_shellKernel hk]
  simp only [reduction, Complex.ofReal_mul, mul_assoc]

private theorem shellProfile_exchange (l : ModeIndex) (s : ℕ)
    (c : Component → CartIndex d → CartIndex d → ℝ) (h : Component) (k x : Space3) :
    (∑ a, ∑ b, (c h a b : ℂ) * shellProfile l s h a b (k,x)) =
      ((pairWeight k x * (‖k‖^s / ‖k‖) : ℝ) : ℂ) * (Complex.I * whiteSlotAxis l) *
        (∑ a, ∑ b, (c h a b : ℂ) * fourierMonomial a x * fourierMonomial b (-k-x)) *
          shellScreen l h k x := by
  simp only [shellProfile, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem shellProfile_sum_pointwise (j l : ModeIndex) (s : ℕ) (Q : ℝ[X])
    (c : Component → CartIndex d → CartIndex d → ℝ)
    (hc : ∀ h x y, -x-y ≠ 0 →
      (∑ a, ∑ b, (c h a b : ℂ) * fourierMonomial a x * fourierMonomial b y) =
        conj (Complex.I * whiteSlotAxis j) * (jointValue j Q h (-x-y) x : ℂ))
    (p : MomentumPair) :
    (∑ h, ∑ a, ∑ b, (c h a b : ℂ) * shellProfile l s h a b p) = shellContracted j l s Q p := by
  obtain ⟨k,x⟩ := p
  by_cases hw : pairWeight k x = 0
  · rw [shellContracted_zero_of_weight (p := (k,x)) hw]
    simp [shellProfile, hw]
  have hk : k ≠ 0 := by
    intro hk
    have hh := (bandCore_of_pairWeight_ne_zero hw).1.1
    rw [hk,norm_zero] at hh
    linarith
  have hy : -k-x ≠ 0 := by
    intro hy
    have hy' : secondWindow (-k-x) ≠ 0 := fun h => hw (by simp [pairWeight,h])
    have hh := (secondWindow_ring hy').1
    rw [hy,norm_zero] at hh
    linarith
  have hkx : -x-(-k-x) = k := by abel
  have hc' (h : Component) := hc h x (-k-x) (hkx.symm ▸ hk)
  simp_rw [hkx] at hc'
  simp_rw [shellProfile_exchange, hc']
  calc
    _ = (((pairWeight k x * (‖k‖^s / ‖k‖) : ℝ) : ℂ) * (Complex.I * whiteSlotAxis l) *
      conj (Complex.I * whiteSlotAxis j)) *
      (∑ b : Component, (jointValue j Q b k x : ℂ) * shellScreen l b k x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    _ = _ := by rw [jointScreen_sum j l Q hy]; simp only [shellContracted]; push_cast; ring

/-- Integrate the separated Cartesian expansion and contract the two windows
on the original physical screens, with both Fourier phases retained. -/
theorem shellProfile_sum_eq_integral_reduction (j l : ModeIndex) (s : ℕ) (Q : ℝ[X])
    (c : Component → CartIndex d → CartIndex d → ℝ)
    (hc : ∀ h x y, -x-y ≠ 0 →
      (∑ a, ∑ b, (c h a b : ℂ) * fourierMonomial a x * fourierMonomial b y) =
        conj (Complex.I * whiteSlotAxis j) * (jointValue j Q h (-x-y) x : ℂ)) :
    (∑ h, ∑ a, ∑ b, (c h a b : ℂ) * (∫ p, shellProfile l s h a b p)) =
      ∫ k : Space3, reduction j l s Q k := by
  have hI (h : Component) (a b : CartIndex d) :
      Integrable (fun p => (c h a b : ℂ) * shellProfile l s h a b p) :=
    (shellProfile_integrable l s h a b).const_mul _
  have hCombined : Integrable (shellContracted j l s Q) :=
    (integrable_finsetSum _ fun h _ => integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => hI h a b).congr
        (ae_of_all _ (shellProfile_sum_pointwise j l s Q c hc))
  calc
    _ = ∫ p, ∑ h, ∑ a, ∑ b, (c h a b : ℂ) * shellProfile l s h a b p := by
      rw [integral_finsetSum _ (fun h _ => integrable_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun b _ => hI h a b)]
      simp_rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hI _ a b),
        integral_finsetSum _ (fun b _ => hI _ _ b), integral_const_mul]
    _ = ∫ p, shellContracted j l s Q p :=
      integral_congr_ae (ae_of_all _ (shellProfile_sum_pointwise j l s Q c hc))
    _ = _ := by
      rw [Measure.volume_eq_prod] at hCombined ⊢
      rw [integral_prod _ hCombined]
      simp_rw [shellContracted_integral]

end QG.Scalar.Measurements.Area.Exterior
