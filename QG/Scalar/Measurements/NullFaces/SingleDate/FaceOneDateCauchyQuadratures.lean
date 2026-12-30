import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCauchyInverse
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! Compact scalar and transverse-traceless Cauchy labels on one collar. -/

noncomputable section

open Set QG.ScalarModel QG.Geometry QG.Boson QG.Boson.Labels
open scoped ComplexConjugate ContDiff SchwartzMap

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.PressureFillingCauchyInverse
open QG.Scalar.Binding.PressureFillingDifferentialTT (reconstruct)
open private sliceLabel commutingShift_sliceLabel amplitude_sliceLabel readWeight transform_zero
  from QG.Boson.Annulus

/-- The real white direction has zero displacement. The imaginary white
direction uses the complementary scalar and tensor Cauchy entries. -/
def oneDateShiftQuadrature (s : Slice) : Label := ((0, s.2), (s.1, 0))

private theorem oneDateShiftQuadrature_amplitude (h : ℝ) (s : Slice) (k : Space3)
    (i : Component) :
    amplitude h (oneDateShiftQuadrature s) k i =
      (if i = sc then (‖k‖ : ℂ) / Real.sqrt (2 * h * ‖k‖)
        else Complex.I / Real.sqrt (2 * h * ‖k‖)) * fourierSlice s k i := by
  rcases i with ij | u
  · rcases ij with ⟨i, j⟩
    change ((‖k‖ : ℂ) * transform (0 : Test) k + Complex.I * transform (s.1.val i j) k) /
        Real.sqrt (2 * h * ‖k‖) = _
    simp only [transform_zero, mul_zero, zero_add, fourierSlice, Sum.elim_inl, sc,
      reduceCtorEq, ite_false, div_eq_mul_inv]
    ring
  · cases u
    change ((‖k‖ : ℂ) * transform s.2 k + Complex.I * transform (0 : Test) k) /
        Real.sqrt (2 * h * ‖k‖) = _
    change _ = ((‖k‖ : ℂ) / Real.sqrt (2 * h * ‖k‖)) * transform s.2 k
    simp only [transform_zero, mul_zero, add_zero, div_eq_mul_inv]
    ring

/-- Complementary quadrature of the same real screened profile.
The scalar and tensor factors carry the opposite half-energy weights
from the corresponding slots of the zero-shift quadrature. -/
theorem oneDate_exists_shift_quadrature {h : ℝ} (hh : 0 < h) (f : Amp)
    (hf : ∀ i, ContDiff ℝ ∞ (fun k => f k i))
    (hc : ∀ i, HasCompactSupport (fun k => f k i))
    {a : ℝ} (ha : 0 < a) (hz : ∀ k, ‖k‖ < a → f k = 0)
    (hm : realMate f = f) (hs : ∀ k, k ≠ 0 → Screen k (f k)) :
    ∃ p : Test, ∃ P : TensorTest,
      (∀ k, transformSchwartz p k = (Real.sqrt (2*h) * ‖k‖ ^ (-1 / 2 : ℝ) : ℝ) * f k sc) ∧
      (∀ i j k, transformSchwartz (P i j) k =
        (Real.sqrt (2*h) * ‖k‖ ^ (1 / 2 - 4 : ℝ) : ℝ) * f k (.inl (i,j))) ∧
      amplitude h (oneDateShiftQuadrature (sliceOfPotentials p P)) =
        Complex.I • undoScalar f := by
  let b := Real.sqrt (2*h)
  obtain ⟨p, _, hp, _, _⟩ := exists_inverse_slice f hf hc ha hz hm hs b (-1 / 2)
  obtain ⟨q, P, _, hP, hF⟩ := exists_inverse_slice f hf hc ha hz hm hs b (1 / 2)
  refine ⟨p, P, hp, hP, ?_⟩
  funext k i
  rw [oneDateShiftQuadrature_amplitude]
  by_cases hk : k = 0
  · subst k
    have hZero : f 0 = 0 := hz 0 (by simpa using ha)
    cases i <;> simp [undoScalar, hZero]
  have hK := norm_pos_iff.2 hk
  have hS : Real.sqrt (2 * h * ‖k‖) = b * Real.sqrt ‖k‖ :=
    Real.sqrt_mul (by positivity) _
  have hb : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
  have hW : (Real.sqrt ‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hK).ne'
  rcases i with ⟨i,j⟩ | u
  · have ht := hF k hk (.inl (i,j))
    change fourierSlice (sliceOfPotentials p P) k (.inl (i,j)) = _ at ht
    rw [ht]
    simp only [Pi.smul_apply, smul_eq_mul, undoScalar,
      show (Sum.inl (i,j) : Component) ≠ sc by simp [sc], ite_false, hS,
      ← Real.sqrt_eq_rpow, Complex.ofReal_mul]
    field_simp [hb, hW]
  · cases u
    change (if sc = sc then ((‖k‖ : ℂ) / (Real.sqrt (2*h*‖k‖) : ℂ)) else _) *
      fourierSlice (sliceOfPotentials p P) k sc = _
    rw [ite_eq_left rfl, fourierSlice_component]
    change (_ : ℂ) * transformSchwartz p k = Complex.I * (-Complex.I * f k sc)
    rw [hp]
    simp only [hS, show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hK.le,
      ← Real.sqrt_eq_rpow, Complex.ofReal_inv, Complex.ofReal_mul]
    have hSq : (‖k‖ : ℂ) = (Real.sqrt ‖k‖ : ℂ) ^ 2 := by
      exact_mod_cast (Real.sq_sqrt hK.le).symm
    rw [hSq]
    field_simp [hb, hW]
    linear_combination f k sc * Complex.I_sq

/-- The zero-shift quadrature with explicit scalar and TT inverse-potential
weights, on the same real profile as the complementary quadrature. -/
theorem oneDate_exists_zero_quadrature {h : ℝ} (hh : 0 < h) (f : Amp)
    (hf : ∀ i, ContDiff ℝ ∞ (fun k => f k i))
    (hc : ∀ i, HasCompactSupport (fun k => f k i))
    {a : ℝ} (ha : 0 < a) (hz : ∀ k, ‖k‖ < a → f k = 0)
    (hm : realMate f = f) (hs : ∀ k, k ≠ 0 → Screen k (f k)) :
    ∃ q : Test, ∃ P : TensorTest,
      (∀ k, transformSchwartz q k = (-Real.sqrt (2*h) * ‖k‖ ^ (1 / 2 : ℝ) : ℝ) * f k sc) ∧
      (∀ i j k, transformSchwartz (P i j) k =
        (Real.sqrt (2*h) * ‖k‖ ^ (-1 / 2 - 4 : ℝ) : ℝ) * f k (.inl (i,j))) ∧
      commutingShift (sliceLabel (sliceOfPotentials q P)) = 0 ∧
      amplitude h (sliceLabel (sliceOfPotentials q P)) = undoScalar f := by
  let b := Real.sqrt (2 * h)
  obtain ⟨q, _, hq, _, _⟩ := exists_inverse_slice f hf hc ha hz hm hs (-b) (1 / 2)
  obtain ⟨p, P, _, hP, hSlice⟩ := exists_inverse_slice f hf hc ha hz hm hs b (-1 / 2)
  refine ⟨q, P, hq, hP, commutingShift_sliceLabel _, ?_⟩
  funext k i
  by_cases hk : k = 0
  · subst k
    have hZero : f 0 = 0 := hz 0 (by simpa using ha)
    cases i <;> simp [amplitude_sliceLabel, readWeight, undoScalar, hZero]
  have hK := norm_pos_iff.2 hk
  have hS : Real.sqrt (2 * h * ‖k‖) = b * Real.sqrt ‖k‖ :=
    Real.sqrt_mul (by positivity) _
  have hb : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
  have hW : (Real.sqrt ‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hK).ne'
  rw [amplitude_sliceLabel]
  rcases i with ⟨i,j⟩ | u
  · have ht := hSlice k hk (.inl (i,j))
    change fourierSlice (sliceOfPotentials q P) k (.inl (i,j)) = _ at ht
    rw [ht]
    simp only [undoScalar, show (Sum.inl (i,j) : Component) ≠ sc by simp [sc], ite_false, readWeight,
      hS, show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hK.le,
      ← Real.sqrt_eq_rpow, Complex.ofReal_mul, Complex.ofReal_inv]
    have hSq : (‖k‖ : ℂ) = (Real.sqrt ‖k‖ : ℂ) ^ 2 := by
      exact_mod_cast (Real.sq_sqrt hK.le).symm
    rw [hSq]
    field_simp [hb, hW]
  · cases u
    change readWeight h sc k * fourierSlice (sliceOfPotentials q P) k sc = _
    rw [fourierSlice_component]
    change (Complex.I / (Real.sqrt (2 * h * ‖k‖) : ℂ)) * transformSchwartz q k = _
    rw [hq]
    change _ = -Complex.I * f k sc
    simp only [hS, ← Real.sqrt_eq_rpow, Complex.ofReal_mul, Complex.ofReal_neg]
    field_simp [hb, hW]

private def oneDateCauchyBump {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ContDiffBump (0 : Space3) := ⟨r, R, hr, hR⟩

/-- The same centered smooth cutoff covers the closed inner ball and
places both Cauchy labels in the closed outer ball. -/
def oneDateCauchyMask {r R : ℝ} (hr : 0 < r) (hR : r < R) : Test :=
  (oneDateCauchyBump hr hR).hasCompactSupport.toSchwartzMap (oneDateCauchyBump hr hR).contDiff

theorem oneDateCauchyMask_one {r R : ℝ} (hr : 0 < r) (hR : r < R) {y : Space3}
    (hy : y ∈ Metric.closedBall 0 r) : oneDateCauchyMask hr hR y = 1 :=
  (oneDateCauchyBump hr hR).one_of_mem_closedBall hy

theorem oneDateCauchyMask_support {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    tsupport (oneDateCauchyMask hr hR : Space3 → ℝ) = Metric.closedBall 0 R :=
  (oneDateCauchyBump hr hR).tsupport_eq

/-- The compact support statement includes both entries of both scalar/TT
Cauchy quadratures. The first quadrature still has exactly zero shift. -/
theorem oneDate_cut_quadratures_supported {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (q p : Test) (Q P : TensorTest) :
    let χ := oneDateCauchyMask hr hR
    let z := sliceLabel (cutSlice χ q Q)
    let w := oneDateShiftQuadrature (cutSlice χ p P)
    commutingShift z = 0 ∧
    pairSupport (Metric.closedBall 0 R) z ∧
    pairSupport (Metric.closedBall 0 R) w := by
  intro χ z w
  obtain ⟨hz, hzSupp⟩ := cut_wick_factor χ q Q
  obtain ⟨hp, hP⟩ := cutSlice_support χ p P
  have hW : pairSupport (tsupport (χ : Space3 → ℝ)) w := by
    refine ⟨⟨hp, fun i j => ?_⟩, ⟨?_, hP⟩⟩
    · change tsupport (fun _ : Space3 => (0 : ℝ)) ⊆ _
      simp
    · change tsupport (fun _ : Space3 => (0 : ℝ)) ⊆ _
      simp
  have hMask : tsupport (χ : Space3 → ℝ) = Metric.closedBall 0 R :=
    oneDateCauchyMask_support hr hR
  exact ⟨hz, hMask ▸ hzSupp, hMask ▸ hW⟩

/-- The chart radius at contraction `s` is multiplied by the physical
chart length `a * c.length / s`. A strict outer radius inside the ball
allows the same cutoff in both quadratures. -/
theorem oneDate_cut_attained_quadratures {c : Constants} {a s b r : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hb : 0 < b) (hbr : b < r)
    (q p : Test) (Q P : TensorTest) :
    ∃ χ : Test,
      (∀ y ∈ Metric.closedBall (0 : Space3) (a * c.length * b / s), χ y = 1) ∧
      commutingShift (sliceLabel (cutSlice χ q Q)) = 0 ∧
      pairSupport (Metric.closedBall 0 (a * c.length * r / s)) (sliceLabel (cutSlice χ q Q)) ∧
      pairSupport (Metric.closedBall 0 (a * c.length * r / s))
        (oneDateShiftQuadrature (cutSlice χ p P)) := by
  have hl : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hIn : 0 < a * c.length * b / s := div_pos (mul_pos (mul_pos ha hl) hb) hs
  have hOut : a * c.length * b / s < a * c.length * r / s :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hbr (mul_pos ha hl)) hs
  exact ⟨oneDateCauchyMask hIn hOut, fun _ hy => oneDateCauchyMask_one hIn hOut hy,
    oneDate_cut_quadratures_supported hIn hOut q p Q P⟩

end QG.Scalar.Laboratory
