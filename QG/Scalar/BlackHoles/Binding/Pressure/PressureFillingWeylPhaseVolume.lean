import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylFlight
import QG.Boson.TensorTests.Screen
import Mathlib.LinearAlgebra.Trace

/-! The pointwise scalar plus transverse-traceless fibre in the phase-volume calculation.
-/

noncomputable section

open Function Set QG.ScalarModel QG.Boson QG.Boson.TensorTests
open scoped ComplexConjugate

namespace QG.Scalar.Binding.PressureFillingWeylPhaseVolume

open private plane plane_symm plane_trace tensorCoeff from QG.Boson.TensorTests.Screen

/-- The Cartesian projection matrix whose columns are the projected coordinate
vectors, including the single scalar coordinate. -/
def scalarTTProjection (k : Space3) : Matrix Component Component ℂ :=
  fun a b => screenCoordinate b k a

private theorem screenCoordinate_hermitian (k : Space3) (a b : Component) :
    conj (screenCoordinate a k b) = screenCoordinate b k a := by
  rcases a with ⟨a, a'⟩ | a <;> rcases b with ⟨b, b'⟩ | b
  · by_cases hk : k = 0
    · simp [screenCoordinate, hk]
    · simp only [screenCoordinate, ite_eq_right hk, Complex.conj_ofReal]
      congr 1
      unfold tensorCoeff
      rw [plane_symm k a b, plane_symm k a' b, plane_symm k a b', plane_symm k a' b']
      ring
  all_goals simp [screenCoordinate]

theorem scalarTTProjection_hermitian (k : Space3) : (scalarTTProjection k).IsHermitian := by
  ext a b
  exact screenCoordinate_hermitian k a b

private theorem scalarTTProjection_toLin'_apply (k : Space3) (v : Fibre) (a : Component) :
    (scalarTTProjection k).toLin' v a = ∑ b, screenCoordinate b k a * v b := rfl

theorem scalarTTProjection_screen (k : Space3) (v : Fibre) :
    Screen k ((scalarTTProjection k).toLin' v) := by
  have he : (scalarTTProjection k).toLin' v = ∑ b, v b • screenCoordinate b k := by
    ext a
    simp only [scalarTTProjection_toLin'_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [he]
  exact Finset.sum_induction _ (Screen k) (fun _ _ => screen_add) (screen_zero k)
    (fun b _ => screen_smul _ (screenCoordinate_screen b k))

theorem scalarTTProjection_fixes_screen {k : Space3} (hk : k ≠ 0) {v : Fibre}
    (hv : Screen k v) : (scalarTTProjection k).toLin' v = v := by
  ext a
  simpa only [scalarTTProjection_toLin'_apply, screenCoordinate_hermitian] using
    screenCoordinate_pair hk hv a

private theorem scalarTTProjection_isProj {k : Space3} (hk : k ≠ 0) :
    LinearMap.IsProj ((scalarTTProjection k).toLin').range (scalarTTProjection k).toLin' :=
  ⟨fun v => LinearMap.mem_range_self _ v, fun _ ⟨w, hw⟩ =>
    scalarTTProjection_fixes_screen hk (hw ▸ scalarTTProjection_screen k w)⟩

theorem scalarTTProjection_idempotent {k : Space3} (hk : k ≠ 0) :
    IsIdempotentElem (scalarTTProjection k) := by
  apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Component)).injective
  change (scalarTTProjection k * scalarTTProjection k).toLin' = (scalarTTProjection k).toLin'
  rw [Matrix.toLin'_mul]
  apply LinearMap.ext
  intro v
  exact scalarTTProjection_fixes_screen hk (scalarTTProjection_screen k v)

private theorem tt_diagonal_sum {k : Space3} (hk : k ≠ 0) :
    (∑ i : Axis, ∑ j : Axis, tensorCoeff k i j i j) = 2 := by
  have he (i j : Axis) : tensorCoeff k i j i j = plane k i i * plane k j j / 2 := by
    unfold tensorCoeff
    rw [plane_symm k j i]
    ring
  simp_rw [he, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, plane_trace hk]
  norm_num

/-- The scalar plus TT projection has trace three at every nonzero momentum. -/
theorem scalarTTProjection_trace {k : Space3} (hk : k ≠ 0) :
    (scalarTTProjection k).trace = 3 := by
  calc
    _ = (((∑ i : Axis, ∑ j : Axis, tensorCoeff k i j i j) : ℝ) : ℂ) + 1 := by
      simp [Matrix.trace, scalarTTProjection, Fintype.sum_sum_type, Fintype.sum_prod_type,
        screenCoordinate, hk]
    _ = 3 := by rw [tt_diagonal_sum hk]; norm_num

/-- Rank three follows from the trace of the idempotent on the Cartesian
complex fibre. Its range consists precisely of the scalar plus TT reads. -/
theorem scalarTTProjection_finrank {k : Space3} (hk : k ≠ 0) :
    Module.finrank ℂ ((scalarTTProjection k).toLin').range = 3 := by
  have ht := (scalarTTProjection_isProj hk).trace
  rw [Matrix.trace_toLin'_eq, scalarTTProjection_trace hk] at ht
  exact_mod_cast ht.symm

/-- The trace density at a nonzero fibre for every positive power of
the square of a real scalar multiple of the screen projection. For gates
acting on both sides, the real scalar is the symbol multiplied by the two
gate values. -/
theorem scalarTTProjection_gram_trace {k : Space3} (hk : k ≠ 0) (w : ℝ) (n : ℕ) :
    let C := (w : ℂ) • scalarTTProjection k
    ((C.conjTranspose * C) ^ (n + 1)).trace = 3 * (w : ℂ) ^ (2 * (n + 1)) := by
  have hH : (scalarTTProjection k).conjTranspose = scalarTTProjection k :=
    scalarTTProjection_hermitian k
  have hP := scalarTTProjection_idempotent hk
  dsimp only
  rw [Matrix.conjTranspose_smul, hH, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm,
    hP.eq, ← pow_two, smul_pow, hP.pow_succ_eq, Matrix.trace_smul, scalarTTProjection_trace hk,
    smul_eq_mul, ← pow_mul, mul_comm]

open PressureFillingSemiclassical (positiveSymbol positiveSymbol_support radialGate)

/-- Wider outer gates give the plateau required by the trace calculation. The strict margin
gives an open neighbourhood of the closed support of the position symbol on which both
identical outer gates are one. -/
theorem widerGate_plateau {b α β δ ε αGate βGate d : ℝ} (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hε : 0 < ε) (hd : 0 < d)
    (hl : d < α ^ 2 - αGate ^ 2) (hu : d < βGate ^ 2 - β ^ 2) :
    ∃ U : Set (Space3 × Space3), IsOpen U ∧ tsupport (positiveSymbol b α β δ ε) ⊆ U ∧
      ∀ q ∈ U, radialGate αGate βGate d ‖q.2‖ = 1 := by
  let U : Set (Space3 × Space3) :=
    {q | d < ‖q.2‖ ^ 2 - αGate ^ 2 ∧ d < βGate ^ 2 - ‖q.2‖ ^ 2}
  let C : Set (Space3 × Space3) := {q | α ≤ ‖q.2‖ ∧ ‖q.2‖ ≤ β}
  have hClosed : IsClosed C :=
    (isClosed_le continuous_const continuous_snd.norm).inter (isClosed_le continuous_snd.norm continuous_const)
  have hC : tsupport (positiveSymbol b α β δ ε) ⊆ C := by
    apply closure_minimal _ hClosed
    intro q hq
    obtain ⟨_, hAnnulus, _⟩ := positiveSymbol_support hb hβ hε hq
    exact ⟨hAnnulus.1.le, hAnnulus.2.le⟩
  have hCU : C ⊆ U := by
    intro q hq
    change α ≤ ‖q.2‖ ∧ ‖q.2‖ ≤ β at hq
    change d < ‖q.2‖ ^ 2 - αGate ^ 2 ∧ d < βGate ^ 2 - ‖q.2‖ ^ 2
    exact ⟨hl.trans_le (sub_le_sub_right (pow_le_pow_left₀ hα hq.1 2) _),
      hu.trans_le (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hq.2 2) _)⟩
  refine ⟨U, ?_, hC.trans hCU, ?_⟩
  · exact (isOpen_lt continuous_const ((continuous_snd.norm.pow 2).sub continuous_const)).inter
      (isOpen_lt continuous_const (continuous_const.sub (continuous_snd.norm.pow 2)))
  · intro q hq
    change d < ‖q.2‖ ^ 2 - αGate ^ 2 ∧ d < βGate ^ 2 - ‖q.2‖ ^ 2 at hq
    have h (s : ℝ) (hs : d ≤ s) : Real.smoothTransition (s / d) = 1 :=
      Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by simpa using hs))
    simp only [radialGate, h _ hq.1.le, h _ hq.2.le, mul_one]

/-- Multiplication of the position symbol by the two wider radial gates
preserves it pointwise, including on their transitions. -/
theorem widerGate_symbol_eq {b α β δ ε αGate βGate d : ℝ} (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hε : 0 < ε) (hd : 0 < d)
    (hl : d < α ^ 2 - αGate ^ 2) (hu : d < βGate ^ 2 - β ^ 2) (q : Space3 × Space3) :
    (radialGate αGate βGate d ‖q.2‖ : ℂ) ^ 2 * positiveSymbol b α β δ ε q =
      positiveSymbol b α β δ ε q := by
  obtain ⟨U, _, hSupport, hGate⟩ := widerGate_plateau (δ := δ) hb hα hβ hε hd hl hu
  by_cases hq : positiveSymbol b α β δ ε q = 0
  · simp [hq]
  · rw [hGate q (hSupport (subset_closure hq))]
    simp

end QG.Scalar.Binding.PressureFillingWeylPhaseVolume
