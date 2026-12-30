import QG.Scalar.Integration.Calibration.CalibrationStaticGraph
import QG.Recognition.Amplification

/-! Support prices on the common input of the four late factors. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel Recognition
open private densityColumns from QG.Scalar.Integration.Calibration.CalibrationStaticGraph

set_option autoImplicit false

variable {H : Hilbert}

/-- The displacement of the density columns in their Hilbert sum and the
displacement of the distinguished vector on the same original input. -/
def registeredInputDefect (U : Unitary H H) (ρ : State H) (v : H.E) : ℝ :=
  ‖amplify ℕ (unitaryOp U) (densityColumns ρ) - densityColumns ρ‖ + ‖U v - v‖

private theorem registeredInputDefect_trans (U V : Unitary H H) (ρ : State H) (v : H.E) :
    registeredInputDefect (U.trans V) ρ v ≤
      registeredInputDefect U ρ v + registeredInputDefect V ρ v := by
  let a := densityColumns ρ
  let A := amplify ℕ (unitaryOp U)
  let B := amplify ℕ (unitaryOp V)
  have hApply : amplify ℕ (unitaryOp (U.trans V)) a = B (A a) :=
    lp.ext (funext fun _ => rfl)
  have hColumns := dist_triangle (B (A a)) (B a) a
  simp only [dist_eq_norm, ← map_sub B] at hColumns
  rw [show ‖B (A a - a)‖ = ‖A a - a‖ from amplifyUnit V _] at hColumns
  have hVector := dist_triangle (V (U v)) (V v) v
  simp only [dist_eq_norm, ← map_sub V, V.norm_map] at hVector
  change ‖amplify ℕ (unitaryOp (U.trans V)) a - a‖ + ‖V (U v) - v‖ ≤
    (‖A a - a‖ + ‖U v - v‖) + (‖B a - a‖ + ‖V v - v‖)
  rw [hApply]
  linarith only [hColumns, hVector]

private theorem registeredInputDefect_symm (U : Unitary H H) (ρ : State H) (v : H.E) :
    registeredInputDefect U.symm ρ v = registeredInputDefect U ρ v := by
  let a := densityColumns ρ
  let A := amplify ℕ (unitaryOp U)
  let B := amplify ℕ (unitaryOp U.symm)
  have hInv : A (B a) = a := lp.ext (funext fun j => U.apply_symm_apply (a j))
  have hColumns : ‖B a - a‖ = ‖A a - a‖ := by
    rw [← show ‖A (B a - a)‖ = ‖B a - a‖ from amplifyUnit U _, map_sub, hInv, norm_sub_rev]
  have hVector : ‖U.symm v - v‖ = ‖U v - v‖ := by
    rw [← U.norm_map (U.symm v - v), map_sub, U.apply_symm_apply, norm_sub_rev]
  exact congrArg₂ (· + ·) hColumns hVector

/-- The four prices use the same prepared input. The inverse clock
rotation in the product has exactly the forward clock's defect. -/
theorem registeredLateProduct_telescope {c : Constants} {x : Realized c}
    (F : Factors x) (ρ : State x.H) (v : x.H.E) :
    registeredInputDefect (((F.emission.trans F.occupied).trans F.clockRotation.symm).trans F.binding) ρ v ≤
      registeredInputDefect F.emission ρ v + registeredInputDefect F.occupied ρ v +
        registeredInputDefect F.clockRotation ρ v + registeredInputDefect F.binding ρ v := by
  calc
    _ ≤ registeredInputDefect ((F.emission.trans F.occupied).trans F.clockRotation.symm) ρ v +
        registeredInputDefect F.binding ρ v :=
      registeredInputDefect_trans ((F.emission.trans F.occupied).trans F.clockRotation.symm) F.binding ρ v
    _ ≤ (registeredInputDefect (F.emission.trans F.occupied) ρ v +
          registeredInputDefect F.clockRotation.symm ρ v) + registeredInputDefect F.binding ρ v :=
      add_le_add
        (registeredInputDefect_trans (F.emission.trans F.occupied) F.clockRotation.symm ρ v) le_rfl
    _ ≤ _ := by
      rw [registeredInputDefect_symm]
      exact add_le_add (add_le_add (registeredInputDefect_trans F.emission F.occupied ρ v) le_rfl) le_rfl

/-- A unitary that fixes every complementary input costs at most twice
the norm of the active part. The column norm is the square root of a
single read on the original normal state. -/
theorem registeredInputDefect_of_support (U : Unitary H H) (ρ : State H) (v : H.E)
    (P : Op H) (h : ∀ w, U (w - P w) = w - P w) :
    registeredInputDefect U ρ v ≤ 2 * (Real.sqrt (ρ.read (P.adjoint * P)).re + ‖P v‖) := by
  let a := densityColumns ρ
  let p := amplify ℕ P a
  have hPoint (w : H.E) : ‖U w - w‖ ≤ 2 * ‖P w‖ := by
    have he : U w - w = U (P w) - P w := calc
      _ = (U (w - P w) + U (P w)) - ((w - P w) + P w) := by
        rw [← map_add, sub_add_cancel]
      _ = _ := by rw [h w]; abel
    rw [he]
    simpa only [U.norm_map, two_mul] using norm_sub_le (U (P w)) (P w)
  have hColumns : ‖amplify ℕ (unitaryOp U) a - a‖ ≤ 2 * ‖p‖ := by
    apply idleBound (by norm_num : (0 : ℝ) ≤ 2)
    intro j
    exact hPoint (a j)
  have hRead : HasSum (fun j => ‖p j‖ ^ 2) (ρ.read (P.adjoint * P)).re := by
    change HasSum (fun j => ‖P (ρ.vec j)‖ ^ 2) (ρ.read (P.adjoint.comp P)).re
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
      using Complex.hasSum_re (readSum ρ (P.adjoint.comp P))
  have hNorm : Real.sqrt (ρ.read (P.adjoint * P)).re = ‖p‖ := by
    rw [hRead.unique (idleSquare p), Real.sqrt_sq (norm_nonneg _)]
  unfold registeredInputDefect
  rw [hNorm, mul_add]
  exact add_le_add hColumns (hPoint v)

end QG.Scalar.Integration
