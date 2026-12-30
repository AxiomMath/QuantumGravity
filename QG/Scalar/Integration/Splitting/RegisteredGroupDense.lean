import QG.Scalar.Integration.Splitting.RegisteredGroupRectangles
import QG.Scalar.Scattering.UpperClock.Operators.FieldOperatorLimits
import QG.Scalar.Scattering.Transport.FieldRadialAction

/-! Separated spin coefficients suffice for testing phased group packets. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering

set_option autoImplicit false

/-- Uniform control in time extends the separated packet tests to every spin wave. -/
theorem groupSpin_dense (c : Constants) (out : Bool)
    (P : Submodule ℂ (ℝ → completedHilbert.E)) {a b k : ℕ}
    (e : Fin (a+b) ≃ Fin k) (π : SignedPhasePartition k) (i : Spins k)
    (h : ∀ f : SpinWave k, ∀ u : SpinWave a, ∀ v : SpinWave b,
      (∀ᵐ z ∂(volume : Measure (Shell a)).prod (volume : Measure (Shell b)),
        f (groupAppend e z) = u z.1 * v z.2) →
      (fun t => (spinCoord completedSectors k i).adjoint
        (fieldPacketPhase volume c measurable_id π t f)) ∈ fieldClose out P)
    (f : SpinWave k) :
    (fun t => (spinCoord completedSectors k i).adjoint
      (fieldPacketPhase volume c measurable_id π t f)) ∈ fieldClose out P := by
  let A := (spinCoord completedSectors k i).adjoint
  let U (t : ℝ) : SpinWave k ≃ₗᵢ[ℂ] SpinWave k :=
    fieldPacketPhase volume c measurable_id π t
  let T : SpinWave k →ₗ[ℂ] (ℝ → completedHilbert.E) :=
    { toFun := fun w t => A (U t w)
      map_add' := fun u v => by
        funext t
        simp only [map_add, Pi.add_apply]
      map_smul' := fun z u => by
        funext t
        simp only [RingHom.id_apply, map_smul, Pi.smul_apply] }
  let M := (fieldClose out P).comap T
  have hClosed : IsClosed (M : Set (SpinWave k)) := by
    apply closure_subset_iff_isClosed.mp
    intro x hx
    change T x ∈ fieldClose out P
    apply fieldClose_approx
    intro ε hε
    have hC : 0 < ‖A‖ + 1 := by positivity
    obtain ⟨y, hy, hNear⟩ := Metric.mem_closure_iff.mp hx _ (div_pos hε hC)
    refine ⟨T y, hy, Eventually.of_forall fun t => ?_⟩
    change ‖A (U t x) - A (U t y)‖ ≤ ε
    rw [← map_sub, ← map_sub]
    calc
      _ ≤ ‖A‖ * ‖U t (x - y)‖ := A.le_opNorm _
      _ = ‖A‖ * ‖x - y‖ := by rw [(U t).norm_map]
      _ ≤ (‖A‖ + 1) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ ≤ ε := (le_div_iff₀' hC).mp (by simpa only [dist_eq_norm] using hNear.le)
  have hTop : M = ⊤ := groupAppend_dense e M hClosed h
  exact Submodule.eq_top_iff'.mp hTop f

end QG.Scalar.Integration.RegisteredSplitting
