import QG.Scalar.Scattering.LateTime.Groups.LateLift
import QG.Scalar.Scattering.LateTime.Groups.LateLiftActive
import QG.Scalar.Scattering.LateTime.Groups.LateLiftEntry
import QG.Scalar.Scattering.LateTime.Groups.LateLiftSupport
import QG.Scalar.Scattering.LowerClock.LowerClockActiveAdjoint

/-! Both orientations of the local principal term transfer the physical
momentum support by the same reachability law as a stationary vertex. -/

noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private lowerClock_activeEntry_swap from QG.Scalar.Scattering.LowerClock.LowerClockActiveAdjoint

variable {c : Constants} {x : Realized c}

/-- Support transport at a fixed degree, allowing arbitrary angular
bands, spectators and signed formation dates. -/
def LateTransfer (x : Realized c) (d : ℕ) (T : Op x.H) : Prop :=
  ∀ {N : ℕ} {P : ∀ j, Set (Shell j)}, (∀ j, IsCompact (P j)) → (∀ j > N, P j = ∅) →
    ∀ {u : x.H.E}, CollisionWaveSupported x P u →
      CollisionWaveSupported x (degreeReachable c d N P) (T u)

namespace LateLift

variable {p : Packets x} {m l n : ℕ} {K : KernelRS (2+m) (2+l)} {B : ℝ}
  (H : LateLift p K B n) (ϑ : Cutoff) (w : ℝ) (L : ℕ)

theorem active_inner (hw : WidthValid (some w)) (u v : x.H.E) :
    ⟪v,H.active ϑ w L u⟫_ℂ =
      RadialForms.lifted x (RadialForms.active p ϑ (some w) K) n
        (LowerClock.cut x B L u) (LowerClock.cut x B L v) := by
  rw [active,lateLiftSum_inner]
  exact late_lift_active p K ϑ hw B n L H.slot u v

theorem principal_inner (t : ℝ) (u v : x.H.E) :
    ⟪v,H.principal ϑ w L t u⟫_ℂ =
      RadialForms.lifted x (RadialForms.entry p (lateKernel c ϑ w t K)) n
        (LowerClock.cut x B L u) (LowerClock.cut x B L v) := by
  rw [principal,lateLiftSum_inner]
  exact late_lift_entry p K ϑ w t B n L H.slot u v

theorem principal_transfer (t : ℝ) :
    LateTransfer x (2+m+(2+l)) (H.principal ϑ w L t) := by
  intro N P hP hN u hu
  exact late_lift_degree_support p _ (by omega) (by omega) n B L hP hN hu
    (H.principal_inner ϑ w L t u)

theorem principal_adjoint_transfer (t : ℝ) :
    LateTransfer x (2+m+(2+l)) (H.principal ϑ w L t).adjoint := by
  let J := lateKernel c ϑ w t K
  let A : KernelRS (2+l) (2+m) := fun q r j i => conj (J r q i j)
  have he (u v : x.H.E) : RadialForms.lifted x (RadialForms.entry p A) n u v =
      conj (RadialForms.lifted x (RadialForms.entry p J) n v u) := by
    have hs : ∀ᵐ z ∂p.measure (2+m) (2+l), ∀ i j, A z.2 z.1 j i = conj (J z.1 z.2 i j) :=
      ae_of_all _ fun _ _ _ => rfl
    simp only [RadialForms.lifted, lowerClock_activeEntry_swap p (by omega) (by omega) J A hs,
      map_mul, Complex.conj_ofReal, map_sum, integral_conj]
    unfold RadialForms.coefficient
    rw [mul_comm (((2+l)+n).factorial : ℝ) (((2+m)+n).factorial : ℝ),
      mul_comm ((2+l).factorial : ℝ) ((2+m).factorial : ℝ)]
  intro N P hP hN u hu
  rw [Nat.add_comm (2+m) (2+l)]
  apply late_lift_degree_support p A (by omega) (by omega) n B L hP hN hu
  intro v
  rw [he,adjoint_inner_right,← inner_conj_symm,principal_inner]

end LateLift

end QG.Scalar.Scattering
