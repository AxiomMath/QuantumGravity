import QG.Boson.GraphCore
import QG.Canonical.RadialDelay
import QG.Scalar.Scattering.Delay.DelayPairPosition

/-! Operator equality from integrable coherent-state matrix elements. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Boson Scattering
open private sectors from QG.Canonical.RadialDelay

set_option autoImplicit false

/-- Componentwise integrable physical amplitudes suffice to test the matrix
of a bounded operator on the realized Fock space. -/
theorem nearby_ext {c : Constants} (x : Realized c) {A B : Op x.H}
    (h : ∀ (f g : Amp), Amplitude f → Amplitude g →
      (∀ i, Integrable (fun k => f k i)) → (∀ i, Integrable (fun k => g k i)) →
      ⟪x.F.expVec f, A (x.F.expVec g)⟫_ℂ = ⟪x.F.expVec f, B (x.F.expVec g)⟫_ℂ) : A = B := by
  let S := sectors x
  have hValid (z : Label) : Amplitude (amplitude c.hbar z) :=
    Boson.amplitude_valid c.quantum z
  have hExp (z : Label) : S.expVec (amplitude c.hbar z) = x.F.expVec (amplitude c.hbar z) :=
    S.ext fun n => (S.exponential (hValid z) n).trans
      (x.F.exponential (amplitude c.hbar z) (hValid z) n).symm
  have hIntegrable {z : Label} (hz : BoundedLabel c.hbar z) (i : Component) :
      Integrable (fun k => amplitude c.hbar z k i) := by
    obtain ⟨_, R, hR⟩ := hz
    apply delayCompact_integrable (R := R) ((hValid z).1 i)
    intro k hk
    exact congrFun (hR k (by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hk)) i
  apply ContinuousLinearMap.ext_on (S.annular_dense c.quantum)
  rintro _ ⟨g, hg, rfl⟩
  dsimp only
  rw [hExp g]
  apply ext_inner_right ℂ
  have hInner : innerSL ℂ (A (x.F.expVec (amplitude c.hbar g))) =
      innerSL ℂ (B (x.F.expVec (amplitude c.hbar g))) := by
    apply ContinuousLinearMap.ext_on (S.annular_dense c.quantum)
    rintro _ ⟨f, hf, rfl⟩
    dsimp only
    rw [hExp f, innerSL_apply_apply, innerSL_apply_apply,
      ← inner_conj_symm (A _) _, ← inner_conj_symm (B _) _]
    exact congrArg (starRingEnd ℂ) (h _ _ (hValid f) (hValid g) (hIntegrable hf) (hIntegrable hg))
  exact fun v => DFunLike.congr_fun hInner v


end QG.Scalar.Integration.RegisteredNearby
