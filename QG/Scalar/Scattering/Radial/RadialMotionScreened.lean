import QG.Scalar.Scattering.Radial.RadialMotionGeometry
import QG.Scalar.Scattering.LateTime.Groups.LogMassSpin

/-! Screened input columns suffice for the conserving contraction. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate
namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Canonical.RadialForms

def EntryInvariant (S : RadialMotion) {c : Constants} {x : Realized c}
    (p : Packets x) {r s : ℕ} (K : KernelRS r s) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (W : ι → ι → ℂ),
    (∀ i j, (∑ a, conj (W a i) * W a j) = if i = j then 1 else 0) →
    ∀ (u u' : ι → Sector r) (v v' : ι → Sector s),
    (∀ i, ∀ᵐ k ∂volume, SpinScreened k (u i k)) →
    (∀ i, ∀ᵐ k ∂volume, SpinScreened k (v i k)) →
    (∀ i, readable p K (u i) (v i)) → (∀ i, readable p K (u' i) (v' i)) →
    (∀ a, u' a =ᵐ[volume] ∑ i, W a i • S.onSector c (u i)) →
    (∀ a, v' a =ᵐ[volume] ∑ i, W a i • S.onSector c (v i)) →
    (∑ i, entry p K (u' i) (v' i)) = S.scalar (∑ i, entry p K (u i) (v i))

end QG.Scalar.Scattering.RadialMotion
