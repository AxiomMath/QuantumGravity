import QG.Scalar.Scattering.Radial.RadialMotion
import QG.Canonical.RadialForms
import QG.Canonical.ActiveBands
import QG.Scalar.Scattering.PhaseSpace.CollisionBoostSpin

/-! Shell isometries, and the common weak covariance test at fixed spectator
momentum. The spin sums on the two sides are tested only on their own
readable domains. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate
namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel QG.Scalar.Binding Canonical.RadialForms

def rotation : RadialMotion → Space3 ≃ₗᵢ[ℝ] Space3
  | .mate => LinearIsometryEquiv.neg ℝ
  | .rotate A hA => (vacancyLorentzRotation A hA).val
  | _ => LinearIsometryEquiv.refl ℝ Space3

def shell (S : RadialMotion) (n : ℕ) : Shell n ≃ₗᵢ[ℝ] Shell n :=
  vacancyShellIsometry S.rotation n

theorem shell_preserving (S : RadialMotion) (n : ℕ) :
    MeasurePreserving (S.shell n) volume volume :=
  vacancyShellIsometry_measurePreserving _ _

theorem scalar_integral (S : RadialMotion) {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : X → ℂ) :
    S.scalar (∫ z, f z ∂μ) = ∫ z, S.scalar (f z) ∂μ := by
  cases S with
  | mate => exact (integral_conj (f := f)).symm
  | _ => rfl

def RotationLaw {r s : ℕ} (K : KernelRS r s) : Prop :=
  ∀ (L : Lorentz), L.L (1,0) = (1,0) →
    ∀ (p : Shell r) (q : Shell s), massShell p → massShell q → total p = total q →
    Canonical.ActiveBands.OffPairPoles r s p q → KernelBoostAt K L p q

def PairInvariant (S : RadialMotion) (c : Constants) {r s : ℕ} (b : Pairing r s)
    (ok : Sector r → Sector s → Prop) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (W : ι → ι → ℂ),
    (∀ i j, (∑ a, conj (W a i) * W a j) = if i = j then 1 else 0) →
    ∀ (u u' : ι → Sector r) (v v' : ι → Sector s),
    (∀ i, Ordered (cartesian c (u i))) → (∀ i, Ordered (cartesian c (v i))) →
    (∀ i, Ordered (cartesian c (u' i))) → (∀ i, Ordered (cartesian c (v' i))) →
    (∀ i, ok (u i) (v i)) → (∀ i, ok (u' i) (v' i)) →
    (∀ a, u' a =ᵐ[volume] ∑ i, W a i • S.onSector c (u i)) →
    (∀ a, v' a =ᵐ[volume] ∑ i, W a i • S.onSector c (v i)) →
    (∑ i, b (u' i) (v' i)) = S.scalar (∑ i, b (u i) (v i))

end QG.Scalar.Scattering.RadialMotion
