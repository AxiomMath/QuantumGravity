import QG.Scalar.Scattering.Radial.RadialMotionGeometry
import QG.Scalar.Scattering.Delay.DelayStarMask
import QG.Scalar.Scattering.Reserves.ReserveHalfRotation
import QG.Canonical.RadialPulse

/-! Covariance of the active pair mask in physical momentum coordinates. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel QG.Scalar.Binding Canonical.RadialDelay Canonical.RadialForms
open private delayRestrictPair_ordered from QG.Scalar.Scattering.Delay.DelayStarMask
open private reserveRotateFour reserve_total_rotate reserve_mass_rotate
  from QG.Scalar.Scattering.Reserves.ReserveHalfRotation

private theorem mask_rotate (c : Constants) (W : Windows) (n : ℕ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (p : Shell 2) :
    Q₂ c W n (R ∘ p) ↔ Q₂ c W n p := by
  simp only [Q₂, reserve_total_rotate, reserve_mass_rotate]
  simp only [reserveRotateFour, Function.comp_apply, LinearIsometryEquiv.norm_map]

private theorem restrictPair_onSector (S : RadialMotion) (c : Constants)
    (W : Windows) (n : ℕ) (u : Sector 2) :
    restrictPair c W n (S.onSector c u) = S.onSector c (restrictPair c W n u) := by
  funext p i
  cases S with
  | sign =>
    by_cases hp : Q₂ c W n p <;> simp [restrictPair, onSector, hp]
  | spatial y =>
    by_cases hp : Q₂ c W n p <;> simp [restrictPair, onSector, hp]
  | mate =>
    have hp' : Q₂ c W n (-p) ↔ Q₂ c W n p :=
      mask_rotate c W n (LinearIsometryEquiv.neg ℝ) p
    by_cases hp : Q₂ c W n p <;> simp [restrictPair, onSector, hp', hp]
  | rotate A hA =>
    let R := (vacancyLorentzRotation A hA).val
    have hp' : Q₂ c W n (vacancyShellIsometry R.symm 2 p) ↔ Q₂ c W n p :=
      mask_rotate c W n R.symm p
    by_cases hp : Q₂ c W n p <;>
      simp [restrictPair, onSector, BindingSourceRotation.spinMix, ← show
        R = (vacancyLorentzRotation A hA).val from rfl, hp', hp]

private theorem restrictPair_sum {ι : Type*} [Fintype ι] (c : Constants)
    (W : Windows) (n : ℕ) (d : ι → ℂ) (u : ι → Sector 2) :
    restrictPair c W n (∑ i, d i • u i) = ∑ i, d i • restrictPair c W n (u i) := by
  funext p j
  by_cases hp : Q₂ c W n p <;> simp [restrictPair, hp, Finset.sum_apply]

private theorem restrictPair_row {ι : Type*} [Fintype ι] (S : RadialMotion) (c : Constants)
    (W : Windows) (n : ℕ) (d : ι → ℂ) (u : ι → Sector 2) {v : Sector 2}
    (he : v =ᵐ[volume] ∑ i, d i • S.onSector c (u i)) :
    restrictPair c W n v =ᵐ[volume] ∑ i, d i • S.onSector c (restrictPair c W n (u i)) := by
  simp_rw [← restrictPair_onSector, ← restrictPair_sum]
  filter_upwards [he] with p hp
  funext j
  simp only [restrictPair, hp]

theorem masked_invariant {S : RadialMotion} {c : Constants} {M : UpperMesh} {b : Pairing 2 2}
    {ok : Sector 2 → Sector 2 → Prop} (d : Design c M) (n : ℕ)
    (h : S.PairInvariant c b ok) :
    S.PairInvariant c (Canonical.RadialPulse.masked d n b)
      (Canonical.RadialPulse.maskedDomain d n ok) := by
  intro ι _ _ W hW u u' v v' hu hv hu' hv' hok hok' heu hev
  let P := restrictPair c d.windows n
  exact h W hW (P ∘ u) (P ∘ u') (P ∘ v) (P ∘ v')
    (fun i => delayRestrictPair_ordered c d.windows n (hu i))
    (fun i => delayRestrictPair_ordered c d.windows n (hv i))
    (fun i => delayRestrictPair_ordered c d.windows n (hu' i))
    (fun i => delayRestrictPair_ordered c d.windows n (hv' i))
    hok hok'
    (fun a => restrictPair_row S c d.windows n (W a) u (heu a))
    (fun a => restrictPair_row S c d.windows n (W a) v (hev a))

end QG.Scalar.Scattering.RadialMotion
