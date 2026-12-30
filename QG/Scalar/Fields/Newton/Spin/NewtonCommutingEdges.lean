import QG.Scalar.Fields.Newton.Spin.NewtonWickSequence
import QG.Scalar.Fields.Newton.Spin.NewtonPlateauSequence

/-! Physical Taylor limits at moving, active radii of a commuting opening. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open private centre_bound_le from QG.Scalar.Fields.Newton.Spin.NewtonCentreLimit

set_option autoImplicit false
set_option maxRecDepth 8192

/-- In the physical chart the leading mass uses the same energy on
both lower edges. The literal measured exterior has reached its plateau. -/
theorem newton_commuting_edges {c : Constants} {x : Realized c} {M : UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A b ℓ C₀)
    (hℓ : Tendsto ℓ atTop atTop)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 P.b₀)
    {z : Label} (hz : commutingShift z = 0)
    (hc : smallData (QG.Geometry.einsteinChart c).radius z)
    (hpos : 0 < normAmp (energyData c z))
    (hY : xNorm 2 (energyData c z) < Real.sqrt (c.mass*a)/(4*(1+c.length^2)))
    (f : ℝ → Amp) (hf : ∀ᶠ L in atTop, Amplitude (f L) ∧ X 2 (toEnergy c (f L)))
    (hlim : Tendsto (fun L => xNorm 2 (toEnergy c (f L) - energyData c z)) atTop (𝓝 0))
    {L : ℕ → ℝ} {i : ℕ → ℕ} (hLtop : Tendsto L atTop atTop) (hi : Tendsto i atTop atTop)
    (hL : ∀ n, 0 < L n)
    (hMass : ∀ n, movingOrderedWaitTaylorMassProfile c a
      (L n / scale (i n) * normAmp (toEnergy c (f (L n)))^2) ≠ 0)
    {s : ℝ} (hs : 0 < s) (ht : Tendsto (fun n => L n / scale (i n)) atTop (𝓝 s)) :
    let E := normAmp (energyData c z)^2
    let R := (QG.Geometry.einsteinChart c).energy z - E
    (∀ᶠ n in atTop, newtonActivationValue d A.profiles a (i n)
      (trialOrderedExteriorTaper d.windows (i n)) (f (L n)) (L n) = 1) ∧
    ∀ q ≥ (1:ℝ), Tendsto (fun n => (newtonDyadWick d a b ℓ (f (L n)) (L n) (i n) q).1)
      atTop (𝓝 ((s * E)^2 * (s*R))) := by
  have hy := CarrierLabels.smoothLabels c z 2
  have hX := hf.mono fun _ h => h.2
  have he := (newton_centre_limit c hy hY f hX hlim).2.1
  obtain ⟨h₁,hu⟩ := newton_active_scale c A.a_pos hy hY (he.comp hLtop) ht hMass
  obtain ⟨hRad,hR⟩ := newton_commuting_remainder A.a_pos hSmall hz hc
    (hY.le.trans (centre_bound_le c a)) h₁ hu
  refine ⟨newton_plateau_sequence d A.profiles A.a_pos hy hpos hY f hX hlim hLtop hi hL
    hMass hs ht, ?_⟩
  intro q hq
  have h := newton_wick_sequence d P hℓ hq hi hL hs ht (f := f ∘ L)
    (hLtop.eventually hf) hy (hlim.comp hLtop) hRad
  rw [hR] at h
  exact h

end QG.Scalar.Fields
