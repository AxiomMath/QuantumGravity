import QG.Canonical.RadialForms
import QG.Scalar.Scattering.LowerClock.LiftIntegrability
import QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates
import QG.Scalar.Scattering.Collision.Generators.OrdinaryEnergyBand
import QG.Scalar.Scattering.PhaseSpace.ShellMarginals

/-! The invariant-mass cutoff of a conversion lift on a lab-energy sublevel. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialForms LogMass

variable {c : Constants} {x : Realized c}

private theorem conversion_spectator_energy_support {n : ℕ} {D : ℝ}
    (u : x.H.E) (hu : boundedEnergy x D u) (a : Spins n) :
    ∀ᵐ k : Shell n ∂volume, ∀ᵐ q : Shell 2 ∂volume,
      D < (total q).1 → spectator (r := 2) x u k a q = 0 := by
  have hs (i : Spins 2) := Measure.ae_ae_of_ae_prod
    (wave_append_activeEnergy_support (r := 2) (n := n) u (Fin.append i a) hu)
  filter_upwards [ae_all_iff.mpr hs] with k hk
  filter_upwards [ae_all_iff.mpr hk] with q hq hD
  funext i
  have hzero := hq i hD
  change (jac c q : ℂ) * x.F.wave (2+n) u (Fin.append (c.hbar⁻¹ • q) k) (Fin.append i a) = 0
  rw [hzero, mul_zero]

private theorem conversion_entry_mass_cut (p : Packets x) (K : KernelRS 2 2)
    (D : ℝ) (U V : Sector 2)
    (h : ∀ᵐ z ∂p.measure 2 2, D < invariantMass (total z.1) → U z.1 = 0 ∨ V z.2 = 0) :
    entry p K U V =
      entry p (fun q l i j =>
        if massShell q ∧ massShell l ∧ invariantMass (total q) ≤ D then K q l i j else 0) U V := by
  apply integral_congr_ae
  filter_upwards [(p.coarea 2 2 (by decide) (by decide)).1, h] with z hz hs
  by_cases hm : invariantMass (total z.1) ≤ D
  · have hcut : massShell z.1 ∧ massShell z.2 ∧ invariantMass (total z.1) ≤ D := ⟨hz.1, hz.2.1, hm⟩
    simp only [contraction, ite_eq_left hcut]
  · rcases hs (lt_of_not_ge hm) with hU | hV
    · simp [contraction, hU]
    · simp [contraction, hV]

private theorem conversion_active_mass_cut (p : Packets x) (ϑ : Cutoff) (w : Option ℝ)
    (K : KernelRS 2 2) (D : ℝ) (U V : Sector 2)
    (hu : ∀ᵐ q ∂volume, D < (total q).1 → U q = 0)
    (hv : ∀ᵐ q ∂volume, D < (total q).1 → V q = 0) :
    active p ϑ w K U V =
      active p ϑ w (fun q l i j =>
        if massShell q ∧ massShell l ∧ invariantMass (total q) ≤ D then K q l i j else 0) U V := by
  have hμ := p.coarea 2 2 (by decide) (by decide)
  obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
  have hLeft : ∀ᵐ z ∂p.measure 2 2, D < invariantMass (total z.1) →
      U z.1 = 0 ∨ (LogMass.transform ϑ w V) z.2 = 0 := by
    filter_upwards [hμ.1, hL.ae hu] with z hz hU hD
    exact Or.inl (hU (hD.trans_le (mass_le_lab_energy _ (future_total_of_massShell hz.1))))
  have hRight : ∀ᵐ z ∂p.measure 2 2, D < invariantMass (total z.1) →
      (LogMass.transform ϑ w U) z.1 = 0 ∨ V z.2 = 0 := by
    filter_upwards [hμ.1, hR.ae hv] with z hz hV hD
    have he : D < (total z.1).1 :=
      hD.trans_le (mass_le_lab_energy _ (future_total_of_massShell hz.1))
    exact Or.inr (hV (hz.2.2 ▸ he))
  unfold active
  rw [conversion_entry_mass_cut p K D U (LogMass.transform ϑ w V) hLeft,
    conversion_entry_mass_cut p K D (LogMass.transform ϑ w U) V hRight]

/-- On a Fock energy sublevel the active pair mass can be cut at the same bound
in each term of the conversion form. -/
theorem fastConversion_mass_cut (p : Packets x) (ϑ : Cutoff) (w : Option ℝ)
    (n : ℕ) (K : KernelRS 2 2) {D : ℝ} {u v : x.H.E}
    (hu : boundedEnergy x D u) (hv : boundedEnergy x D v) :
    RadialForms.lifted x (RadialForms.active p ϑ w K) n u v =
      RadialForms.lifted x (RadialForms.active p ϑ w (fun q l i j =>
        if massShell q ∧ massShell l ∧ invariantMass (total q) ≤ D then K q l i j else 0)) n u v := by
  unfold RadialForms.lifted
  apply congrArg (fun z : ℂ => (RadialForms.coefficient 2 2 n : ℂ) * z)
  refine Finset.sum_congr rfl fun a _ => integral_congr_ae ?_
  filter_upwards [conversion_spectator_energy_support u hu a, conversion_spectator_energy_support v hv a]
    with k hU hV
  exact conversion_active_mass_cut p ϑ w K D (spectator x u k a) (spectator x v k a) hU hV

end QG.Scalar.Scattering
