import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredGain

/-! The literal fitted source as a multiplier in the ordinary shell charts. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical Canonical.RadialDelay Scattering QG.Spectral

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
variable {d : Design c M} {V : CellReserve.Data x M ϑ}

/-- Both constituents of the exact fitted-source projection are read in
one diagonal shell multiplier. -/
theorem rareReturn_outgoing_fit_wave (F : UpperClock.Fit d V) (n : ℕ) (v : x.H.E) :
    x.F.wave n (F.X v) =ᵐ[volume] fun k =>
      if UpperClock.freeReserve c V.blocks k ∨ k ∈ CellRegion.activeSet c d.windows
        F.region.profiles V.blocks.a F.region.carrierStart V.blocks.trialPower n
      then x.F.wave n v k else 0 := by
  filter_upwards [F.union n v, F.region.wave n v] with k hk ha
  rw [hk, ha]
  by_cases hr : UpperClock.freeReserve c V.blocks k <;> simp [hr]

theorem rareReturn_outgoing_fit_commutes_energy (F : UpperClock.Fit d V)
    {I : Set ℝ} (hI : MeasurableSet I) : Commute F.X (x.F.energy.P I) := by
  rw [x.F.totalEnergy I hI]
  let J := (Prod.fst : Four → ℝ) ⁻¹' I
  have hJ : MeasurableSet J := measurable_fst hI
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality x.F
  intro n
  change x.F.wave n (F.X (x.F.charge.P J v)) =ᵐ[volume] x.F.wave n (x.F.charge.P J (F.X v))
  filter_upwards [rareReturn_outgoing_fit_wave F n (x.F.charge.P J v), rareReturn_outgoing_fit_wave F n v,
    x.F.particles J hJ n v, x.F.particles J hJ n (F.X v)] with k h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₂, h₃]
  split_ifs <;> rfl

theorem rareReturn_outgoing_fit_commutes_count (F : UpperClock.Fit d V)
    {I : Set ℝ} (hI : MeasurableSet I) : Commute F.X (x.F.number.P I) := by
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality x.F
  intro n
  change x.F.wave n (F.X (x.F.number.P I v)) =ᵐ[volume] x.F.wave n (x.F.number.P I (F.X v))
  filter_upwards [rareReturn_outgoing_fit_wave F n (x.F.number.P I v), rareReturn_outgoing_fit_wave F n v,
    x.F.count I hI n v, x.F.count I hI n (F.X v)] with k h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₂, h₃]
  split_ifs <;> rfl

theorem rareReturn_outgoing_fit_graph (F : UpperClock.Fit d V) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {v y : x.H.E} (hy : Graph x.F.energy.operator v y) :
    Graph x.F.energy.operator (F.X v) (F.X y) := by
  have hy' : Graph ((S.fock c.hbar).energy.mult freq) v y := by rwa [← hF]
  rw [hF]
  apply (S.energy_graph freqMeas _ _).mpr
  intro n
  have hv := rareReturn_outgoing_fit_wave F n v
  have hz := rareReturn_outgoing_fit_wave F n y
  rw [hF] at hv hz
  filter_upwards [(S.energy_graph freqMeas _ _).mp hy' n, hv, hz] with k hk hvk hzk
  change S.wave n (F.X v) k = _ at hvk
  change S.wave n (F.X y) k = _ at hzk
  rw [hvk, hzk]
  split_ifs
  · exact hk
  · simp

end QG.Scalar.Fields
