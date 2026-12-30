import QG.Scalar.Scattering.UpperClock.Operators.UpperFittedProjection
import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalCoarseMesh

/-! Free energy support and completeness of the free decisions on the fitted carrier. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical RadialDelay UpperClock

open private fittedRegion_measurable fittedRegion_perm from QG.Scalar.Scattering.UpperClock.Operators.UpperFittedProjection
open private upperMass_pos from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh} {ϑ : LogMass.Cutoff}
variable (d : Design c M) (V : CellReserve.Data x M ϑ)
variable (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower)

private theorem fittedProjection_wave_region (n : ℕ) (v : x.H.E) :
    x.F.wave n (fittedProjection d V A v) =ᵐ[volume] fun k =>
      if k ∈ fittedRegion d V A n then x.F.wave n v k else 0 :=
  CellRegion.shellSetProjection_wave x _ (fittedRegion_measurable d V A)
    (fittedRegion_perm d V A) n v

/-- The fitted carrier is a multiplication projection in the free shell charts. -/
theorem fittedProjection_commutes_energy {B : Set ℝ} (hB : MeasurableSet B) :
    Commute (fittedProjection d V A) (x.F.energy.P B) := by
  rw [x.F.totalEnergy B hB]
  let S : Set Four := Prod.fst ⁻¹' B
  have hS : MeasurableSet S := measurable_fst hB
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality x.F
  intro n
  let X := fittedProjection d V A
  filter_upwards [fittedProjection_wave_region d V A n (x.F.charge.P S v),
    fittedProjection_wave_region d V A n v, x.F.particles S hS n v,
    x.F.particles S hS n (X v)] with k h₁ h₂ h₃ h₄
  change x.F.wave n (X (x.F.charge.P S v)) k = x.F.wave n (x.F.charge.P S (X v)) k
  rw [h₁, h₄, h₂, h₃]
  split_ifs <;> rfl

private theorem fittedRegion_energy_ge {n : ℕ} {k : Shell n}
    (hk : k ∈ fittedRegion d V A n) : M.B ≤ energy c k := by
  have hEres : M.B ≤ V.blocks.Eres := by
    obtain ⟨i, hi⟩ := V.blocks.reserveBoundary
    change M.B ≤ CellReserve.reserveStart V.blocks.a V.blocks.trialPower
    rw [← hi, ← M.first]
    exact M.ordered.monotone (Nat.zero_le _)
  rcases hk with hreserve | hactive
  · obtain ⟨j, hj, hjk, -⟩ := hreserve
    exact hEres.trans (hj.trans hjk.1)
  · obtain ⟨i, hi, hregion⟩ := hactive
    have hScale : 0 < CellRegion.scale i := by unfold CellRegion.scale; positivity
    have hLower : V.blocks.a / 2 ≤ energy c k / CellRegion.scale i := hregion.2.2.2.1.1
    have hMono : (2 : ℝ) ^ V.blocks.trialPower ≤ 2 ^ i :=
      pow_le_pow_right₀ (by norm_num) hi
    have hBound : V.blocks.a * 2 ^ V.blocks.trialPower ≤ V.blocks.a * 2 ^ i :=
      mul_le_mul_of_nonneg_left hMono V.blocks.a_pos.le
    have hNonneg : 0 ≤ V.blocks.a * 2 ^ i := by positivity [V.blocks.a_pos]
    have h := (le_div_iff₀ hScale).mp hLower
    dsimp [CellRegion.scale] at h
    apply hEres.trans
    change V.blocks.a * 2 ^ V.blocks.trialPower / 4 ≤ energy c k
    linarith

private theorem fittedProjection_above_mesh :
    x.F.energy.P (Ici (c.mass * M.B)) * fittedProjection d V A = fittedProjection d V A := by
  rw [x.F.totalEnergy _ measurableSet_Ici]
  let S : Set Four := Prod.fst ⁻¹' Ici (c.mass * M.B)
  have hS : MeasurableSet S := measurable_fst measurableSet_Ici
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality x.F
  intro n
  let X := fittedProjection d V A
  filter_upwards [x.F.particles S hS n (X v), fittedProjection_wave_region d V A n v] with k hs hk
  change x.F.wave n (x.F.charge.P S (X v)) k = x.F.wave n (X v) k
  rw [hs, hk]
  by_cases h : k ∈ fittedRegion d V A n
  · have hE := fittedRegion_energy_ge d V A h
    change M.B ≤ (freeTotal c.hbar k).1 / c.mass at hE
    have hS' : freeTotal c.hbar k ∈ S := by
      change c.mass * M.B ≤ (freeTotal c.hbar k).1
      simpa only [mul_comm c.mass] using (le_div_iff₀ (upperMass_pos c)).mp hE
    simp only [ite_eq_left hS']
  · simp only [ite_eq_right h, ite_self]

/-- All free cells sum strongly to the identity on the fitted carrier. -/
theorem fittedProjection_freeCell_hasSum (v : x.H.E) :
    HasSum (fun j => (fittedProjection d V A * cellProjection x M j) v)
      (fittedProjection d V A v) := by
  have h := x.F.energy.add (cellEvent c M) (cellEvent_measurable c M)
    (cellEvent_pairwiseDisjoint c M) v
  rw [iUnion_cellEvent] at h
  have hs := h.mapL (fittedProjection d V A)
  change HasSum (fun j => (fittedProjection d V A * cellProjection x M j) v)
    ((fittedProjection d V A * x.F.energy.P (Ici (c.mass * M.B))) v) at hs
  rwa [(fittedProjection_commutes_energy d V A measurableSet_Ici).eq,
    fittedProjection_above_mesh d V A] at hs

end QG.Scalar.Scattering
