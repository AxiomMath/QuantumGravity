import QG.Scalar.Scattering.UpperClock.Calibration.ControlledGramStage
import QG.Scalar.Scattering.RegisteredEinsteinTrial

/-! The polynomial ranges and both Wick bounds belong to the same
trial whose two spectral decisions give the fitted resolution. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical Canonical.CellRegion Canonical.RadialDelay
open Canonical.UpperClock (Fit fittedCell)

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {ϑ : LogMass.Cutoff} {V : CellReserve.Data x M ϑ}
    {a C₀ : ℝ} {m : ℕ} {b L : ℕ → ℝ}

def EinsteinStages.controls {W : Windows} {A : CellRegion.Data x W a m}
    (P : EinsteinStages A b L C₀) : Prop :=
  ∀ j, (P.words j).controls

/-- The raw saturation coefficient is fixed before the region, reserve
and localization schedules. Recover it from any registered copy. -/
theorem EinsteinStages.controls.b₀_eq {W : Windows} {A : CellRegion.Data x W a m}
    {P : EinsteinStages A b L C₀} (hP : P.controls) :
    P.b₀ = c.mass ^ 3 / 230400 := by
  rw [(hP ⟨P.first,le_rfl⟩).1.2]
  ring

/-- In particular the Taylor margin can be required at the same small
scale for every controlled fit and its later registrations. -/
theorem exists_trialOrderedTaylorScale (c : Constants) (D : ℝ) :
    ∃ a₀ > (0 : ℝ), ∀ {a : ℝ}, a ∈ Ioc 0 a₀ →
      ∀ {x : Realized c} {W : Windows} {m : ℕ} {A : CellRegion.Data x W a m}
        {b L : ℕ → ℝ} {C₀ : ℝ} (P : EinsteinStages A b L C₀),
        P.controls → D * Real.sqrt a ≤ min 1 P.b₀ := by
  have hm : 0 < c.mass := planck_pos c
  have hlim : Continuous (fun a : ℝ => D * Real.sqrt a) := by fun_prop
  have hzero : D * Real.sqrt 0 < min 1 (c.mass ^ 3 / 230400) := by
    rw [Real.sqrt_zero, mul_zero]
    positivity
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp
    (hlim.continuousAt.eventually (gt_mem_nhds hzero))
  refine ⟨δ/2, half_pos hδ, ?_⟩
  intro a ha x W m A b L C₀ P hP
  rw [hP.b₀_eq]
  refine (hnear ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_pos ha.1]
  exact ha.2.trans_lt (half_lt_self hδ)

def HasControlledEinsteinTrial (b L : ℕ → ℝ) (C₀ : ℝ) {d : Design c M} (F : Fit d V) : Prop :=
  ∃ (P : EinsteinStages F.region b L C₀)
    (G : TrialShellBounds x.F.energy (P.rows d) (c.mass*V.blocks.a) (24*(c.mass/4800)/c.mass))
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := d) (V := V) F.region G),
    F.flat = T.joint ∧ P.controls

theorem HasControlledEinsteinTrial.trial {d : Design c M} {F : Fit d V}
    (h : HasControlledEinsteinTrial b L C₀ F) : HasEinsteinTrial b L C₀ F := by
  obtain ⟨P,G,T,hT,_⟩ := h
  exact ⟨P,G,T,hT⟩

open private fittedDelay from QG.Scalar.Scattering.PhysicalRadialFit

theorem HasControlledEinsteinTrial.delay (d : Design c M)
    {F : Fit (physicalDelayDesign c M d.windows) V} (h : HasControlledEinsteinTrial b L C₀ F) :
    HasControlledEinsteinTrial b L C₀ (fittedDelay d F) := by
  obtain ⟨P,G,T,hT,hP⟩ := h
  exact ⟨P,G,⟨T.firstCoefficient,T.secondCoefficient,T.rows,T.joint,T.rowJoint,T.exhausts,
    T.decisions,T.energySupport,T.firstChoice,T.secondBudget,T.secondEnergy,T.rawAtoms,
    T.spatial,T.reducesActive,T.outside,T.activeEvent⟩,hT,hP⟩

end QG.Scalar.Scattering
