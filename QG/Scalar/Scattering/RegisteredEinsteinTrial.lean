import QG.Scalar.Scattering.RegisteredTrialRounding
import QG.Scalar.Scattering.PhysicalRadialFit

/-! Keep both decisions and the actual trial polynomials at the fitted flat
resolution. The delay widths can be selected after the trial. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical Canonical.CellRegion Canonical.RadialDelay
open Canonical.UpperClock (Fit fittedCell)

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {ϑ : LogMass.Cutoff} {V : CellReserve.Data x M ϑ}
    {a C₀ : ℝ} {m : ℕ} {b L : ℕ → ℝ}

/-- Stage words at the fixed localization widths and slow reserve index.
Every active radius pays both the physical onset and the polynomial cut. -/
structure EinsteinStages {W : Windows} (A : CellRegion.Data x W a m)
    (b L : ℕ → ℝ) (C₀ : ℝ) where
  profiles : A.profiles = trialProfiles
  b₀ : ℝ
  positive : 0 < b₀
  first : ℕ
  start : 3 ≤ first
  lower : ∀ j ≥ first, 0 < b j
  upper : ∀ j ≥ first, b j ≤ (j : ℝ)^18
  widths : ∀ j ≥ first, 0 < L j
  words : ∀ j : {j : ℕ // first ≤ j},
    TrialOrderedGramStageData x A.profiles A.a_pos C₀ b₀ (c.mass/4800) (start.trans j.property)
      (lower j j.property) (upper j j.property) (widths j j.property) (trialOrderedEinsteinTerms c j)
  paid : ∀ r ≥ scale m, ∃ hj : first ≤ W.stage r,
    let j := ⟨W.stage r,hj⟩
    (words j).onset ≤ r ∧
      trialOrderedGramCutWidth c j 1 (words j).saturation (words j).slack (j.val ^ 4) ≤ r ∧
      Real.exp ((j.val : ℝ)^4) ≤ r

namespace EinsteinStages
variable {W : Windows} {A : CellRegion.Data x W a m}

theorem onset (P : EinsteinStages A b L C₀) (i : ℕ) (hi : m ≤ i) :
    ∃ hj : P.first ≤ W.stage (scale i), (P.words ⟨W.stage (scale i),hj⟩).onset ≤ scale i :=
  (P.paid _ (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi)).imp fun _ h => h.1

theorem count (P : EinsteinStages A b L C₀) (i : ℕ) (hi : m ≤ i) :
    Real.exp ((W.stage (scale i) : ℝ)^4) ≤ scale i := by
  obtain ⟨_,_,_,h⟩ := P.paid _ (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi)
  exact h

theorem small (c : Constants) : 24 * (c.mass / 4800) / c.mass ≤ 1/200 := by
  have := planck_pos c
  field_simp
  norm_num

variable (d : Design c M) {A : CellRegion.Data x d.windows a m}

/-- The ordered Gram word with its actual two exterior factors on each dyad. -/
def rows (P : EinsteinStages A b L C₀) (i : ℕ) : Op x.H :=
  if m ≤ i then trialOrderedGramShell x (trialOrderedExteriorTaper_measurable d.windows i) d A i
    (trialOrderedGramDyadic x d A b L (trialOrderedEinsteinTerms c) P.start P.lower P.upper
      P.widths P.words P.onset i) else 0

theorem support (P : EinsteinStages A b L C₀) (i : ℕ) :
    P.rows d i * A.active = P.rows d i ∧ TrialTransferUp x.F.energy (P.rows d i) 1 := by
  obtain ⟨_,_,h,_⟩ := trialOrderedGramDyadic_graph x d A b L (trialOrderedEinsteinTerms c)
    P.start P.lower P.upper P.widths P.words P.onset (trialOrderedExteriorTaper d.windows)
    (trialOrderedExteriorTaper_measurable d.windows) (div_pos (planck_pos c) (by norm_num)).le
    ((small c).trans_lt (by norm_num))
  exact ⟨(h i).2.1,(h i).2.2.2⟩

theorem spatial (P : EinsteinStages A b L C₀) (i : ℕ) (B : Set Space3) (hB : MeasurableSet B) :
    Commute (P.rows d i) (x.F.charge.P (Prod.snd ⁻¹' B)) := by
  unfold rows
  split_ifs with hi
  · exact trialOrderedGramShell_charge x d A i (trialOrderedExteriorTaper_measurable d.windows i)
      hB ((trialOrderedGramDyadic_spec x d A b L (trialOrderedEinsteinTerms c)
        P.start P.lower P.upper P.widths P.words P.onset i hi).2.2.1 B hB)
  · exact Commute.zero_left _

end EinsteinStages

/-- Identify the installed flat with the two roundings of these ordered rows. -/
def HasEinsteinTrial (b L : ℕ → ℝ) (C₀ : ℝ) {d : Design c M} (F : Fit d V) : Prop :=
  ∃ (P : EinsteinStages F.region b L C₀)
    (G : TrialShellBounds x.F.energy (P.rows d) (c.mass*V.blocks.a) (24*(c.mass/4800)/c.mass))
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := d) (V := V) F.region G), F.flat = T.joint

open private fittedDelay from QG.Scalar.Scattering.PhysicalRadialFit

theorem HasEinsteinTrial.delay (d : Design c M)
    {F : Fit (physicalDelayDesign c M d.windows) V} (h : HasEinsteinTrial b L C₀ F) :
    HasEinsteinTrial b L C₀ (fittedDelay d F) := by
  obtain ⟨P,G,T,hT⟩ := h
  exact ⟨P,G,⟨T.firstCoefficient,T.secondCoefficient,T.rows,T.joint,T.rowJoint,T.exhausts,
    T.decisions,T.energySupport,T.firstChoice,T.secondBudget,T.secondEnergy,T.rawAtoms,
    T.spatial,T.reducesActive,T.outside,T.activeEvent⟩,hT⟩

end QG.Scalar.Scattering
