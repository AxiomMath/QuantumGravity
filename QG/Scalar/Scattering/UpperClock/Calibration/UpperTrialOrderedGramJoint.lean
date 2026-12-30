import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellFreeEnds
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSoftSymmetry
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialJointSpectrum

/-! The exact guarded ordered rows supply the bounded joint trial
resolution, including the free four-particle cells and reserve. -/

noncomputable section
open Filter Set MeasureTheory QG.Recognition
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private trialOrderedExterior from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramShell

variable {c : Constants} (x : Realized c) {M : UpperMesh} (d : Design c M)
  {a : ℝ} {m : ℕ} (A : Data x d.windows a m)

theorem trialOrderedGramShell_charge (i : ℕ) {ζ : ℝ → ℝ} (hζ : Measurable ζ)
    {T : Op x.H} {V : Set Space3} (hV : MeasurableSet V)
    (hT : Commute T (x.F.charge.P (Prod.snd ⁻¹' V))) :
    Commute (trialOrderedGramShell x hζ d A i T) (x.F.charge.P (Prod.snd ⁻¹' V)) := by
  have hB : MeasurableSet ((Prod.snd : Four → Space3) ⁻¹' V) := measurable_snd hV
  have hL : Commute (trialOrderedExterior x hζ d A i) (x.F.charge.P (Prod.snd ⁻¹' V)) :=
    (trialSoftMultiplier_charge x d A.profiles A.a_pos A.carrierStart i hB).mul_left
      (trialOrderedStrongGuard_charge x a (scale i) hζ _ hB)
  exact ((hL.mul_left hT).mul_left hL).smul_left (scale i)

variable {C₀ b₀ ε : ℝ}
  (b L : ℕ → ℝ) (ps : ℕ → List TrialRealTaylorTerm) {J : ℕ} (hJ : 3 ≤ J)
  (hb : ∀ j ≥ J, 0 < b j) (hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18) (hL : ∀ j ≥ J, 0 < L j)
  (S : ∀ j : {j : ℕ // J ≤ j},
    TrialOrderedGramStageData x A.profiles A.a_pos C₀ b₀ ε (hJ.trans j.property)
      (hb j j.property) (hbj j j.property) (hL j j.property) (ps j))
  (hpay : ∀ i ≥ m, ∃ hj : J ≤ d.windows.stage (scale i),
    (S ⟨d.windows.stage (scale i), hj⟩).onset ≤ scale i)

/-- The selected ordered graph has both full free-end limits. Its
bounded joint trial realizes the same physical spatial projections
and the original free reserve decisions. -/
theorem exists_trialOrderedGramJointSpectrum {ϑ : Canonical.LogMass.Cutoff}
    (V : Canonical.CellReserve.Data x M ϑ) {high : ℝ} (hhigh : 0 < high) (s : ℝ)
    (ζ : ℕ → ℝ → ℝ) (hζ : ∀ i, Measurable (ζ i))
    (hε : 0 ≤ ε) (hsmall : 24*ε/c.mass < 1) :
    let C := fun i => if m ≤ i then trialOrderedGramShell x (hζ i) d A i
      (trialOrderedGramDyadic x d A b L ps hJ hb hbj hL S hpay i) else 0
    ∃ (D : TrialShellBounds x.F.energy C (c.mass*a) (24*ε/c.mass)) (E : Spectral x.H Four),
      IsSelfAdjoint D.operator ∧
      (∀ (out : Bool) (v w : x.H.E), Graph x.F.energy.operator v w →
        Tendsto (fun t => ∑' i, C i (x.F.free t v)) (times out) (𝓝 0)) ∧
      (∀ B : Set Space3, MeasurableSet B →
        E.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B)) ∧
      (∀ U : Set ℝ, MeasurableSet U → E.P (Prod.fst ⁻¹' U) * A.active =
        (boundedShellTrialResolution x D hhigh s).P U * A.active) ∧
      (∀ j, Canonical.UpperClock.fittedCell E M j * x.F.number.P {(4 : ℝ)} =
        cellProjection x M j * x.F.number.P {(4 : ℝ)}) ∧
      (∀ j, Canonical.UpperClock.fittedCell E M j * V.R4 j = V.R4 j) := by
  obtain ⟨D, hD, hrows, _⟩ := trialOrderedGramDyadic_graph x d A b L ps hJ hb hbj hL S hpay
    ζ hζ hε hsmall
  have hSpatial (i : ℕ) (B : Set Space3) (hB : MeasurableSet B) :
      Commute (if m ≤ i then trialOrderedGramShell x (hζ i) d A i
        (trialOrderedGramDyadic x d A b L ps hJ hb hbj hL S hpay i) else 0)
        (x.F.charge.P (Prod.snd ⁻¹' B)) := by
    split_ifs with hi
    · exact trialOrderedGramShell_charge x d A i (hζ i) hB
        ((trialOrderedGramDyadic_spec x d A b L ps hJ hb hbj hL S hpay i hi).2.2.1 B hB)
    · exact Commute.zero_left _
  obtain ⟨E, hE⟩ := exists_shellTrialJointSpectrum_fourReserve x A V D hhigh s
    (fun i => (hrows i).2.1) hSpatial
  exact ⟨D, E, hD, fun out _ _ h => D.interaction_freeEnds x
    (fun i => (hrows i).2.2.1) out h, hE⟩

end QG.Scalar.Scattering
