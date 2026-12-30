import QG.Scalar.Integration.SlowRows.RegisteredShellFineTrial

/-! The clipped energy graph on every vector of a registered trial row. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering QG.Spectral Canonical Canonical.RadialDelay
open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_law_support)
open private registeredShellCoarseEdge_pos from QG.Scalar.Integration.SlowRows.RegisteredShellFineTrial

set_option autoImplicit false

private theorem newton_row_clipped_abs_le (q : ℕ → ℝ) (i : ℕ) (p : Four) {m : ℝ}
    (hp : |p.1| ≤ m) :
    |(coarseRowTrialCharge q i p).1| ≤ max m (max |q i - Real.exp (-q i)| |q i.pred|) := by
  have hUnclipped := hp.trans (le_max_left m (max |q i - Real.exp (-q i)| |q i.pred|))
  have hUpper : |q i - Real.exp (-q i)| ≤ max m (max |q i - Real.exp (-q i)| |q i.pred|) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hLower : |q i.pred| ≤ max m (max |q i - Real.exp (-q i)| |q i.pred|) :=
    (le_max_right _ _).trans (le_max_right _ _)
  cases i with
  | zero =>
    change |if q 0 ≤ p.1 then q 0 - Real.exp (-q 0) else p.1| ≤ _
    split_ifs
    · exact hUpper
    · exact hUnclipped
  | succ i =>
    change |if q (i + 1) ≤ p.1 then q (i + 1) - Real.exp (-q (i + 1))
      else if p.1 < q i ∧ ‖p.2‖ < q i then q i else p.1| ≤ _
    split_ifs
    · exact hUpper
    · exact hLower
    · exact hUnclipped

/-- The raw first marginal is supported on the spectrum of the bounded
second trial operator. Clipping either retains the raw energy or replaces
it with a fixed endpoint of the row. -/
theorem newton_row_initial {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    {d : Design c M} {V : CellReserve.Data x M ϑ}
    {r ζ : ℝ} {C : ℕ → Op x.H}
    {A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower}
    {S : TrialShellBounds x.F.energy C r ζ}
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := d) (V := V) A S) (i : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ u : (T.rows.block (some i)).E, ∃ y,
      Graph ((T.rowJoint (some i)).mult
        fun p => ((coarseRowTrialCharge (QG.Scalar.Integration.registeredShellCoarseEdge c V.blocks) i p).1 : ℂ))
        u y ∧ ‖y‖ ≤ K * ‖u‖ := by
  let q := QG.Scalar.Integration.registeredShellCoarseEdge c V.blocks
  let hq := registeredShellCoarseEdge_pos c V.blocks
  let E := T.rowJoint (some i)
  let L := shellSecondTrialRow x S T.rows q hq T.secondCoefficient (some i)
  let hL := shellSecondTrialRow_selfAdjoint x S T.rows q hq T.secondCoefficient (some i)
  let K := max ‖L‖ (max |q i - Real.exp (-q i)| |q i.pred|)
  have hK : 0 ≤ K := (norm_nonneg L).trans (le_max_left _ _)
  refine ⟨K, hK, fun u => ?_⟩
  have hSpectrum : MeasurableSet (spectrum ℝ L)ᶜ :=
    (spectrum.isClosed L).measurableSet.compl
  have hSupport : ∀ᵐ p ∂E.law u, p.1 ∈ spectrum ℝ L := by
    rw [ae_iff]
    change E.law u (Prod.fst ⁻¹' (spectrum ℝ L)ᶜ) = 0
    apply (lawZero E (measurable_fst hSpectrum) u).mpr
    have hCut : E.P (Prod.fst ⁻¹' (spectrum ℝ L)ᶜ) =
        (boundedSpectrum L hL).P (spectrum ℝ L)ᶜ :=
      T.secondEnergy (some i) _ hSpectrum
    rw [hCut]
    exact (lawZero (boundedSpectrum L hL) hSpectrum u).mp
      (boundedSpectrum_law_support L hL u)
  refine graphOfDomination ((freqMeas.comp measurable_fst).comp
    (measurable_coarseRowTrialCharge q i)) bbOne.1 (graphOne E u) hK ?_
  filter_upwards [hSupport] with p hp
  have hOne : ‖(1 : Op (T.rows.block (some i)))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hRaw : |p.1| ≤ ‖L‖ := calc
    _ ≤ ‖L‖ * ‖(1 : Op (T.rows.block (some i)))‖ := by
      simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_mul_of_mem hp
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hOne
  simpa only [Function.comp_apply, freq, Complex.norm_real, Real.norm_eq_abs, Pi.one_apply,
    norm_one, mul_one] using newton_row_clipped_abs_le q i p hRaw

end QG.Scalar.Fields
