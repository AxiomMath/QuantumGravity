import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsRows
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionReachTail
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicGraphStage

/-! Bounds on the shell parameters at the physical reached dyads. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open private outerDyadicBoundary_succ outerDyadicBoundary_pos
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDyadicSlabs
open private raw_late hidden_late from QG.Scalar.Fields.Newton.Profiles.NewtonColourFamily
open private radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

/-- Reaching the original slab or boundary window bounds every energy in
the tested interval by a factor two of the encountered physical scale. -/
theorem shell_subtraction_reached_interval_bounds {B a b : ℝ} (hB : 0 < B) (ha : B < a)
    {I : Set ℝ} (hI : ShellSubtractionReachedInterval B a b I) :
    MeasurableSet I ∧ I ⊆ Icc (a/2) (2*b) := by
  rcases hI with ⟨j, rfl, e, hE, he⟩ | ⟨j, ⟨e, hE, he⟩, hI⟩
  · cases j with
    | zero =>
      exact False.elim (ha.not_ge (he.1.trans hE.le))
    | succ j =>
      refine ⟨measurableSet_Ico, fun z hz => ?_⟩
      have hLo := outerDyadicBoundary_pos hB j
      change rareReturn_outerDyadicBoundary B j ≤ e ∧
        e < rareReturn_outerDyadicBoundary B (j+1) at hE
      change rareReturn_outerDyadicBoundary B j ≤ z ∧
        z < rareReturn_outerDyadicBoundary B (j+1) at hz
      rw [outerDyadicBoundary_succ] at hE hz
      exact ⟨by linarith only [hE.2, hz.1, he.1], by linarith only [hz.2, hE.1, he.2]⟩
  · have hLo := outerDyadicBoundary_pos hB j
    have hBound : rareReturn_outerDyadicBoundaryWindow B j ⊆ Icc (a/2) (2*b) := by
      intro z hz
      change 4 * rareReturn_outerDyadicBoundary B j / 5 ≤ e ∧
        e ≤ 6 * rareReturn_outerDyadicBoundary B j / 5 at hE
      change 4 * rareReturn_outerDyadicBoundary B j / 5 ≤ z ∧
        z ≤ 6 * rareReturn_outerDyadicBoundary B j / 5 at hz
      exact ⟨by linarith only [hLo, he.1, hE.2, hz.1],
        by linarith only [hLo, he.2, hE.1, hz.2]⟩
    rcases hI with rfl | rfl | rfl
    · exact ⟨measurableSet_Icc,hBound⟩
    · exact ⟨measurableSet_Icc.inter ((rareReturn_outerDyadicSlab_laws hB).1 _),
        fun _ hz => hBound hz.1⟩
    · exact ⟨measurableSet_Icc.inter ((rareReturn_outerDyadicSlab_laws hB).1 _),
        fun _ hz => hBound hz.1⟩

/-- Beyond one dyad floor, both retained shell families satisfy the
uniform annular price and short width at every retained index. -/
theorem shell_subtraction_newton_late_prices
    {c : Constants} {N j₀ : ℕ} {η : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} (Z : Choice c cube 25 η j₀ W₀) :
    ∀ᶠ j : ℕ in atTop, ∀ (hidden sign : Bool) i,
      (if hidden then newtonHiddenKeep Z.window.d sign j i else newtonRawKeep Z.window.d sign j i) →
      let t := r (Z.window.d+i)
      let ℓ := wickVertexDyadicStageLength (Z.window.J i)
      ℓ^122 * Real.sqrt ((Z.window.cap i : ℝ)+1)/t ≤ 1 ∧
        8*(Z.window.C₁/t) ≤ 1 := by
  let w := Z.window
  obtain ⟨jmin, _, hStage⟩ := wickVertexDyadic_graphStage_uniform 122 (show (0:ℝ) < 1 by norm_num)
  have hr : Tendsto (fun n : ℕ => r (w.d+n)) atTop atTop :=
    radialDyad_tendsto.comp ((tendsto_add_atTop_nat w.d).congr
      fun n => Nat.add_comm n w.d)
  have hJt : Tendsto w.J atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (W₀.unbounded.comp hr)).congr fun n => (Z.scheduled.index n).symm
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    ((hJt.eventually_ge_atTop jmin).and (hr.eventually_ge_atTop (max 2 (8*w.C₁))))
  have hKeep : ∀ᶠ j : ℕ in atTop, ∀ (h b : Bool) i,
      (if h then newtonHiddenKeep w.d b j i else newtonRawKeep w.d b j i) → k ≤ i := by
    filter_upwards [hidden_late w.d false k, hidden_late w.d true k,
      raw_late w.d false k, raw_late w.d true k] with j h₁ h₂ h₃ h₄ h b i hi
    cases h <;> cases b
    · exact h₃ i hi
    · exact h₄ i hi
    · exact h₁ i hi
    · exact h₂ i hi
  filter_upwards [hKeep] with j hj hidden sign i hi t ℓ
  obtain ⟨hJi, hradius⟩ := hk i (hj hidden sign i hi)
  have ht : 0 < t := by dsimp [t, r]; positivity
  have hCap : (w.cap i : ℝ) ≤ 2 * t^2 * (w.J i)^(-1/8 : ℝ) := by
    rw [Z.scheduled.cap i, QG.Scalar.Integration.RegisteredSplitting.occupation, Nat.cast_mul,
      Nat.cast_ofNat, mul_assoc]
    have hJ₀ : 0 ≤ w.J i := (by norm_num : (0 : ℝ) ≤ 3).trans (w.stage i).1
    exact mul_le_mul_of_nonneg_left
      (Nat.floor_le (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hJ₀ _))) (by norm_num)
  refine ⟨hStage ((le_max_left _ _).trans hradius) hJi (w.stage i).2 hCap, ?_⟩
  rw [← mul_div_assoc]
  exact (div_le_iff₀ ht).mpr (by simpa only [one_mul] using (le_max_right 2 (8*w.C₁)).trans hradius)

end QG.Scalar.Dynamics.Radiation
