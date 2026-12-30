import QG.Scalar.Dynamics.Einstein.Opening.OpeningFamily
import QG.Scalar.Dynamics.Einstein.Opening.ShrinkingCompact
import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedCentre
import QG.Scalar.Dynamics.Einstein.MarkedWords.CutKick

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Geometry (freeEnergy)
open private compactDataBound from QG.Scalar.Dynamics.Einstein.Opening.OpeningFamily
open private kick_toAmp from QG.Scalar.Dynamics.Einstein.MarkedWords.CutKick

set_option autoImplicit false

/-- Shrinking strengths on a normalized finite-plane family give fitted
opening centres with bounded moments at each fixed order. -/
theorem fittedCentre_opening (c : Constants) {n : ℕ} (z : Fin n → Label)
    {L b : ℕ → ℝ} {u : ℕ → Label} (hL : Tendsto L atTop atTop)
    (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ k, u k ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u k) = 1) :
    FittedCentre c L (fun k => energyData c (b k • u k)) := by
  let a (k : ℕ) := b k • u k
  let K := insert (0 : Label) (range a)
  have ha (k : ℕ) : a k ∈ K := mem_insert_of_mem _ (mem_range_self k)
  have hK : IsCompact K := opening_shrinking_compact z b u hb hu
  have hSpan : K ⊆ Submodule.span ℝ (range z) := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | ⟨k, rfl⟩
    · exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (hu k).1
  obtain ⟨Q, hQ⟩ := (hK.image (amplitude_continuous c.quantum)).bddAbove
  refine ⟨fun k => Canonical.CarrierLabels.smoothLabels c (a k), fun k => ?_, fun j => ?_⟩
  · change Amplitude (toAmp c (energyData c (a k)))
    rw [kick_toAmp]
    exact amplitude_valid c.quantum _
  · obtain ⟨B, _, hB⟩ := compactDataBound (c := c) z K hK hSpan j
    intro ε hε
    filter_upwards [((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop (Q + B)] with k hk
    change |normAmp (toAmp c (energyData c (a k))) + xNorm j (energyData c (a k))| ≤ _
    have hSum : 0 ≤ normAmp (amplitude c.hbar (a k)) + xNorm j (energyData c (a k)) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [kick_toAmp, abs_of_nonneg hSum, zero_add]
    exact (add_le_add (hQ (mem_image_of_mem _ (ha k))) (hB _ (ha k)).1).trans hk

/-- Restrict a jointly controlled column to any decidable set of indices. -/
theorem JointColumn.restrict_ite {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}
    {v : ℕ → H.E} (hv : JointColumn E L v) (P : ℕ → Prop) [DecidablePred P] :
    JointColumn E L (fun n => if P n then v n else 0) := by
  have hScalar : ∀ᶠ n in atTop, ‖if P n then (1 : ℂ) else 0‖ ≤ 1 :=
    .of_forall fun n => by by_cases hn : P n <;> simp [hn]
  simpa only [ite_smul, one_smul, zero_smul] using hv.smul zero_le_one hScalar

end QG.Scalar.Dynamics.Einstein
