import QG.Scalar.Measurements.Laboratory.CellExchange
import QG.Scalar.Integration.Experiments.RegisteredSquareCap

/-! At a sufficiently late start, the laboratory exchange fixes Newton's square cap. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory.ElementaryPlan

open ScalarModel ScalarModel.BH Boson Canonical.RadialDelay Canonical.BindingRanges
open Scattering.RadialRegistration (base)
open QG.Scalar.Binding.BindingPhysicalInsert (embedding)
open private carrier_atTop from QG.Scalar.Laboratory.Controls.HighPackets

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

/-- The source's largest labelled leg and the target's vacancy strip both
exclude the square cap once the start lies above one common floor. -/
theorem eventually_motion_square (c : Constants) (M : UpperMesh) (R : ℝ) (hR : 0 ≤ R) :
    ∀ᶠ N : ℕ in atTop, ∀ {P Q : ℕ → JointPrice} (Y : ElementaryPlan c P Q),
      N ≤ Y.start → ∀ (G : ∀ j, Y.start ≤ j → Bins M j) (v : completedHilbert.E),
        QG.Scalar.Integration.SquareCap (base c) R v → Y.motion G v = v := by
  obtain ⟨N₀, hTail⟩ := eventually_atTop.mp ((Bins.eventually_high M ⌈10 * R⌉₊).and
    (carrier_atTop.eventually_ge_atTop R))
  filter_upwards [eventually_ge_atTop (max 2 N₀)] with N hN
  intro P Q Y hStart G v hCap
  apply exchange_fixes
  rintro _ ⟨a, w, rfl⟩
  have ha : Y.start ≤ a.val.1 := a.property.choose
  have hFrom : max 2 N₀ ≤ a.val.1 := hN.trans (hStart.trans ha)
  have ha₂ : 2 ≤ a.val.1 := (le_max_left _ _).trans hFrom
  obtain ⟨hBins, hCarrier⟩ := hTail _ ((le_max_right _ _).trans hFrom)
  have hSource : ⟪w.val, v⟫_ℂ = 0 := by
    obtain ⟨u, hu⟩ := Y.source_below G a w.property
    have hInner : ⟪Y.cut a.val.1 u, v⟫_ℂ = 0 := by
      apply hCap.inner_leg hR
      intro n
      filter_upwards [projection_supported (Y.tests ha).1 u n] with k hk σ hσ
      obtain ⟨_, _, _, i, hi⟩ := multiplier_window ha₂ (hk σ hσ)
      exact ⟨i, by linarith only [hCarrier, QG.Scalar.Laboratory.one_le_carrier a.val.1, hi]⟩
    exact (congrArg (fun z : completedHilbert.E => ⟪z, v⟫_ℂ) hu).symm.trans hInner
  have hStrip : 10 * R ≤ (Patches.strip M a.val : ℝ) :=
    (Nat.le_ceil (10 * R)).trans (Nat.cast_le.mpr (hBins (G _ ha) _ a.property.choose_spec))
  have hTarget : ⟪embedding (Y.target G a) (Y.source G a) w, v⟫_ℂ = 0 :=
    hCap.vacancy hR (U := stripWindow (Patches.strip M a.val))
      (fun _ he => hStrip.trans he.1) (Y.target_reads G a w)
  erw [inner_sub_left, hSource, hTarget, sub_zero]

end QG.Scalar.Measurements.Laboratory.ElementaryPlan
