import QG.Scalar.Laboratory.Communication.Controllers.ControllerFlight
import QG.Scalar.Laboratory.Communication.Offers.StageSpares

/-! A stage on the prescribed finite library and completed low plane.
The neutral install argument determines only the pilot and step tables,
which are independent of the subsequent physical stock. -/

noncomputable section
open Filter
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

variable {c : Constants} {x : Realized c} {w : Field x}

/-- Use the stage tolerance for the canonical circle. The rate cutoff,
radius and integrated budget can be chosen after the spare frame.
The centre accuracy comes after all the trajectories. -/
theorem exists_stageController (w : Field x) (a : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b) (k : ℕ) :
    ∃ (H : SparePlan x (linkCount k)) (E : Equipment w 1 (linkCount k))
      (F : Canonical.Spares.Frame E.D H.m), E.a = a ∧ E.B = S ∧ E.b = b ∧
      F.q = H.Q.q ∧ F.p = H.Q.p ∧
      ∀ M > (0 : ℝ), ∀ ρ > (0 : ℝ), ∀ κ > (0 : ℝ), ∀ δ > (0 : ℝ),
      let install : Program → State x.H := fun _ => QG.Scalar.Laboratory.labSpareVacuumReset F
      ∃ P : UnitTable E install F (tolerance k) M ρ κ δ,
        (∀ s, Canonical.Timing.uses (P s).circle (StageParity.drive E.D 1)) ∧
        (∀ s u, Function.Commute ((P s).circle.B u) S.sign) ∧
        ∀ η > (0 : ℝ), ∀ᶠ r : ℕ in atTop, ∀ R > (0 : ℝ),
          Nonempty (UnitController E install F P R η r) := by
  have hn : 4 ≤ linkCount k := by unfold linkCount; omega
  obtain ⟨H⟩ := exists_sparePlan w a S b hx hn
  obtain ⟨E, ha, hS, hb⟩ := Equipment.exists_at w a S b hx hn (by norm_num : (0:ℝ) < 1)
  obtain ⟨F, hq, hp⟩ := H.frame E E.D
  have hid : dilate 1 = id := by
    funext f u i
    simp [dilate]
  rw [hid, Function.id_comp] at hq hp
  refine ⟨H, E, F, ha, hS, hb, hq, hp, ?_⟩
  intro M hM ρ hρ κ hκ δ hδ install
  rw [← hS]
  exact exists_unitController E install F (by unfold tolerance linkCount; positivity) hM hρ hκ hδ

end QG.Scalar.Measurements.Laboratory
