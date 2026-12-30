import QG.Scalar.Fields.Newton.Evolution.HighIncidentMargin
import QG.Scalar.Fields.Newton.Evolution.HighLiveJet
import QG.Scalar.Fields.Newton.Evolution.HighLiveRadial

/-! The registered radial graph at the separated incident centre. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering Canonical.CellRegion
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
open QG.Scalar.Laboratory (newtonSignedValue)
open Canonical
open Scattering.RadialRegistration (before)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (hW : TrialOnsets S.design.windows) (ha : S.blocks.a ≤ 1)
    (hslow : ∀ᶠ j in atTop, bits j ≤ j)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    {σ : Comparison completedHilbert} {pack : Packets (before c σ)} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F) (hFlat : R₀.upper.fit.flat = S.fit.flat)
variable {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0)) (hx : BroadEntry c L b x)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hDefect : ∀ᶠ n in atTop, let y := toEnergy c (x n)
      xNorm 0 y^2/100000 ≤ xNorm 0 y^2 - ‖flux y‖)

include windows hRate hW ha hslow R₀ hFlat hL hb hx hFloor hLive hDefect

/-- On the separated part of the moving high branch the actual radial
graph reduces to the free graph plus the same fixed bank of signed rows.
All choices of the incident radius and precision use this one bank. -/
theorem high_incident_radial {R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}
    (hv : BroadInputs (base c) L R D v) (k : ℕ) :
    ∀ᶠ n in atTop,
      let u : (before c σ).H.E :=
        pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
      let rows : completedHilbert.E :=
        ∑ i ∈ B n, (trial.stages.rows S.design i : Op completedHilbert) u
      ∃ (w : completedHilbert.E) (z : (before c σ).H.E), Graph (base c).F.energy.operator u w ∧
        Graph (before c σ).F.energy.operator (F.radial u) z ∧
        ‖z - F.radial (w + rows)‖ ≤ (L n^k)⁻¹*D n := by
  obtain ⟨U,Q,hJet⟩ := high_live_incident S trial windows hRate hW hL hb hx hFloor hLive
    (isCompact_singleton (x := (0:ℝ))) (singleton_nonempty _)
  obtain ⟨hLabels,hIntervals⟩ := hx.labels hL hb R₀.d.windows
  refine high_live_radial S trial R₀ hFlat (d₀ := fun n => L n*xNorm 0 (toEnergy c (x n))^2)
    hJet hL (φ := id) tendsto_id (s := fun _ => 0) (.of_forall fun _ => mem_singleton _)
    ⟨hLabels.smooth,hLabels.bounded,hLabels.size⟩ hIntervals ?_ (high_incident_margin S trial hW ha hslow hL hb hx hFloor hLive hDefect) hv k
  filter_upwards [hFloor,hLive,hL.eventually_gt_atTop 0] with n hn hl hp
  let d := L n*xNorm 0 (toEnergy c (x n))^2
  have hd : 0 < d := (Real.rpow_pos_of_pos hp _).trans_le hn.2
  refine ⟨(div_le_self (Real.rpow_nonneg hp.le _) (by norm_num : (1:ℝ) ≤ 4)).trans hn.2,hd,?_,hl⟩
  exact (show d ∈ Icc (31/32*d) (33/32*d) from ⟨by linarith,by linarith⟩)

end QG.Scalar.Fields
