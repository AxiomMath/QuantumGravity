import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcInstalled
import QG.Scalar.Dynamics.Einstein.Opening.OpeningTransitionRows

/-! Apply the physical tests to the signed colour, with the stage
allowance at the smallest of the comparable dyads. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open QG.Geometry (freeEnergy)
open Canonical.RadialDelay (Bump)
open QG.Scalar.Integration.RegisteredNearby (nearTest nearTest_position)
open QG.Scalar.Laboratory (NewtonRaySpectators NewtonColourRawForm NewtonLocalRotation NewtonLocalGroup)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a) {i : Bool}
    {L b : ℕ → ℝ} {j : ℕ → ℕ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Auto" => Unitary completedHilbert completedHilbert
local notation "frame" => pulseLabFrame (base c) completedSectors

variable {s : Schedule} {near : ℕ → Op completedHilbert}
    {first : ℕ} {T : Bool → ℕ → Op completedHilbert} {V X : Auto} {B J : ℝ}

local notation "stage" => (fun k => W.stage (r k))

/-- One distance floor, chosen before installation, gives the raw
and physical estimates for either colour. -/
theorem opening_global_arc {F : Bool → NewtonLocalGroup c} (hF : NewtonLocalRotation Z F)
    (g : Bump) (s : Schedule)
    (hSchedule : ∀ k ≥ s.floor, s.χ k = fun t => normalizedScheduleGate (t / r k))
    (acts : ∀ i l, visible ≤ l → ∀ n, ActsOnHidden c (outerHiddenBand_measurable c l) n (Y.K i n l))
    (spectators : ∀ i, NewtonRaySpectators c visible (Y.K i))
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) :
    ∃ space₀ : ℕ → ℝ, ∀ space ≥ space₀, ∀ {first : ℕ} {B : ℝ}
      {T : Bool → ℕ → Op completedHilbert} {V : Auto},
      FromRows c s visible first stage Y.K (Y.A true) (nearTest c g space) T 1 B V →
      0 < B → (∀ i, Raw c visible first stage (Y.K i) (Y.A true i) 1) →
      (∀ i, ∀ᶠ d : ℝ in atTop,
        NewtonColourRawForm c s visible first stage (Y.K i) (Y.A true i) (nearTest c g space) d) →
      ∀ {m : ℕ} (z : Fin m → Label) {L b : ℕ → ℝ} {u : ℕ → Label} {j : ℕ → ℕ},
        Tendsto L atTop atTop → ∀ hp : ∀ n, 0 < L n, Tendsto b atTop (𝓝 0) →
        (∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n) →
        ∀ ρ > (0:ℝ), (∀ n, openingRadius W ρ (L n) < b n) →
        (∀ᶠ n in atTop, 1 ≤ (W.stage (L n*(b n)^2/(16*c.mass)):ℝ)^(23/32:ℝ)*(b n)^2) →
        ((∀ᶠ n in atTop, 1 ≤ (W.stage (L n*(b n)^2/(16*c.mass)):ℝ)^(5/8:ℝ)*(b n)^2) ∨
          (∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5):ℝ)^(-(5/8:ℝ)))) →
        (∀ᶠ n in atTop, L n*(b n)^2/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*(L n*(b n)^2)) →
        ∀ {i : Bool} {x : ℕ → Amp} {f : ℕ → ℝ → Amp},
        OpeningArc C Z.window δ a j i L x f → MiddleInput b x → OpeningIntervals c L x →
        OpeningRotation (lateShear c) hp b u (fun n => toEnergy c (x n)) →
        ∀ {X : Auto}, Installed c s visible first stage (Y.K i)
          (nearTest c g space) (T i) (2*1) B X →
        ∀ v, JointColumn Jc L v → ∃ w, JointColumn Jc L w ∧ ∀ᶠ n in atTop,
          let start : completedHilbert.E := frame (L n) (L n • x n) (v n)
          let last : completedHilbert.E := frame (L n) (L n • f n 1) (w n)
          ‖X start - last‖ ≤ 4 * L n^(-15/16:ℝ) ∧
          ‖(broadRawGroup Y true i (j n)).flow (-1/c.hbar) start - last‖ ≤
            3 * L n^(-15/16:ℝ) := by
  obtain ⟨space₀,test⟩ := opening_arc_position Y g s hSchedule acts hPay hδ ha
  refine ⟨space₀,?_⟩
  intro space hSpace first B T V installed hB raw forms m z L b u j hL hp hb hu ρ hρ hr hs regimes hm
    i x f h hx hi rotation X colour v hv
  obtain ⟨J,hJ,hBand⟩ := h.band hx rotation z hL hb hu hρ hr hs
  obtain ⟨hd,scale⟩ := opening_meeting_scale W hL hb hρ hr
  have hj := (broad_meeting_radii hL hd one_pos
    (scale.mono fun _ hn => hn.2.trans_eq (one_mul _).symm) hm).1
  have floor := opening_large_floor c hL hp hb hρ hr hs
  refine h.installed Y installed (nearTest_position c g space first) hB colour (forms i)
    spectators raw hPay hL hj hδ ha hx hi hb
    (floor.mono fun _ h => ⟨h.2.2.1,h.2.2.2.1⟩) hm hJ hBand
    (fun q hq => test space hSpace z hL hp hb hu ρ hρ hr hs hm h hx hi rotation q hq
      (hBand q hq)) ?_ hv
  intro q hq z' hz'
  rcases regimes with high | small
  · have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
    filter_upwards [high] with n hHigh
    left
    rw [mul_div_cancel_left₀ _ (hp n).ne']
    have hd := mul_nonneg (hp n).le (sq_nonneg (b n))
    have hInc := W.increasing (div_le_div_of_nonneg_left hd
      (by positivity : 0 < 8*c.mass) (by linarith : 8*c.mass ≤ 16*c.mass))
    exact hHigh.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hInc) (by norm_num)) (sq_nonneg _))
  · have hCut := (hz'.opening_band (completedSectors.joint_nonnegative c.quantum zero_le_one) hL).1
    have hRows := h.transition_rows Y hF hPay hδ ha s hSchedule hL hp hb hρ hr hx hi small hm
      hq (hBand q hq) hCut
    exact hRows.mono fun _ hn => Or.inr hn

end QG.Scalar.Dynamics.Einstein
