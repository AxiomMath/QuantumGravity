import QG.Scalar.Integration.Experiments.RegisteredMeasuredMounted
import QG.Scalar.Fields.Newton.Activation.HighSignedRate

/-! Pay the high signed jet and both inverse colour prices on the
measured field. The late tests are imposed on its own collision cube
and splitting indices, before either delay or clock choice. -/

noncomputable section

namespace QG.Scalar.Integration.Marked

open Filter Set
open ScalarModel Fields QG.Scalar.Laboratory Scattering RegisteredContinuation
open Canonical.RadialDelay (Windows)
open private measured_field_mounted_with from QG.Scalar.Integration.Experiments.RegisteredMeasuredMounted

universe u

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- Price after choosing both the physical shell scale and the bits.
The last argument of highStageRate can use the actual calibration table. -/
def measuredRate (c : Constants) (C : ℝ) (widths : ℕ → ℝ)
    (price : ℕ → ℕ → ℝ) (a : ℝ) (bits : ℕ → ℕ) : ℕ → ℝ :=
  highStageRate (highSignedRate c C widths a bits (newtonSignedRate c C widths a bits)) price

/-- Keep every transition and the original floor when passing to the
physical high estimate and the separate terminal Newton comparison. -/
theorem measured_windows {c : Constants} {C a : ℝ} {widths cost : ℕ → ℝ}
    {price : ℕ → ℕ → ℝ} {bits : ℕ → ℕ} {W : Windows} {power : ℕ} {E : ScheduleInputs}
    (paid : WindowTests E (newtonWindowCost cost (measuredRate c C widths price a bits)) W power) :
    WindowTests E (newtonWindowCost cost
      (highSignedRate c C widths a bits (newtonSignedRate c C widths a bits))) W power ∧
    WindowTests E (newtonWindowCost cost (newtonSignedRate c C widths a bits)) W power := by
  let old := newtonSignedRate c C widths a bits
  let rate := highSignedRate c C widths a bits old
  have signed := high_stage_windows (old := rate) (price := price) paid (fun _ => le_abs_self _)
  exact ⟨signed, high_stage_windows (price := highRawCost c a bits widths) signed
    (fun j => high_signed_rate_raw (c := c) (C₀ := C) (le_abs_self (rate j)))⟩

/-- One mounted bank on the weighted kick chart shared by both
registrations. Supply the late splitting tests of the Einstein and
radiation calculations and the inverse colour costs for ℓ. -/
abbrev measured_field_priced (c : Constants) {r₀ limit horizon : ℝ}
    (hr₀ : 0 < r₀) (hlimit : 0 < limit) (hhorizon : 0 < horizon)
    (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1) (hcap : 0 < cap)
    (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hC : 0 < C)
    (aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : ScheduleInputs) (widths cost : ℕ → ℝ)
    (hL : Tendsto widths atTop atTop) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : δ ∈ Ioo 0 1)
    (fast layer : ℕ) (hl : 0 < layer) (highFloor floor : ℝ)
    (price : ℕ → ℕ → ℝ)
    (test : ∀ {n}, WickVertexCubeFamily n → ℕ → ℕ → Prop)
    (ready : ∀ {n} (cube : WickVertexCubeFamily n),
      ∀ᶠ visible in atTop, ∀ᶠ j₀ in atTop, test cube visible j₀) :=
  measured_field_mounted_with.{u} c hr₀ hlimit hhorizon T₀ cap hT₀ hcap budget hb μ contact g C hμ hg hC
    aCap massFloor ha hm tariff E widths cost hL ℓ hℓ hε hη hδ fast layer hl highFloor floor
    false (measuredRate c C widths price) (fun h => (measured_windows h).2)
    (fun cube visible j₀ _ _ => test cube visible j₀)
    (fun cube => (ready cube).mono fun _ hv => hv.mono fun _ hj _ _ _ =>
      ⟨r₀, hr₀, fun _ _ => hj⟩)
    And And.intro (fun _ available => available) (fun _ available => available)

private abbrev measured_field_at_scale_with (afterTrial : Bool) (c : Constants) {r₀ limit horizon : ℝ}
    (hr₀ : 0 < r₀) (hlimit : 0 < limit) (hhorizon : 0 < horizon)
    (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1) (hcap : 0 < cap)
    (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hC : 0 < C)
    (aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : ScheduleInputs) (widths cost : ℕ → ℝ)
    (hL : Tendsto widths atTop atTop) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : δ ∈ Ioo 0 1)
    (fast layer : ℕ) (hl : 0 < layer) (highFloor floor : ℝ)
    (price : ℕ → ℕ → ℝ) (margin : ℝ → ℝ)
    (hmargin : ∀ a > 0, a ≤ aCap → 0 < margin a)
    (test : ∀ {n}, WickVertexCubeFamily n → ℕ → ℕ → Prop)
    (ready : ∀ {n} (cube : WickVertexCubeFamily n),
      ∀ᶠ visible in atTop, ∀ᶠ j₀ in atTop, test cube visible j₀) :=
  measured_field_mounted_with.{u} c hr₀ hlimit hhorizon T₀ cap hT₀ hcap budget hb μ contact g C hμ hg hC
    aCap massFloor ha hm tariff E widths cost hL ℓ hℓ hε hη hδ fast layer hl highFloor floor
    afterTrial (measuredRate c C widths price) (fun h => (measured_windows h).2)
    (fun cube visible j₀ a radius => test cube visible j₀ ∧ radius ≤ margin a)
    (fun cube => (ready cube).mono fun _ hv => hv.mono fun _ hj a ha hc =>
      ⟨margin a, hmargin a ha hc, fun _ hr => ⟨hj, hr⟩⟩)
    And And.intro And And.intro

/-- The extra radius may depend on the selected shell scale. For all
delay pairs the same weighted entrance has that margin. The mounted
bank meets the installation deadlines at the very floor used to
choose the clock and the table. -/
abbrev measured_field_at_scale (c : Constants) {r₀ limit horizon : ℝ}
    (hr₀ : 0 < r₀) (hlimit : 0 < limit) (hhorizon : 0 < horizon)
    (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1) (hcap : 0 < cap)
    (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hC : 0 < C)
    (aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : ScheduleInputs) (widths cost : ℕ → ℝ)
    (hL : Tendsto widths atTop atTop) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : δ ∈ Ioo 0 1)
    (fast layer : ℕ) (hl : 0 < layer) (highFloor floor : ℝ)
    (price : ℕ → ℕ → ℝ) (margin : ℝ → ℝ)
    (hmargin : ∀ a > 0, a ≤ aCap → 0 < margin a)
    (test : ∀ {n}, WickVertexCubeFamily n → ℕ → ℕ → Prop)
    (ready : ∀ {n} (cube : WickVertexCubeFamily n),
      ∀ᶠ visible in atTop, ∀ᶠ j₀ in atTop, test cube visible j₀) :=
  measured_field_at_scale_with.{u} false c hr₀ hlimit hhorizon T₀ cap hT₀ hcap budget hb
    μ contact g C hμ hg hC aCap massFloor ha hm tariff E widths cost hL ℓ hℓ hε hη hδ fast layer
    hl highFloor floor price margin hmargin test ready

end QG.Scalar.Integration.Marked
