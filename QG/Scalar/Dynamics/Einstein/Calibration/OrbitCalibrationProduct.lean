import QG.Scalar.Fields.Newton.Activation.HighJetSandwich

/-! The smooth calibration sandwich with its specified coefficients. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral QG.Scalar.Dynamics.Radiation
open private broad_regular_add from QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadSecondContinuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "EndJ" => Module.End ℂ (movingEnergyCore J)

variable {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    {T U : ℕ → Op completedHilbert} {t u : ℕ → Amp → ℝ}

/-- The two exterior readings retain the ordered first and second
coefficients of the calibration sandwich. -/
theorem orbit_calibration_product {B D W Q : ℕ → ℝ → EndJ}
    (h : HighExpansion c I L y T t B D)
    (g : HighExpansion c I L y U u W Q) (hL : Tendsto L atTop atTop) (hI : IsCompact I) :
    let φ (n : ℕ) (s : ℝ) := t n (toAmp c (y n s))
    let α (n : ℕ) (s : ℝ) := u n (toAmp c (y n s))
    HighExpansion c I L y (fun n => T n * U n * T n) (fun n f => (t n f)^2 * u n f)
      (fun n s => newtonCubicFirst (φ n s) (α n s) (B n s) (W n s))
      (fun n s => newtonCubicSecond (φ n s) (α n s) (B n s) (D n s) (W n s) (Q n s)) := by
  intro φ α
  have hVal := (h.value.square hL).mul g.value hL
  have hNorm := high_op_mul hL h.op g.op
  have hForms := high_sandwich_quadratic hL hI h g
  have hFirst : ∀ᶠ n in atTop, BroadRegular J I 1 (fun s =>
      newtonCubicFirst (φ n s) (α n s) (B n s) (W n s)) := by
    have hTwo : HighScalar I L (fun _ _ => 2) :=
      HighScalar.constant (high_subpower_const (Real.tendsto_log_atTop.comp hL) 2)
    have hB := ((hTwo.mul h.value hL).mul g.value hL).regular hI h.regular
    have hW := (h.value.square hL).regular hI g.regular
    exact (hB.and hW).mono fun _ hn => broad_regular_add hn.1 hn.2
  obtain ⟨P, _, hP, _⟩ := h.expansion 3 le_rfl
  obtain ⟨R, _, hR, _⟩ := g.expansion 3 le_rfl
  have hLead := high_sandwich_order hL (φ := φ) (α := α) (P := P) (U := R)
    (B := B) (D := D) (W := W) (Q := Q) (h.scalar_price hL) (g.scalar_price hL)
    h.first h.second g.first g.second hP hR
  refine ⟨high_op_mul hL hNorm h.op, hVal.bound, hVal.continuous,
    high_sandwich_line hL h g, hFirst, hForms.1, hForms.2, hLead.1, hLead.2.1, ?_⟩
  intro k hk
  obtain ⟨P, hPc, hP, hA⟩ := h.expansion k hk
  obtain ⟨R, hRc, hR, hC⟩ := g.expansion k hk
  have hOrder := high_sandwich_order hL (φ := φ) (α := α) (P := P) (U := R)
    (B := B) (D := D) (W := W) (Q := Q) (h.scalar_price hL) (g.scalar_price hL)
    h.first h.second g.first g.second hP hR
  have hPR := hA.mul hC hL h.op (g.centered hL hR).2
  refine ⟨fun n s => P n s * R n s * P n s, ?_, hOrder.2.2,
    hPR.mul hA hL hNorm (h.centered hL hP).2⟩
  filter_upwards [hPc, hRc] with n hp hr
  obtain ⟨m, hm⟩ := hp
  obtain ⟨l, hl⟩ := hr
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  exact ⟨_, high_regular_mul hJ (high_regular_mul hJ hm hl) hm⟩

/-- The chosen sandwich polynomial has the sum of the three losses
and the same order-three remainder after the explicit second coefficient. -/
theorem orbit_calibration_product_polynomial {B D W Q : ℕ → ℝ → EndJ}
    (h : HighExpansion c I L y T t B D)
    (g : HighExpansion c I L y U u W Q) (hL : Tendsto L atTop atTop)
    {k m : ℕ} {P R : ℕ → ℝ → EndJ}
    (hPc : ∀ᶠ n in atTop, BroadRegular J I k (P n))
    (hRc : ∀ᶠ n in atTop, BroadRegular J I m (R n))
    (hP : HighOrder c I L 3 (fun n s =>
      let e : ℂ := ((L n)⁻¹ : ℝ)
      P n s - ((t n (toAmp c (y n s)) : ℂ) • 1 + e • B n s + e^2 • D n s)))
    (hR : HighOrder c I L 3 (fun n s =>
      let e : ℂ := ((L n)⁻¹ : ℝ)
      R n s - ((u n (toAmp c (y n s)) : ℂ) • 1 + e • W n s + e^2 • Q n s))) :
    (∀ᶠ n in atTop, BroadRegular J I (k+m+k) (fun s => P n s * R n s * P n s)) ∧
    HighOrder c I L 3 (fun n s =>
      let e : ℂ := ((L n)⁻¹ : ℝ)
      let φ := t n (toAmp c (y n s))
      let α := u n (toAmp c (y n s))
      P n s * R n s * P n s - (((φ^2 * α : ℝ) : ℂ) • 1 +
        e • newtonCubicFirst φ α (B n s) (W n s) +
        e^2 • newtonCubicSecond φ α (B n s) (D n s) (W n s) (Q n s))) := by
  have hOrder := high_sandwich_order hL
    (φ := fun n s => t n (toAmp c (y n s))) (α := fun n s => u n (toAmp c (y n s)))
    (P := P) (U := R) (B := B) (D := D) (W := W) (Q := Q)
    (h.scalar_price hL) (g.scalar_price hL)
    h.first h.second g.first g.second hP hR
  refine ⟨?_, hOrder.2.2⟩
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  filter_upwards [hPc, hRc] with n hp hr
  exact high_regular_mul hJ (high_regular_mul hJ hp hr) hp

end QG.Scalar.Dynamics.Einstein
