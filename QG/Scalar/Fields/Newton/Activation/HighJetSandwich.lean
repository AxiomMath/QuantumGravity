import QG.Scalar.Fields.Newton.Activation.HighJetBasic
import QG.Scalar.Fields.Newton.Activation.HighChainLine
import QG.Scalar.Fields.Newton.Activation.HighSandwichOrder

/-! The ordered product P U P with its symmetric quadratic generator. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open private broad_regular_add from QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadSecondContinuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core
variable {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    {T U : ℕ → Op completedHilbert} {t u : ℕ → Amp → ℝ}
    {B D W Q : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}

/-- The two copies of the exterior are identical. In the quadratic
coefficient this retains the two distinct orders of the cross term. -/
theorem HighJet.sandwich (h : HighJet c I L y T t) (g : HighJet c I L y U u)
    (hL : Tendsto L atTop atTop) (hI : IsCompact I) :
    HighJet c I L y (fun n => T n * U n * T n) (fun n f => (t n f)^2 * u n f) := by
  obtain ⟨B,D,hVar,hSecond,h⟩ := h
  obtain ⟨W,Q,gVar,gSecond,g⟩ := g
  let φ (n : ℕ) (s : ℝ) := t n (toAmp c (y n s))
  let α (n : ℕ) (s : ℝ) := u n (toAmp c (y n s))
  have hVal := (h.value.square hL).mul g.value hL
  have hNorm := high_op_mul hL h.op g.op
  have hForms := high_sandwich_quadratic hL hI h g
  have hFirst : ∀ᶠ n in atTop, BroadRegular J I 1 (fun s =>
      newtonCubicFirst (φ n s) (α n s) (B n s) (W n s)) := by
    have hTwo : HighScalar I L (fun _ _ => 2) :=
      HighScalar.constant (high_subpower_const (Real.tendsto_log_atTop.comp hL) 2)
    have hB := (((hTwo.mul h.value hL).mul g.value hL).regular hI h.regular)
    have hW := (h.value.square hL).regular hI g.regular
    exact (hB.and hW).mono fun _ hn => broad_regular_add hn.1 hn.2
  obtain ⟨P,_,hP,_⟩ := h.expansion 3 le_rfl
  obtain ⟨R,_,hR,_⟩ := g.expansion 3 le_rfl
  have hLead := high_sandwich_order hL (h.scalar_price hL) (g.scalar_price hL)
    h.first h.second g.first g.second hP hR
  refine ⟨fun n s => newtonCubicFirst (φ n s) (α n s) (B n s) (W n s),
    fun n s => newtonCubicSecond (φ n s) (α n s) (B n s) (D n s) (W n s) (Q n s),
    ?_,?_,high_op_mul hL hNorm h.op,hVal.bound,hVal.continuous,
    high_sandwich_line hL h g,hFirst,hForms.1,hForms.2,hLead.1,hLead.2.1,?_⟩
  · filter_upwards [hVar,gVar,h.continuous,g.continuous] with n hv gv hφ hα
    exact hv.sandwich gv hφ hα
  · obtain ⟨_,_,hB⟩ := h.line
    obtain ⟨_,_,hW⟩ := g.line
    filter_upwards [hSecond,gSecond,hB,hW] with n hn gn hb hw s hs
    obtain ⟨_,hp,_⟩ := hb s hs
    obtain ⟨_,hq,_⟩ := hw s hs
    exact (hn s hs).sandwich (gn s hs) hp hq
  intro k hk
  obtain ⟨P,hPc,hP,hA⟩ := h.expansion k hk
  obtain ⟨R,hRc,hR,hC⟩ := g.expansion k hk
  have hOrder := high_sandwich_order hL (h.scalar_price hL) (g.scalar_price hL)
    h.first h.second g.first g.second hP hR
  have hPR := hA.mul hC hL h.op (g.centered hL hR).2
  refine ⟨fun n s => P n s * R n s * P n s,?_,hOrder.2.2,
    hPR.mul hA hL hNorm (h.centered hL hP).2⟩
  filter_upwards [hPc,hRc] with n hp hr
  obtain ⟨m,hm⟩ := hp
  obtain ⟨l,hl⟩ := hr
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  exact ⟨_,high_regular_mul hJ (high_regular_mul hJ hm hl) hm⟩

theorem HighJet.square (h : HighJet c I L y T t) (hL : Tendsto L atTop atTop)
    (hI : IsCompact I) :
    HighJet c I L y (fun n => T n * T n) (fun n f => (t n f)^2) := by
  simpa only [mul_one] using h.sandwich (HighJet.one hL) hL hI

end QG.Scalar.Fields
