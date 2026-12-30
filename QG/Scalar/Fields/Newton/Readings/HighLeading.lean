import QG.Scalar.Fields.Newton.Activation.HighApproxAlgebra
import QG.Scalar.Fields.Newton.Spin.HighRawOrder

/-! The unscaled cubic residual and the centre subtraction at every precision, in the
laboratory frame of `sp:II:largeball`. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)
open private high_approx_sum_price from QG.Scalar.Fields.Newton.Activation.HighApproxAlgebra

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core
variable {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    {T : ℕ → Op completedHilbert} {t : ℕ → Amp → ℝ}
    {B Q P : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}

/-- The graph bound on the last terms can be used inside a comparison
without any extra norm of the incident column. -/
theorem HighApprox.truncate {k : ℕ} (h : HighApprox c I L y T k P)
    (hL : Tendsto L atTop atTop) (hPQ : HighOrder c I L k (fun n s => P n s - Q n s)) :
    HighApprox c I L y T k Q := by
  intro φ hφ s hs hy R D v hv ξ hξ
  have hTop := hL.comp hφ
  have hHalf := half_pos hξ
  have hDiff := hPQ.inputs hL hφ hs hv hHalf
  filter_upwards [h φ hφ s hs hy R D v hv _ hHalf,hDiff.1,hv.1,
    hTop.eventually_gt_atTop 0,((tendsto_rpow_atTop hHalf).comp hTop).eventually_ge_atTop 2]
    with n hn hd hr hl hTwo
  let V : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors (L (φ n)) (L (φ n) • toAmp c (y (φ n) (s n)))
  have hN := norm_sub_le_norm_sub_add_norm_sub (T (φ n) (V (v n).val)) (V (P (φ n) (s n) (v n)).val)
    (V (Q (φ n) (s n) (v n)).val)
  rw [← map_sub, V.norm_map, ← Submodule.coe_sub, ← LinearMap.sub_apply] at hN
  have hD := (norm_nonneg _).trans hr.2.2
  have hg : 0 ≤ ((L (φ n))⁻¹ * Real.sqrt (R n))^k := by positivity
  exact hN.trans ((add_le_add hn hd.2.2).trans (high_approx_sum_price hl hTwo hg hD))

namespace HighExpansion

theorem scalar_price (h : HighExpansion c I L y T t B Q) (hL : Tendsto L atTop atTop) :
    ∀ ξ > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ I, |t n (toAmp c (y n s))| ≤ (L n)^ξ := by
  obtain ⟨C,hC,hVal⟩ := h.scalar
  intro ξ hξ
  filter_upwards [high_log_price hL hC hξ,hVal] with n hn hv
  exact fun s hs => (hv s hs).trans hn

theorem centered (h : HighExpansion c I L y T t B Q)
    (hL : Tendsto L atTop atTop)
    (hP : HighOrder c I L 3 (fun n s =>
      let e : ℂ := ((L n)⁻¹:ℝ)
      P n s - ((t n (toAmp c (y n s)):ℂ) • 1 + e • B n s + e^2 • Q n s))) :
    HighOrder c I L 1 (fun n s => P n s - (t n (toAmp c (y n s)):ℂ) • 1) ∧
      HighOrder c I L 0 P := by
  have hOne : HighOrder c I L 1 (fun n s => P n s - (t n (toAmp c (y n s)):ℂ) • 1) := by
    have hSum := (hP.lower (by decide : 1 ≤ 3) hL).add
      (h.first.add (h.second.lower (by decide : 1 ≤ 2) hL) hL) hL
    exact hSum.congr (.of_forall fun _ _ _ => by
      dsimp only
      rw [add_assoc, ← sub_sub, sub_add_cancel])
  have hAll := (hOne.lower (Nat.zero_le _) hL).add
    ((HighOrder.one (c := c) hL).smul (h.scalar_price hL) hL) hL
  exact ⟨hOne,hAll.congr (.of_forall fun _ _ _ => sub_add_cancel _ _)⟩

/-- Multiplying the two retained variations by the physical time and
energy scales costs L². All remaining degrees cost L^(-1+ξ) R^(3/2). -/
theorem leading (h : HighExpansion c I L y T t B Q) (hL : Tendsto L atTop atTop)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, s n ∈ I)
    (hy : QG.Scalar.Dynamics.Einstein.OrbitLabels c (L ∘ φ) (fun n => y (φ n) (s n)))
    {R D : ℕ → ℝ} {v : ℕ → Core}
    (hv : BroadInputs (base c) (L ∘ φ) R D (fun n => (v n).val)) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop,
      let l := L (φ n)
      let f := toAmp c (y (φ n) (s n))
      let V : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors l (l • f)
      let e : ℂ := (l⁻¹:ℝ)
      let A := (t (φ n) f:ℂ) • (1 : EndJ) + e • B (φ n) (s n) + e^2 • Q (φ n) (s n)
      l^2 * ‖T (φ n) (V (v n).val) - V (A (v n)).val‖ ≤
        l^(-1+ξ) * (R n)^(3/2:ℝ) * D n := by
  obtain ⟨P,_,hP,hA⟩ := h.expansion 3 le_rfl
  have hJet := hA.truncate (Q := fun n s =>
    let e : ℂ := ((L n)⁻¹:ℝ)
    (t n (toAmp c (y n s)):ℂ) • (1 : EndJ) + e • B n s + e^2 • Q n s) hL hP
  filter_upwards [hJet φ hφ s hs hy R D v hv ξ hξ,(hL.comp hφ).eventually_gt_atTop 0,hv.1]
    with n hn hl hR
  intro l f V e A
  have hl₀ : 0 < l := hl
  have hR₀ := zero_le_one.trans hR.1
  refine (mul_le_mul_of_nonneg_left hn (sq_nonneg l)).trans_eq ?_
  change l^2 * (l^ξ * (l⁻¹ * Real.sqrt (R n))^3 * D n) = _
  rw [Real.rpow_add hl₀,Real.rpow_neg_one,Real.sqrt_eq_rpow,mul_pow,
    ← Real.rpow_mul_natCast hR₀,show (1/2:ℝ)*↑(3:ℕ) = 3/2 by norm_num]
  field_simp

end HighExpansion

end QG.Scalar.Fields
