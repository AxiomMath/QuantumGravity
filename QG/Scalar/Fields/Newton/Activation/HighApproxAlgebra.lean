import QG.Scalar.Fields.Newton.Activation.HighOrderAlgebra

/-! The algebra of the laboratory approximation on cofinal moving columns. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core
local notation "LabOp" => Op completedHilbert

variable {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp} {k : ℕ}

/-- The same incident radii remain admissible after a fixed-order
operator acts on a broad input, with the indicated column budget. -/
theorem HighOrder.inputs {A : ℕ → ℝ → EndJ} (hA : HighOrder c I L k A)
    (_hL : Tendsto L atTop atTop) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, s n ∈ I) {R D : ℕ → ℝ} {v : ℕ → Core}
    (hv : BroadInputs (base c) (L ∘ φ) R D (fun n => (v n).val)) {ξ : ℝ} (hξ : 0 < ξ) :
    BroadInputs (base c) (L ∘ φ) R
      (fun n => (L (φ n))^ξ * ((L (φ n))⁻¹ * Real.sqrt (R n))^k * D n)
      (fun n => (A (φ n) (s n) (v n)).val) := by
  let D' (n : ℕ) := (L (φ n))^ξ * ((L (φ n))⁻¹ * Real.sqrt (R n))^k * D n
  have hBall (m : ℕ) :
      ∀ᶠ n in atTop, HighBall E m (R n) (D' n) (A (φ n) (s n) (v n)).val := by
    obtain ⟨b, hb⟩ := hA m
    filter_upwards [hφ.eventually (hb ξ hξ), hs, hv.1, high_inputs_ball hv b]
      with n hAn hsn hR hvn
    exact hAn (s n) hsn E (R n) (.inl ⟨rfl, hR.1⟩) hR.2.1 (v n) hvn
  refine ⟨?_, fun m => (hBall m).mono (fun _ h => h.graph m le_rfl)⟩
  filter_upwards [hv.1, hBall 0] with n hR hN
  exact ⟨hR.1, hR.2.1, hN.norm⟩

/-- A physical operator may also depend on the date. The laboratory
frame and all incident tests are those of `HighApprox`. -/
def HighDatedApprox (c : Constants) (I : Set ℝ) (L : ℕ → ℝ) (y : ℕ → ℝ → Amp)
    (T : ℕ → ℝ → LabOp) (k : ℕ) (A : ℕ → ℝ → Module.End ℂ
      (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))) : Prop :=
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ s : ℕ → ℝ, (∀ᶠ n in atTop, s n ∈ I) →
    QG.Scalar.Dynamics.Einstein.OrbitLabels c (L ∘ φ) (fun n => y (φ n) (s n)) →
    ∀ (R D : ℕ → ℝ) (v : ℕ → movingEnergyCore (completedSectors.jointEnergy c.hbar 1)),
      BroadInputs (base c) (L ∘ φ) R D (fun n => (v n).val) →
    ∀ ξ > (0:ℝ), ∀ᶠ n in atTop,
      let l := L (φ n)
      let V : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors l (l • toAmp c (y (φ n) (s n)))
      ‖T (φ n) (s n) (V (v n).val) - V (A (φ n) (s n) (v n)).val‖ ≤
        l^ξ * (l⁻¹ * Real.sqrt (R n))^k * D n

private theorem high_approx_sum_price {l ξ g d : ℝ} (hl : 0 < l)
    (hTwo : 2 ≤ l^(ξ/2)) (hg : 0 ≤ g) (hd : 0 ≤ d) :
    l^(ξ/2)*g*d + l^(ξ/2)*g*d ≤ l^ξ*g*d := by
  have hPay : 2 * l^(ξ/2) ≤ l^ξ :=
    (mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hl.le _)).trans_eq
      (by rw [← Real.rpow_add hl, add_halves])
  calc
    _ = (2 * l^(ξ/2))*g*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPay hg) hd

namespace HighDatedApprox

theorem add {T U : ℕ → ℝ → LabOp} {A B : ℕ → ℝ → EndJ}
    (hT : HighDatedApprox c I L y T k A) (hU : HighDatedApprox c I L y U k B)
    (hL : Tendsto L atTop atTop) :
    HighDatedApprox c I L y (fun n s => T n s + U n s) k (fun n s => A n s + B n s) := by
  intro φ hφ s hs hy R D v hv ξ hξ
  have hTop := hL.comp hφ
  have hHalf := half_pos hξ
  filter_upwards [hT φ hφ s hs hy R D v hv (ξ/2) hHalf,
    hU φ hφ s hs hy R D v hv (ξ/2) hHalf, hv.1, hTop.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop hHalf).comp hTop).eventually_ge_atTop 2]
    with n hnT hnU hD hl hTwo
  let l := L (φ n)
  let V : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors l (l • toAmp c (y (φ n) (s n)))
  change ‖T (φ n) (s n) (V (v n).val) + U (φ n) (s n) (V (v n).val) -
    V ((A (φ n) (s n) (v n)).val + (B (φ n) (s n) (v n)).val)‖ ≤ _
  rw [map_add, add_sub_add_comm]
  have hg : 0 ≤ ((L (φ n))⁻¹ * Real.sqrt (R n))^k := by positivity
  exact (norm_add_le _ _).trans ((add_le_add hnT hnU).trans
    (high_approx_sum_price hl hTwo hg ((norm_nonneg _).trans hD.2.2)))

/-- Use the right approximation on the original column, then the left
approximation on the polynomial image of that same column. -/
theorem mul {T U : ℕ → ℝ → LabOp} {A B : ℕ → ℝ → EndJ}
    (hT : HighDatedApprox c I L y T k A) (hU : HighDatedApprox c I L y U k B)
    (hL : Tendsto L atTop atTop)
    (hNorm : ∀ η > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ I, ‖T n s‖ ≤ (L n)^η)
    (hB : HighOrder c I L 0 B) :
    HighDatedApprox c I L y (fun n s => T n s * U n s) k (fun n s => A n s * B n s) := by
  intro φ hφ s hs hy R D v hv ξ hξ
  let ε := ξ / 4
  have hε : 0 < ε := div_pos hξ (by norm_num)
  let w (n : ℕ) := B (φ n) (s n) (v n)
  let D' (n : ℕ) := (L (φ n))^ε * D n
  have hw : BroadInputs (base c) (L ∘ φ) R D' (fun n => (w n).val) := by
    simpa only [pow_zero, mul_one] using hB.inputs hL hφ hs hv hε
  have hTop := hL.comp hφ
  filter_upwards [hU φ hφ s hs hy R D v hv ε hε, hT φ hφ s hs hy R D' w hw ε hε,
    hφ.eventually (hNorm ε hε), hs, hv.1, hTop.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop (half_pos hξ)).comp hTop).eventually_ge_atTop 2]
    with n hnU hnT hnNorm hsn hD hl hTwo
  let l := L (φ n)
  let V : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors l (l • toAmp c (y (φ n) (s n)))
  let x₀ := V (v n).val
  let x₁ := V (w n).val
  let x₂ := V (A (φ n) (s n) (w n)).val
  let t := T (φ n) (s n)
  let u := U (φ n) (s n)
  let g := (l⁻¹ * Real.sqrt (R n))^k
  have hg : 0 ≤ g := by
    have hPos : 0 < l := hl
    dsimp only [g]
    positivity
  have hd := (norm_nonneg _).trans hD.2.2
  have hPay : l^ε * l^ε = l^(ξ/2) := by
    rw [← Real.rpow_add (show 0 < l from hl), show ε + ε = ξ / 2 by dsimp only [ε]; ring]
  have hRight : ‖t (u x₀ - x₁)‖ ≤ l^(ξ/2)*g*D n := calc
    _ ≤ ‖t‖ * ‖u x₀ - x₁‖ := t.le_opNorm _
    _ ≤ l^ε * (l^ε*g*D n) :=
      mul_le_mul (hnNorm (s n) hsn) hnU (norm_nonneg _) (Real.rpow_nonneg hl.le _)
    _ = _ := by rw [← mul_assoc (l^ε) (l^ε*g) (D n), ← mul_assoc (l^ε) (l^ε) g, hPay]
  have hLeft : ‖t x₁ - x₂‖ ≤ l^(ξ/2)*g*D n :=
    hnT.trans_eq (by change l^ε*g*(l^ε*D n) = _; rw [← hPay]; ring)
  change ‖t (u x₀) - x₂‖ ≤ l^ξ*g*D n
  rw [show t (u x₀) - x₂ = t (u x₀ - x₁) + (t x₁ - x₂) by rw [map_sub]; abel]
  exact (norm_add_le _ _).trans ((add_le_add hRight hLeft).trans
    (high_approx_sum_price hl hTwo hg hd))

theorem smul {T : ℕ → ℝ → LabOp} {A : ℕ → ℝ → EndJ} {a : ℕ → ℝ → ℝ}
    (hT : HighDatedApprox c I L y T k A)
    (ha : ∀ η > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ I, |a n s| ≤ (L n)^η)
    (hL : Tendsto L atTop atTop) :
    HighDatedApprox c I L y (fun n s => a n s • T n s) k (fun n s => (a n s : ℂ) • A n s) := by
  intro φ hφ s hs hy R D v hv ξ hξ
  have hHalf := half_pos hξ
  filter_upwards [hT φ hφ s hs hy R D v hv (ξ/2) hHalf, hφ.eventually (ha (ξ/2) hHalf),
    hs, (hL.comp hφ).eventually_gt_atTop 0] with n hn hna hsn hl
  let l := L (φ n)
  let V : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors l (l • toAmp c (y (φ n) (s n)))
  let t := T (φ n) (s n)
  let u := A (φ n) (s n) (v n)
  let b := a (φ n) (s n)
  let g := (l⁻¹ * Real.sqrt (R n))^k
  change ‖b • t (V (v n).val) - V ((b : ℂ) • u.val)‖ ≤ l^ξ*g*D n
  rw [← Complex.coe_smul b (t (V (v n).val)), map_smul, ← smul_sub, norm_smul,
    Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ l^(ξ/2) * (l^(ξ/2)*g*D n) :=
      mul_le_mul (hna (s n) hsn) hn (norm_nonneg _) (Real.rpow_nonneg hl.le _)
    _ = _ := by rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add (show 0 < l from hl), add_halves]

/-- A real scalar acts exactly in either representation at each date. -/
theorem scalar (a : ℕ → ℝ → ℝ) (hL : Tendsto L atTop atTop) :
    HighDatedApprox c I L y (fun n s => a n s • 1) k (fun n s => (a n s : ℂ) • 1) := by
  intro φ hφ s hs hy R D v hv ξ hξ
  filter_upwards [hv.1, (hL.comp hφ).eventually_ge_atTop 0] with n hD hl
  let l := L (φ n)
  let V : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors l (l • toAmp c (y (φ n) (s n)))
  let b := a (φ n) (s n)
  change ‖b • V (v n).val - V ((b : ℂ) • (v n).val)‖ ≤
    l^ξ * (l⁻¹ * Real.sqrt (R n))^k * D n
  rw [map_smul, Complex.coe_smul, sub_self, norm_zero]
  have hl' : 0 ≤ l := hl
  have hd := (norm_nonneg _).trans hD.2.2
  positivity

/-- Subtracting the same scalar on the two representations preserves
the error exactly, including when the scalar depends on the date. -/
theorem centered {T : ℕ → ℝ → LabOp} {A : ℕ → ℝ → EndJ}
    (hT : HighDatedApprox c I L y T k A) (a : ℕ → ℝ → ℝ) :
    HighDatedApprox c I L y (fun n s => T n s - a n s • 1) k
      (fun n s => A n s - (a n s : ℂ) • 1) := by
  intro φ hφ s hs hy R D v hv ξ hξ
  filter_upwards [hT φ hφ s hs hy R D v hv ξ hξ] with n hn
  let l := L (φ n)
  let V : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors l (l • toAmp c (y (φ n) (s n)))
  let b := a (φ n) (s n)
  change ‖T (φ n) (s n) (V (v n).val) - b • V (v n).val -
      V ((A (φ n) (s n) (v n)).val - (b : ℂ) • (v n).val)‖ ≤ _
  rw [map_sub, map_smul, Complex.coe_smul, sub_sub_sub_cancel_right]
  exact hn

end HighDatedApprox

namespace HighApprox

theorem dated {T : ℕ → LabOp} {A : ℕ → ℝ → EndJ} (hT : HighApprox c I L y T k A) :
    HighDatedApprox c I L y (fun n _ => T n) k A := hT

theorem add {T U : ℕ → LabOp} {A B : ℕ → ℝ → EndJ}
    (hT : HighApprox c I L y T k A) (hU : HighApprox c I L y U k B) (hL : Tendsto L atTop atTop) :
    HighApprox c I L y (fun n => T n + U n) k (fun n s => A n s + B n s) := by
  change HighDatedApprox c I L y (fun n _ => T n + U n) k (fun n s => A n s + B n s)
  exact hT.dated.add hU.dated hL

theorem mul {T U : ℕ → LabOp} {A B : ℕ → ℝ → EndJ}
    (hT : HighApprox c I L y T k A) (hU : HighApprox c I L y U k B) (hL : Tendsto L atTop atTop)
    (hNorm : subpower atTop L (fun n => ‖T n‖) 0) (hB : HighOrder c I L 0 B) :
    HighApprox c I L y (fun n => T n * U n) k (fun n s => A n s * B n s) := by
  change HighDatedApprox c I L y (fun n _ => T n * U n) k (fun n s => A n s * B n s)
  have hNorm' (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, ∀ s ∈ I, ‖T n‖ ≤ (L n)^η := by
    refine (hNorm η hη).mono ?_
    intro n hn s hs
    simpa only [abs_of_nonneg (norm_nonneg (T n)), zero_add] using hn
  exact hT.dated.mul hU.dated hL hNorm' hB

theorem smul {T : ℕ → LabOp} {A : ℕ → ℝ → EndJ} {a : ℕ → ℝ}
    (hT : HighApprox c I L y T k A) (ha : subpower atTop L a 0) (hL : Tendsto L atTop atTop) :
    HighApprox c I L y (fun n => a n • T n) k (fun n s => (a n : ℂ) • A n s) := by
  refine hT.dated.smul (a := fun n _ => a n) (fun η hη => (ha η hη).mono ?_) hL
  intro n hn s hs
  simpa only [zero_add] using hn

theorem one (hL : Tendsto L atTop atTop) :
    HighApprox c I L y (fun _ => 1) k (fun _ _ => 1) := by
  have h := HighDatedApprox.scalar (c := c) (I := I) (y := y) (k := k) (fun _ _ => 1) hL
  change HighDatedApprox c I L y (fun _ _ => 1) k (fun _ _ => 1)
  simpa only [Complex.ofReal_one, one_smul] using h

theorem centered {T : ℕ → LabOp} {A : ℕ → ℝ → EndJ}
    (hT : HighApprox c I L y T k A) (a : ℕ → ℝ → ℝ) :
    HighDatedApprox c I L y (fun n s => T n - a n s • 1) k (fun n s => A n s - (a n s : ℂ) • 1) :=
  hT.dated.centered a

end HighApprox

end QG.Scalar.Fields
