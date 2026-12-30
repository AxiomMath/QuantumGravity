import QG.Scalar.Fields.Newton.Evolution.HighCentredStep
import QG.Scalar.Fields.Newton.Evolution.HighLiveStep

/-! The lower temporal cut with the actual reduced list of physical rows. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base before)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (xNorm_nonneg)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "EndJ" => Module.End ℂ (movingEnergyCore J)

/-- The free and retained-row variations give the iteration step for the
fitted first coordinate on the pulsed column. -/
theorem high_temporal_step {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {σ : Comparison completedHilbert} {pack : Packets (before c σ)} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F) (hFlat : R₀.upper.fit.flat = S.fit.flat)
    {I : Set ℝ} {L d₀ : ℕ → ℝ} {y : ℕ → ℝ → Amp} {B : ℕ → Finset ℕ}
    {t : ℕ → Amp → ℝ} {U Q : ℕ → ℝ → EndJ}
    (h : HighExpansion c I L y (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i) t U Q)
    (hL : Tendsto L atTop atTop) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, s n ∈ I)
    (hy : QG.Scalar.Dynamics.Einstein.OrbitLabels c (L ∘ φ) (fun n => y (φ n) (s n)))
    (hI : BroadIntervals c R₀.d.windows (L ∘ φ) (fun n => y (φ n) (s n)))
    (hLive : ∀ᶠ n in atTop,
      let l := L (φ n)
      let d := l * xNorm 0 (y (φ n) (s n))^2
      l^(99/100:ℝ)/4 ≤ d ∧ 0 < d₀ (φ n) ∧ d ∈ Icc (31/32*d₀ (φ n)) (33/32*d₀ (φ n)) ∧
        HighLive (c.mass*S.blocks.a) (d₀ (φ n)) (B (φ n)))
    {R : ℕ → ℝ} :
    let l (n : ℕ) := L (φ n)
    let f (n : ℕ) := toAmp c (y (φ n) (s n))
    let a (n : ℕ) := l n * xNorm 0 (y (φ n) (s n))^2 + l n * t (φ n) (f n)
    let V (n : ℕ) := (pulseLabFrame (base c) completedSectors (l n) (l n • f n)).trans R₀.pulse.apply
    ∀ (D : ℕ → ℝ) (v : ℕ → completedHilbert.E), BroadInputs (base c) (L ∘ φ) R D v → ∀ k : ℕ,
      ∃ w : ℕ → completedHilbert.E,
        BroadInputs (base c) (L ∘ φ) R (fun n => (l n)^(1/2:ℝ)*D n) w ∧
        ∀ᶠ n in atTop, ∃ g, Graph (R₀.upper.fit.flat.mult fun p => (p.1 : ℂ)) (V n (v n)) g ∧
          ‖(g - a n • V n (v n)) - V n (w n)‖ ≤ ((l n)^k)⁻¹*D n := by
  intro l f a V D v hv k
  let d (n : ℕ) := l n * xNorm 0 (y (φ n) (s n))^2
  let W (n : ℕ) : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors (l n) (l n • f n)
  have hTop := hL.comp hφ
  obtain ⟨u, hu, hFree⟩ := high_live_step S trial R₀ hFlat hTop hy hI hv (k+4)
  obtain ⟨q, hq, hRow⟩ := h.step hL hφ hs hy hv (k+4)
  let w (n : ℕ) := u n + q n
  have hBall (m : ℕ) : ∀ᶠ n in atTop,
      HighBall (base c).F.energy m (R n) ((l n)^(1/2:ℝ)*D n) (w n) := by
    filter_upwards [high_inputs_ball hu m, high_inputs_ball hq m, hv.1, hTop.eventually_ge_atTop 1,
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).comp hTop).eventually_ge_atTop 2]
      with n hu' hq' hR hOne hTwo
    have hl : 0 < l n := zero_lt_one.trans_le hOne
    have hD := (norm_nonneg _).trans hR.2.2
    refine (hu'.add hq').mono (zero_le_one.trans hR.1) ?_
    calc
      _ = 2 * (l n)^(45/100:ℝ) * D n := by
        change (l n)^(45/100:ℝ)*D n + (l n)^(45/100:ℝ)*D n = _
        ring
      _ ≤ (l n)^(1/20:ℝ) * (l n)^(45/100:ℝ) * D n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hl.le _)) hD
      _ = _ := by rw [← Real.rpow_add hl]; norm_num
  have hw : BroadInputs (base c) (L ∘ φ) R (fun n => (l n)^(1/2:ℝ)*D n) w := by
    refine ⟨?_, fun m => (hBall m).mono fun _ hn => hn.graph m le_rfl⟩
    filter_upwards [hv.1, hBall 0] with n hR hn
    exact ⟨hR.1, hR.2.1, hn.norm⟩
  refine ⟨w, hw, ?_⟩
  obtain ⟨M, _, hM⟩ := hy.bounded
  filter_upwards [hFree, hRow, high_pulse_graph R₀ hTop hy hI hv (k+4),
    high_pulse_graph R₀ hTop hy hI hw (k+4), hLive, hv.1, hM,
    hTop.eventually_ge_atTop (max 2 ((M 0)^2)), hφ.eventually (h.scalar_price hL 1 zero_lt_one), hs]
    with n hFree' hRow' hPulse hPulseW hLive' hR hBound hLarge hPay hDate
  obtain ⟨hFloor, hD₀, hBand, hList⟩ := hLive'
  obtain ⟨g, hg, hLiveNorm⟩ := hFree' hFloor
  have hG := hLiveNorm hD₀ hBand hList
  have hTwo : 2 ≤ l n := (le_max_left _ _).trans hLarge
  have hl : 1 ≤ l n := (by norm_num : (1:ℝ) ≤ 2).trans hTwo
  have hl₀ := zero_lt_one.trans_le hl
  have hD := (norm_nonneg _).trans hR.2.2
  have hSq : 4 ≤ (l n)^2 := by
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (by norm_num) hTwo 2
  let ε := ((l n)^(k+4))⁻¹ * D n
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  let x := W n (v n)
  let z := W n (w n)
  let row (i : ℕ) : Op completedHilbert := trial.stages.rows S.design i
  let rows : completedHilbert.E := ∑ i ∈ B (φ n), row i x
  let aRow := l n * t (φ n) (f n)
  have hSum : l n • (((l n)⁻¹ • ∑ i ∈ B (φ n), row i : Op completedHilbert) x) = rows := by
    change ((l n • ((l n)⁻¹ • ∑ i ∈ B (φ n), row i)) : Op completedHilbert) x = rows
    rw [smul_smul, mul_inv_cancel₀ hl₀.ne', one_smul, sum_apply]
  have hRowNorm : ‖rows - (aRow • x + W n (q n))‖ ≤ ε := by
    change ‖l n • (((l n)⁻¹ • ∑ i ∈ B (φ n), row i : Op completedHilbert) x) -
      (aRow • x + W n (q n))‖ ≤ ε at hRow'
    rwa [hSum] at hRow'
  let gRef := d n • x + W n (u n) + rows
  have hRef : ‖g - gRef‖ ≤ ε := hG
  have hUnpulsed : ‖g - (a n • x + z)‖ ≤ ε+ε := by
    have hEq : gRef - (a n • x + z) = rows - (aRow • x + W n (q n)) := by
      change (d n • x + W n (u n) + rows) - ((d n + aRow) • x + W n (u n + q n)) = _
      rw [add_smul, map_add]
      abel
    exact (norm_sub_le_norm_sub_add_norm_sub _ gRef _).trans (add_le_add hRef (by rwa [hEq]))
  have hEnergy : |d n| ≤ (l n)^2 := by
    rw [abs_of_nonneg (mul_nonneg hl₀.le (sq_nonneg _)), pow_two (l n)]
    refine mul_le_mul_of_nonneg_left ?_ hl₀.le
    exact (pow_le_pow_left₀ (xNorm_nonneg _ _) (hBound 0) 2).trans ((le_max_right _ _).trans hLarge)
  have hScalar : |t (φ n) (f n)| ≤ l n := by simpa only [Real.rpow_one] using hPay (s n) hDate
  have hRowSize : |aRow| ≤ (l n)^2 := by
    dsimp only [aRow]
    rw [abs_mul, abs_of_nonneg hl₀.le, pow_two (l n)]
    exact mul_le_mul_of_nonneg_left hScalar hl₀.le
  have hSize : |a n| ≤ 2 * (l n)^2 := by
    change |d n + aRow| ≤ _
    exact (abs_add_le _ _).trans ((add_le_add hEnergy hRowSize).trans_eq (by ring))
  let xp : completedHilbert.E := R₀.pulse.apply x
  let zp : completedHilbert.E := R₀.pulse.apply z
  have hIn : ‖a n • x - a n • xp‖ ≤ (2*(l n)^2)*ε := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
    exact mul_le_mul hSize hPulse.1 (norm_nonneg _) (by positivity)
  have hOut : ‖z - zp‖ ≤ (l n)^2*ε := by
    rw [norm_sub_rev]
    have hPulseOut : ‖zp - z‖ ≤ ((l n)^(k+4))⁻¹ * ((l n)^(1/2:ℝ)*D n) := hPulseW.1
    refine hPulseOut.trans ?_
    calc
      _ = (l n)^(1/2:ℝ)*ε := by dsimp only [ε]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (1/2:ℝ) ≤ 2)).trans_eq (Real.rpow_two _)) hε
  refine ⟨g, hg, ?_⟩
  change ‖(g - a n • xp) - zp‖ ≤ _
  rw [sub_sub]
  calc
    _ ≤ ‖g - (a n • x + z)‖ + ‖(a n • x + z) - (a n • xp + zp)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (ε+ε) + ((2*(l n)^2)*ε + (l n)^2*ε) := by
      rw [add_sub_add_comm]
      exact add_le_add hUnpulsed ((norm_add_le _ _).trans (add_le_add hIn hOut))
    _ ≤ (l n)^2*ε + ((2*(l n)^2)*ε + (l n)^2*ε) := by
      refine add_le_add ?_ le_rfl
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 4).trans hSq) hε
    _ = 4 * ((l n)^2*ε) := by ring
    _ ≤ (l n)^2 * ((l n)^2*ε) := mul_le_mul_of_nonneg_right hSq (by positivity)
    _ = _ := by
      dsimp only [ε]
      rw [pow_add (l n) k 4]
      field_simp [hl₀.ne']

end QG.Scalar.Fields
