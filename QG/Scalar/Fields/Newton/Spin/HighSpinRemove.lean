import QG.Scalar.Fields.Newton.Spin.HighBall
import QG.Scalar.Fields.Newton.Spin.HighIncidentScale
import QG.Scalar.Fields.Newton.Spin.HighSpinBroad
import QG.Scalar.Fields.Newton.Spin.HighSpinProject
import QG.Scalar.Fields.Newton.Spin.HighSpinDegree

/-! Removing the two laboratory projections on the growing physical
polynomial, before estimating a fixed number of retained coefficients. -/

noncomputable section

open Set Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open QG.Scalar.Dynamics.Einstein (OrbitLabels)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

variable {L R D : ℕ → ℝ}

/-- One truncated input works through every scale and order, with
rapid accuracy on the original free graph balls. -/
theorem high_incident_ball {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (h : BroadInputs (base c) L R D v) :
    ∃ w : ℕ → Core, BroadInputs (base c) L R D (fun n => (w n).val) ∧
      (∀ ε > (0:ℝ), ∀ᶠ n in atTop, (E).P (Iic ((L n)^ε*R n)) (w n).val = (w n).val) ∧
      ∀ k m : ℕ, ∀ᶠ n in atTop,
        HighBall E m (R n) (((L n)^k)⁻¹*D n) (v n - (w n).val) := by
  obtain ⟨w,hw,hCap,hErr⟩ := high_incident_scale hL h
  refine ⟨w,hw,hCap,?_⟩
  intro k m
  have hAll := (eventually_all_finset (Finset.range (m+1))).mpr (fun i _ => hErr k i)
  filter_upwards [h.1,hAll] with n hn ha
  obtain ⟨y,hy,hyN⟩ := ha 0 (Finset.mem_range.mpr (Nat.zero_lt_succ m))
  have he := (powerZero E _ _).mp (by simpa only [Nat.cast_zero] using hy)
  rw [← he] at hyN
  have hD := (norm_nonneg _).trans hyN
  refine ⟨hyN,?_⟩
  intro i hi
  obtain ⟨z,hz,hzN⟩ := ha i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact ⟨z,hz,hzN.trans ((le_mul_of_one_le_left hD (by norm_num : (1:ℝ) ≤ 2)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn.1)))⟩

variable {d C a : ℕ → ℝ} {N : ℕ → ℕ} {y : ℕ → Amp}
    {Z : ℕ → Op completedHilbert}

set_option quotPrecheck false in
local notation "lab(" n ")" =>
  (pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) :
    Unitary completedHilbert completedHilbert)
set_option quotPrecheck false in
local notation "cut(" n ")" => (E).P (Iic (a n))

/-- If the incident columns already lie under each fixed enlargement
of the cap, the whole growing polynomial is accurate to every order
in Hilbert norm and its tail is small at every fixed graph order. -/
theorem high_spin_remove {A : ℕ → ℕ → EndJ} {v : ℕ → Core} (hL : Tendsto L atTop atTop)
    (hy : OrbitLabels c L y) (hv : BroadInputs (base c) L R D (fun n => (v n).val))
    (hCap : ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      (E).P (Iic ((L n)^ε*R n)) (v n).val = (v n).val)
    (hEdge : ∀ᶠ n in atTop, L n*xNorm 0 (y n)^2 + L n^(9/10:ℝ) ≤ a n)
    (hBound : ∀ᶠ n in atTop, ‖Z n‖ ≤ L n)
    (hA : ∀ᶠ n in atTop, ∀ q ≤ N n, ∀ b : ℝ, 0 ≤ b → ∀ w : Core,
      (E).P (Iic b) w.val = w.val →
      (E).P (Iic (b+d n)) (A n q w).val = (A n q w).val ∧
        ‖(A n q w).val‖ ≤ C n*Real.sqrt ((1+b)^q)*‖w.val‖)
    (hNonneg : ∀ᶠ n in atTop, 0 ≤ d n ∧ 0 ≤ C n)
    (hd : ∀ η > (0:ℝ), ∀ᶠ n in atTop, d n ≤ (L n)^η)
    (hC : ∀ η > (0:ℝ), ∀ᶠ n in atTop, ((N n:ℝ)+1)*C n ≤ (L n)^η)
    (hEval : ∀ᶠ n in atTop, ∀ w : Core,
      cut(n) (Z n (lab(n) w.val)) = cut(n) (lab(n)
        ((∑ q ∈ Finset.range (N n+1), (((L n)⁻¹:ℝ):ℂ)^q • A n q) w).val)) :
    let tail := fun (k n : ℕ) =>
      ((∑ q ∈ Finset.Ico k (N n+1), (((L n)⁻¹:ℝ):ℂ)^q • A n q) (v n)).val
    (∀ k : ℕ, ∀ᶠ n in atTop,
      let U : Unitary completedHilbert completedHilbert := lab(n)
      ‖(cut(n)*Z n*cut(n)) (U (v n).val) - U (tail 0 n)‖ ≤
        ((L n)^k)⁻¹ * D n) ∧
    ∀ k : ℕ, ∀ ξ > (0:ℝ), BroadInputs (base c) L R
      (fun n => (L n)^ξ * ((L n)⁻¹)^k * Real.sqrt ((R n)^k) * D n) (tail k) := by
  intro tail
  have hTail (k : ℕ) (ξ : ℝ) (hξ : 0 < ξ) := high_spin_broad (c := c) (v := v)
    (N := N) (d := d) (C := C) A k hL hv (by
    intro ε hε
    filter_upwards [hA,hNonneg,hCap ε hε,hv.1,hL.eventually_ge_atTop 1]
      with n hn hSign hcap hvn hl
    intro q hq
    have hR := zero_le_one.trans hvn.1
    have hl₀ := zero_le_one.trans hl
    obtain ⟨hp,hnorm⟩ := hn q hq _ (by positivity : 0 ≤ L n^ε*R n) (v n) hcap
    refine ⟨hp,hnorm.trans ?_⟩
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvn.2.2 hSign.2) (Real.sqrt_nonneg _)) hNonneg hd hC ξ hξ
  have hFull : BroadInputs (base c) L R (fun n => L n*D n) (tail 0) := by
    simpa only [tail,Real.rpow_one,pow_zero,Real.sqrt_one,mul_one] using hTail 0 1 zero_lt_one
  refine ⟨?_,hTail⟩
  intro k
  filter_upwards [high_spin_project_ball hL hy hv (k+2),
    high_spin_project_ball hL hy hFull (k+2),hEdge,hBound,hEval,hL.eventually_ge_atTop 2]
    with n hi ho he hz h hl
  intro U
  let P := cut(n)
  have h₁ := (hi (a n) he (Z n) hz).1
  have h₂ := (ho (a n) he (Z n) hz).2
  have hEq : P (Z n (U (v n).val)) = P (U (tail 0 n)) := by
    simpa only [tail, Nat.Ico_zero_eq_range] using! h (v n)
  change ‖(P*Z n*P) (U (v n).val) - P (Z n (U (v n).val))‖ ≤ _ at h₁
  rw [hEq] at h₁
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P (U (tail 0 n))) _).trans
    ((add_le_add h₁ h₂).trans ?_)
  have hl₀ : 0 < L n := by linarith
  have hD := (norm_nonneg _).trans h₁
  calc
    _ = (1 + L n) * (((L n)^(k+2))⁻¹*D n) := by ring
    _ ≤ (L n)^2 * (((L n)^(k+2))⁻¹*D n) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hD
    _ = _ := by rw [pow_add]; field_simp

end QG.Scalar.Fields
