import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDevice

/-! The finite part of the calibration on a positive incident energy band,
`sp:II:qu:calibration`. Use the support of the global normalizer in both directions. The
width window is taken at the actual dyadic stage. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open scoped Classical
set_option maxRecDepth 4096

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {start D : ℝ} {first : ℕ} {F : Table c}
    {L : ℕ → ℝ} {x : ℕ → Amp} {v : ℕ → completedHilbert.E}

def orbitCalibrationRange (W : Windows) (l : ℝ) (d : ℕ) : Prop :=
  let j : ℝ := W.stage (2^d)
  (j^34)⁻¹ ≤ l/(2:ℝ)^d ∧ l/(2:ℝ)^d ≤ j^34

def orbitCalibrationBank (W : Windows) (first i : ℕ) (l : ℝ) : Finset ℕ :=
  (Finset.Iic ⌊l^2⌋₊).filter fun d =>
    first ≤ d ∧ Nat.sqrt d % 2 = i ∧ orbitCalibrationRange W l d

theorem orbitCalibrationRange.bounds {l : ℝ} {d : ℕ} (h : orbitCalibrationRange W l d)
    (hd : Late c W d) :
    (2:ℝ)^d ≤ l^2 ∧ l ≤ ((2:ℝ)^d)^2 := by
  let j : ℝ := W.stage (2^d)
  let r := (2:ℝ)^d
  have hr : 0 < r := by unfold r; positivity
  have hj : 1 ≤ j := by
    change 1 ≤ (W.stage ((2:ℝ)^d) : ℝ)
    exact_mod_cast (show 1 ≤ W.stage ((2:ℝ)^d) from le_trans (by decide) hd.stage)
  have hj' := zero_lt_one.trans_le hj
  have hs : (j^34)^2 ≤ r := calc
    _ = j^68 := by rw [← pow_mul]
    _ ≤ j^128 := pow_le_pow_right₀ hj (by decide)
    _ ≤ 2 * j^128 := le_mul_of_one_le_left (by positivity) (by norm_num)
    _ ≤ (2:ℝ)^Nat.sqrt d := hd.small
    _ ≤ r := pow_le_pow_right₀ (by norm_num) (Nat.sqrt_le_self _)
  have hw : j^34 ≤ r := (le_self_pow₀ (one_le_pow₀ hj) (by decide : (2:ℕ) ≠ 0)).trans hs
  obtain ⟨h₁,h₂⟩ := h
  have hr₀ : r ≤ l*j^34 := by
    have h' : r / j^34 ≤ l := by
      simpa only [div_eq_mul_inv,mul_comm] using (le_div_iff₀ hr).mp h₁
    exact (div_le_iff₀ (by positivity)).mp h'
  constructor
  · apply le_of_mul_le_mul_right _ hr
    calc
      r*r = r^2 := (pow_two _).symm
      _ ≤ (l*j^34)^2 := pow_le_pow_left₀ hr.le hr₀ 2
      _ ≤ l^2*r := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  · exact ((div_le_iff₀ hr).mp h₂).trans
      ((mul_le_mul_of_nonneg_right hw hr.le).trans_eq (pow_two _).symm)

theorem orbitCalibrationBank.mem (cal : Calibration c W start D first F)
    {d i : ℕ} {l : ℝ} :
    d ∈ orbitCalibrationBank W first i l ↔
      first ≤ d ∧ Nat.sqrt d % 2 = i ∧ orbitCalibrationRange W l d := by
  rw [orbitCalibrationBank,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rw [Finset.mem_Iic,Nat.le_floor_iff (sq_nonneg l)]
  have hpow : (d:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast (show d < 2^d from Nat.lt_two_pow_self).le
  exact hpow.trans (h.2.2.bounds (cal.late d h.1)).1

def orbitCalibrationSum (c : Constants) (W : Windows) (start D : ℝ)
    (first : ℕ) (F : Table c) (i : ℕ) (l : ℝ) : Op completedHilbert :=
  ∑ d ∈ orbitCalibrationBank W first i l, dyad (base c) W start D first F d

theorem orbitCalibrationSum.norm (cal : Calibration c W start D first F) (i : ℕ)
    {l : ℝ} (hl : 2 ≤ l) :
    ‖orbitCalibrationSum c W start D first F i l‖ ≤ l^9 := by
  have hl₁ := (by norm_num : (1:ℝ) ≤ 2).trans hl
  have hl₀ := zero_lt_one.trans_le hl₁
  have hCard : ((orbitCalibrationBank W first i l).card:ℝ) ≤ l^3 := calc
    _ ≤ ((Finset.Iic ⌊l^2⌋₊).card:ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    _ = (⌊l^2⌋₊:ℝ)+1 := by simp
    _ ≤ l^2+l^2 := add_le_add (Nat.floor_le (sq_nonneg _)) (one_le_pow₀ hl₁)
    _ ≤ l^3 := by
      rw [← two_mul,pow_succ' l 2]
      exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)
  unfold orbitCalibrationSum
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => l^6) ?_).trans ?_)
  · intro d hd
    obtain ⟨hf,_,hRange⟩ := (orbitCalibrationBank.mem cal).mp hd
    refine (dyad_bound (base c) W start D first F d).trans ?_
    have h := (hRange.bounds (cal.late d hf)).1
    calc
      _ ≤ ((2:ℝ)^d)^2 * (2:ℝ)^d :=
        mul_le_mul_of_nonneg_left (cal.cost d hf) (sq_nonneg _)
      _ = ((2:ℝ)^d)^3 := (pow_succ _ _).symm
      _ ≤ (l^2)^3 := pow_le_pow_left₀ (by positivity) h _
      _ = l^6 := by rw [← pow_mul]
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hCard (by positivity)).trans_eq (pow_add l 3 6).symm

end QG.Scalar.Dynamics.Einstein
