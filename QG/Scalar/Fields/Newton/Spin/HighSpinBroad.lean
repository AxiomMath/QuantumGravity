import QG.Scalar.Fields.Newton.Spin.HighSpinTail

/-! Broad input prices for the spin tail at the original incident radius. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants}

local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "Core" => movingEnergyCore J

/-- Cap bounds at every fixed positive exponent for the same coefficients
give broad spin-tail prices at the original radius. The cap exponent may be
chosen for each graph order without changing the tail vector. -/
theorem high_spin_broad {L R D d C : ℕ → ℝ} {N : ℕ → ℕ} {v : ℕ → Core}
    (A : ℕ → ℕ → Module.End ℂ Core) (q₀ : ℕ)
    (hL : Tendsto L atTop atTop) (h : BroadInputs (base c) L R D (fun n => (v n).val))
    (hA : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ q ≤ N n,
      (E).P (Iic ((L n)^ε*R n+d n)) (A n q (v n)).val = (A n q (v n)).val ∧
        ‖(A n q (v n)).val‖ ≤ C n*D n*Real.sqrt ((1+(L n)^ε*R n)^q))
    (hNonneg : ∀ᶠ n in atTop, 0 ≤ d n ∧ 0 ≤ C n)
    (hd : ∀ η > (0:ℝ), ∀ᶠ n in atTop, d n ≤ (L n)^η)
    (hC : ∀ η > (0:ℝ), ∀ᶠ n in atTop, ((N n:ℝ)+1)*C n ≤ (L n)^η) :
    let w := fun n => ((∑ q ∈ Finset.Ico q₀ (N n+1), (((L n)⁻¹:ℝ):ℂ)^q • A n q) (v n)).val
    ∀ ξ > (0:ℝ), BroadInputs (base c) L R
      (fun n => (L n)^ξ * ((L n)⁻¹)^q₀ * Real.sqrt ((R n)^q₀) * D n) w := by
  intro w ξ hξ
  let D' (n : ℕ) := (L n)^ξ * ((L n)⁻¹)^q₀ * Real.sqrt ((R n)^q₀) * D n
  have hGraph (m : ℕ) : ∀ᶠ n in atTop, (E).graphBound m (w n) (D' n*(R n)^m) := by
    let P : ℝ := (q₀:ℝ)/2 + (m:ℝ) + 1
    have hP : 0 < P := by dsimp [P]; positivity
    let ε := min (1/20:ℝ) ((ξ/2)/P)
    have hε : 0 < ε := lt_min (by norm_num) (div_pos (half_pos hξ) hP)
    have hεMax : ε ≤ 1/20 := min_le_left _ _
    have hSpent : ε*P ≤ ξ/2 := (le_div_iff₀ hP).mp (min_le_right _ _)
    have hExp : ξ/2 + ε*(q₀:ℝ)/2 + ε*(m:ℝ) ≤ ξ := by
      dsimp [P] at hSpent
      nlinarith
    have hTail := (high_spin_tail_inputs A q₀ hL h hε hεMax
      (Eventually.of_forall fun _ => rfl) (hA ε hε) hNonneg hd hC).2.2 m (ξ/2) (half_pos hξ)
    filter_upwards [hL.eventually_ge_atTop 1, h.1, hTail] with n hLn hIn hn
    have hL₀ := zero_lt_one.trans_le hLn
    have hR₀ := zero_le_one.trans hIn.1
    have hD₀ := (norm_nonneg _).trans hIn.2.2
    obtain ⟨y, hy, hyNorm⟩ := hn
    refine ⟨y, hy, hyNorm.trans ?_⟩
    calc
      _ = (L n)^(ξ/2 + ε*(q₀:ℝ)/2 + ε*(m:ℝ)) *
          (((L n)⁻¹)^q₀ * Real.sqrt ((R n)^q₀) * D n * (R n)^m) := by
        rw [Real.rpow_add hL₀ (ξ/2 + ε*(q₀:ℝ)/2) (ε*(m:ℝ))]
        ring
      _ ≤ (L n)^ξ * (((L n)⁻¹)^q₀ * Real.sqrt ((R n)^q₀) * D n * (R n)^m) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hLn hExp) (by positivity)
      _ = D' n*(R n)^m := by dsimp [D']; ring
  change BroadInputs (base c) L R D' w
  constructor
  · filter_upwards [h.1, hGraph 0] with n hIn hn
    obtain ⟨y, hy, hyNorm⟩ := hn
    have hy' : w n = y := (powerZero E _ _).mp (by simpa only [Nat.cast_zero] using hy)
    rw [← hy', pow_zero, mul_one] at hyNorm
    exact ⟨hIn.1, hIn.2.1, hyNorm⟩
  · intro m
    filter_upwards [hGraph m] with n hn
    obtain ⟨y, hy, hyNorm⟩ := hn
    have hD' := (norm_nonneg _).trans hyNorm
    refine ⟨y, hy, hyNorm.trans ?_⟩
    rw [mul_assoc]
    linarith

end QG.Scalar.Fields
