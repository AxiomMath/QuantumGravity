import QG.Scalar.Fields.Transfers.MovingOrderedGraph
import QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
import QG.Scalar.Scattering.RadialRegistration
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSequence

/-! Tail prices for finite spin polynomials on a common energy cap. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- A finite tail retains the common output cap and is bounded by the
price of its first degree times the number of available degrees. -/
theorem high_spin_tail {H : Hilbert} (E : Spectrum H) {K : Submodule ℂ H.E}
    (A : ℕ → Module.End ℂ K) (v : K) (q₀ N : ℕ)
    {L b d C D : ℝ} (hL : 0 < L) (hb : 0 ≤ b) (hScale : 1+b ≤ L^2)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hA : ∀ q ≤ N, E.P (Iic (b+d)) (A q v).val = (A q v).val ∧
      ‖(A q v).val‖ ≤ C*D*Real.sqrt ((1+b)^q)) :
    let w := ((∑ q ∈ Finset.Ico q₀ (N+1), ((L⁻¹:ℝ):ℂ)^q • A q) v).val
    E.P (Iic (b+d)) w = w ∧
      ‖w‖ ≤ ((N:ℝ)+1)*C*D*(L⁻¹)^q₀*Real.sqrt ((1+b)^q₀) := by
  classical
  have hb₁ : 0 ≤ 1+b := by positivity
  have hInv : 0 ≤ L⁻¹ := inv_nonneg.mpr hL.le
  let r := L⁻¹ * Real.sqrt (1+b)
  have hr₀ : 0 ≤ r := mul_nonneg hInv (Real.sqrt_nonneg _)
  have hr₁ : r ≤ 1 := by
    have hRoot : Real.sqrt (1+b) ≤ L := (Real.sqrt_le_left hL.le).2 hScale
    rw [show r = Real.sqrt (1+b)/L by simp [r, div_eq_mul_inv, mul_comm]]
    exact (div_le_one hL).2 hRoot
  have hPow (q : ℕ) : r^q = (L⁻¹)^q * Real.sqrt ((1+b)^q) := by
    rw [mul_pow]
    congr 1
    apply (sq_eq_sq₀ (pow_nonneg (Real.sqrt_nonneg _) _) (Real.sqrt_nonneg _)).mp
    rw [pow_right_comm, Real.sq_sqrt hb₁, Real.sq_sqrt (pow_nonneg hb₁ _)]
  have hDeg (q : ℕ) (hq : q ∈ Finset.Ico q₀ (N+1)) : q ≤ N :=
    Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hq).2
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
    Submodule.coe_smul_of_tower]
  constructor
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [map_smul, (hA q (hDeg q hq)).1]
  · calc
      _ ≤ ∑ q ∈ Finset.Ico q₀ (N+1), ‖((L⁻¹:ℝ):ℂ)^q • (A q v).val‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _q ∈ Finset.Ico q₀ (N+1), C*D*r^q₀ := by
        apply Finset.sum_le_sum
        intro q hq
        rw [norm_smul, norm_pow, Complex.norm_of_nonneg hInv]
        calc
          _ ≤ (L⁻¹)^q * (C*D*Real.sqrt ((1+b)^q)) :=
            mul_le_mul_of_nonneg_left (hA q (hDeg q hq)).2 (pow_nonneg hInv _)
          _ = C*D*r^q := by rw [hPow]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hr₀ hr₁ (Finset.mem_Ico.mp hq).1) (mul_nonneg hC hD)
      _ ≤ ((N:ℝ)+1) * (C*D*r^q₀) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (N+1) q₀)
          (mul_nonneg (mul_nonneg hC hD) (pow_nonneg hr₀ _))
      _ = _ := by rw [hPow]; ring

variable {c : Constants}

local notation "S" => completedSectors
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "Core" => movingEnergyCore J

/-- Broad inputs give an explicit loss from the enlarged incident cap at every
fixed free graph order. Transfer widths and coefficient prices bounded by
every positive power of the scale can be absorbed in the stated bounds. -/
theorem high_spin_tail_inputs {L R D b d C : ℕ → ℝ} {N : ℕ → ℕ} {v : ℕ → Core}
    (A : ℕ → ℕ → Module.End ℂ Core) (q₀ : ℕ)
    (hL : Tendsto L atTop atTop) (h : BroadInputs (base c) L R D (fun n => (v n).val))
    {ε : ℝ} (hε : 0 < ε) (hεMax : ε ≤ 1/20)
    (hb : ∀ᶠ n in atTop, b n = (L n)^ε * R n)
    (hA : ∀ᶠ n in atTop, ∀ q ≤ N n,
      (E).P (Iic (b n+d n)) (A n q (v n)).val = (A n q (v n)).val ∧
        ‖(A n q (v n)).val‖ ≤ C n*D n*Real.sqrt ((1+b n)^q))
    (hNonneg : ∀ᶠ n in atTop, 0 ≤ d n ∧ 0 ≤ C n)
    (hd : ∀ η > (0:ℝ), ∀ᶠ n in atTop, d n ≤ (L n)^η)
    (hC : ∀ η > (0:ℝ), ∀ᶠ n in atTop, ((N n:ℝ)+1)*C n ≤ (L n)^η) :
    let w := fun n => ((∑ q ∈ Finset.Ico q₀ (N n+1), (((L n)⁻¹:ℝ):ℂ)^q • A n q) (v n)).val
    let price := fun (ξ : ℝ) n =>
      (L n)^(ξ + ε*(q₀:ℝ)/2) * ((L n)⁻¹)^q₀ * Real.sqrt ((R n)^q₀) * D n
    (∀ᶠ n in atTop, (E).P (Iic (b n+d n)) (w n) = w n) ∧
    (∀ ξ > (0:ℝ), ∀ᶠ n in atTop, ‖w n‖ ≤ price ξ n) ∧
      ∀ (m : ℕ) (ξ : ℝ), 0 < ξ → ∀ᶠ n in atTop,
        (E).graphBound m (w n) ((L n)^(ε*(m:ℝ)) * (R n)^m * price ξ n) := by
  intro w price
  have hPriced (m : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
      ∀ᶠ n in atTop, 0 ≤ b n+d n ∧ (E).P (Iic (b n+d n)) (w n) = w n ∧
        (1+b n+d n)^m * ‖w n‖ ≤ (L n)^(ε*(m:ℝ)) * (R n)^m * price ξ n := by
    let B : ℝ := (3:ℝ)^m * Real.sqrt ((2:ℝ)^q₀)
    have hB := ((tendsto_rpow_atTop (half_pos hξ)).comp hL).eventually_ge_atTop B
    filter_upwards [hL.eventually_ge_atTop (2:ℝ), h.1, hb, hA, hNonneg, hd ε hε,
      hC (ξ/2) (half_pos hξ), hB] with n hTwo hIn hbn hAn hSigns hdn hCn hBn
    obtain ⟨hR, hRL, hD⟩ := hIn
    obtain ⟨hd₀, hC₀⟩ := hSigns
    have hOne : 1 ≤ L n := (by norm_num : (1:ℝ) ≤ 2).trans hTwo
    have hPos : 0 < L n := zero_lt_one.trans_le hOne
    have hR₀ : 0 ≤ R n := zero_le_one.trans hR
    have hD₀ := (norm_nonneg _).trans hD
    have hεOne : 1 ≤ (L n)^ε := Real.one_le_rpow hOne hε.le
    have hCapOne : 1 ≤ b n := hbn ▸ one_le_mul_of_one_le_of_one_le hεOne hR
    have hCapL : b n ≤ L n := by
      rw [hbn]
      calc
        _ ≤ (L n)^ε * (L n)^(41/100:ℝ) :=
          mul_le_mul_of_nonneg_left hRL (Real.rpow_nonneg hPos.le _)
        _ = (L n)^(ε+41/100:ℝ) := (Real.rpow_add hPos _ _).symm
        _ ≤ (L n)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hOne (by linarith)
        _ = _ := Real.rpow_one _
    have hCap : 1+b n ≤ (L n)^2 := by
      calc
        _ ≤ 2*b n := by linarith
        _ ≤ 2*L n := mul_le_mul_of_nonneg_left hCapL (by norm_num)
        _ ≤ (L n)^2 := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right hTwo hPos.le
    have hCap₀ : 0 ≤ b n := zero_le_one.trans hCapOne
    obtain ⟨hP, hNorm⟩ := high_spin_tail E (A n) (v n) q₀ (N n) hPos hCap₀ hCap hC₀ hD₀ hAn
    have hSmallD : d n ≤ b n := hdn.trans (by
      rw [hbn]
      exact le_mul_of_one_le_right (Real.rpow_nonneg hPos.le _) hR)
    have hPower : (1+b n+d n)^m ≤ (3:ℝ)^m * ((L n)^(ε*(m:ℝ)) * (R n)^m) := by
      calc
        _ ≤ (3*b n)^m := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = _ := by rw [hbn, mul_pow, mul_pow, Real.rpow_mul_natCast hPos.le]
    have hRoot : Real.sqrt ((1+b n)^q₀) ≤
        Real.sqrt ((2:ℝ)^q₀) * ((L n)^(ε*(q₀:ℝ)/2) * Real.sqrt ((R n)^q₀)) := by
      calc
        _ ≤ Real.sqrt ((2*b n)^q₀) :=
          Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) (by linarith) _)
        _ = _ := by
          rw [hbn, mul_pow, mul_pow, Real.sqrt_mul (by positivity : 0 ≤ (2:ℝ)^q₀),
            Real.sqrt_mul (by positivity : 0 ≤ ((L n)^ε)^q₀),
            ← Real.rpow_mul_natCast hPos.le, Real.sqrt_eq_rpow ((L n)^(ε*(q₀:ℝ))),
            ← Real.rpow_mul hPos.le]
          rw [show ε*(q₀:ℝ)*(1/2) = ε*(q₀:ℝ)/2 by ring]
    have hCost : B*((N n:ℝ)+1)*C n ≤ (L n)^ξ := by
      calc
        _ = B*(((N n:ℝ)+1)*C n) := mul_assoc _ _ _
        _ ≤ (L n)^(ξ/2) * (L n)^(ξ/2) :=
          mul_le_mul hBn hCn (by positivity) (Real.rpow_nonneg hPos.le _)
        _ = _ := by rw [← Real.rpow_add hPos, add_halves]
    refine ⟨add_nonneg hCap₀ hd₀, hP, ?_⟩
    calc
      _ ≤ ((3:ℝ)^m * ((L n)^(ε*(m:ℝ)) * (R n)^m)) *
          (((N n:ℝ)+1)*C n*D n*((L n)⁻¹)^q₀ *
            (Real.sqrt ((2:ℝ)^q₀) * ((L n)^(ε*(q₀:ℝ)/2) * Real.sqrt ((R n)^q₀)))) :=
        mul_le_mul hPower (hNorm.trans (mul_le_mul_of_nonneg_left hRoot (by positivity)))
          (norm_nonneg _) (by positivity)
      _ = (B*((N n:ℝ)+1)*C n) *
          ((L n)^(ε*(m:ℝ)) * (R n)^m *
            ((L n)^(ε*(q₀:ℝ)/2) * ((L n)⁻¹)^q₀ * Real.sqrt ((R n)^q₀) * D n)) := by
        dsimp [B]
        ring
      _ ≤ (L n)^ξ * ((L n)^(ε*(m:ℝ)) * (R n)^m *
            ((L n)^(ε*(q₀:ℝ)/2) * ((L n)⁻¹)^q₀ * Real.sqrt ((R n)^q₀) * D n)) :=
        mul_le_mul_of_nonneg_right hCost (by positivity)
      _ = _ := by
        dsimp only [price]
        rw [Real.rpow_add hPos]
        ring
  refine ⟨(hPriced 0 1 zero_lt_one).mono (fun _ hn => hn.2.1), ?_, ?_⟩
  · intro ξ hξ
    exact (hPriced 0 ξ hξ).mono fun _ hn => by
      simpa only [pow_zero, Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul] using hn.2.2
  · intro m ξ hξ
    filter_upwards [hPriced m ξ hξ] with n hn
    have hE : (E).nonnegative := ((S).energyScale c.quantum).nonnegative
    have hLaw : ∀ᵐ e ∂(E).law (w n), e ≤ b n+d n := by
      conv in (E).law (w n) => rw [← hn.2.1, projLaw E measurableSet_Iic]
      exact ae_restrict_mem measurableSet_Iic
    obtain ⟨y, hy, hyNorm⟩ := positivePower_of_upper_support E hE (Nat.cast_nonneg m) hn.1 hLaw
    rw [Real.rpow_natCast, ← add_assoc] at hyNorm
    exact ⟨y, hy, hyNorm.trans hn.2.2⟩

end QG.Scalar.Fields
