import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoad
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayCountFlight

/-! Quadratic count cutoffs along the two local partial flights. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open private colour_count_error_mono from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoad
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A common quadratic count cutoff works along either partial flight,
including after the signed first factor at the second entrance. -/
theorem newton_ray_count_pair {c : Constants} (D : Bool → NewtonLocalGroup c)
    {A : ℝ} (hA : 0 < A) :
    ∃ K > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      let N : Spectrum completedHilbert := (base c).F.number
      ∀ u : completedHilbert.E, ‖u‖ ≤ 1 →
        ‖u - N.P (Iic (A*L^2)) u‖ ≤ (L^8)⁻¹ →
        ∀ i : Bool,
          let x := if i then (D false).flow (-1/c.hbar) u else u
          ∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ →
            let y := (D i).flow t x
            ‖y - N.P (Iic (⌈K*L^2⌉₊ : ℝ)) y‖ ≤ 3 * (L^8)⁻¹ := by
  choose J hFlight using fun i => newton_ray_count_flight c (D i).stone (D i).nonneg
    (inv_pos.mpr c.quantum)
  let B := max (J false) (J true)
  have hJB (i : Bool) : J i ≤ B := by
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hB : 1 ≤ B := (hFlight false).1.trans (hJB false)
  let K := (B : ℝ)^2 * (A+1)
  have hK : 0 < K := mul_pos (sq_pos_of_pos (by exact_mod_cast (Nat.succ_le_iff.mp hB)))
    (by positivity)
  let N : Spectrum completedHilbert := (base c).F.number
  let tail (r : ℝ) (z : completedHilbert.E) := ‖z - N.P (Iic r) z‖
  have hTail (r : ℝ) (z : completedHilbert.E) : z - N.P (Iic r) z = N.P (Ioi r) z := by
    rw [← compl_Iic, sub_eq_iff_eq_add, add_comm]
    exact (outer_projection_compl N measurableSet_Iic z).symm
  have hStep (i : Bool) (n : ℕ) (z : completedHilbert.E) (hz : ‖z‖ ≤ 1)
      {t : ℝ} (ht : |t| ≤ c.hbar⁻¹) :
      tail ((B*n : ℕ) : ℝ) ((D i).flow t z) ≤ tail (n : ℝ) z + (B : ℝ) * (1/2 : ℝ)^n := by
    let w := N.P (Iic (n : ℝ)) z
    let a := (D i).flow t z
    let a₀ := (D i).flow t w
    let Q := N.P (Ioi ((J i*n : ℕ) : ℝ))
    have hw : finiteCount (base c) n w := by
      have h := N.inter (Iic (n : ℝ)) (Iic (n : ℝ)) measurableSet_Iic measurableSet_Iic
      rw [inter_self] at h
      exact (DFunLike.congr_fun h z).symm
    have hwNorm : ‖w‖ ≤ 1 := ((fromSpectral N).toEvents.contract measurableSet_Iic z).trans hz
    have hCut := (hFlight i).2 n
      (fun m _ v hv => ⟨(D i).row m v, ((D i).step m v hv).1, (D i).raises m v hv,
        ((D i).step m v hv).2⟩) ht hw
    have hQ : ‖Q a₀‖ ≤ (B : ℝ) * (1/2 : ℝ)^n := calc
      _ = ‖a₀ - N.P (Iic ((J i*n : ℕ) : ℝ)) a₀‖ := by rw [hTail]
      _ ≤ (J i : ℝ) * (1/2 : ℝ)^n * ‖w‖ := hCut
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hJB i)) (by positivity))
          hwNorm (norm_nonneg _) (by positivity)
    have hDiff : ‖Q (a - a₀)‖ ≤ tail (n : ℝ) z := calc
      _ ≤ ‖a - a₀‖ := (fromSpectral N).toEvents.contract measurableSet_Ioi _
      _ = _ := by dsimp only [a, a₀, tail, w]; rw [← map_sub, LinearIsometryEquiv.norm_map]
    have hSplit : Q a = Q (a - a₀) + Q a₀ := by rw [← map_add, sub_add_cancel]
    calc
      _ ≤ tail ((J i*n : ℕ) : ℝ) a :=
        colour_count_error_mono N (Nat.cast_le.mpr (Nat.mul_le_mul_right n (hJB i))) _
      _ = ‖Q a‖ := by dsimp only [tail]; rw [hTail]
      _ ≤ _ := by rw [hSplit]; exact (norm_add_le _ _).trans (add_le_add hDiff hQ)
  let b := A * Real.log 2
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < b := mul_pos hA hLog
  have hExp : Tendsto (fun L : ℝ => (B : ℝ) * Real.exp (-b*L) * L^8) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, mul_zero, mul_comm, mul_left_comm, mul_assoc] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((8 : ℕ) : ℝ) b hb).const_mul (B : ℝ)
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hExp.eventually_le_const zero_lt_one]
    with L hL hLarge
  intro N' u hu huTail i x t ht y
  let n := ⌈A*L^2⌉₊
  let m := B*n
  let δ := (L^8)⁻¹
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hN : A*L^2 ≤ (n : ℝ) := Nat.le_ceil _
  have hNM : n ≤ m := by simpa only [m, one_mul] using Nat.mul_le_mul_right n hB
  have hRate : (B : ℝ)*(1/2 : ℝ)^n ≤ δ := calc
    _ = (B : ℝ)*Real.exp (-(n : ℝ)*Real.log 2) := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), ← inv_pow, one_div]
    _ ≤ (B : ℝ)*Real.exp (-b*L) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
      have hAL : A*L ≤ (n : ℝ) :=
        (mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by decide)) hA.le).trans hN
      dsimp only [b]
      nlinarith only [mul_le_mul_of_nonneg_right hAL hLog.le]
    _ ≤ δ := by
      dsimp only [δ]
      rw [← one_div, le_div_iff₀ (pow_pos (zero_lt_one.trans_le hL) 8)]
      exact hLarge
  have hBigRate : (B : ℝ)*(1/2 : ℝ)^m ≤ δ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hNM)
      (Nat.cast_nonneg _)).trans hRate
  have hInput : tail (n : ℝ) u ≤ δ := (colour_count_error_mono N hN u).trans huTail
  have hTime : |-1 / c.hbar| ≤ c.hbar⁻¹ := by
    simpa only [abs_div, abs_neg, abs_one, abs_of_pos c.quantum, one_div] using
      (le_rfl : c.hbar⁻¹ ≤ c.hbar⁻¹)
  have hxNorm : ‖x‖ ≤ 1 := by
    cases i
    · exact hu
    · exact ((D false).flow (-1/c.hbar)).norm_map u ▸ hu
  have hxTail : tail (m : ℝ) x ≤ 2*δ := by
    cases i
    · have h := (colour_count_error_mono N (Nat.cast_le.mpr hNM) u).trans hInput
      change tail (m : ℝ) u ≤ 2*δ
      linarith only [h, hδ]
    · have h := hStep false n u hu hTime
      change tail (m : ℝ) ((D false).flow (-1/c.hbar) u) ≤ 2*δ
      linarith only [h, hInput, hRate]
  have hyTail : tail ((B*m : ℕ) : ℝ) y ≤ 3*δ := by
    have h := hStep i m x hxNorm ht
    change tail ((B*m : ℕ) : ℝ) ((D i).flow t x) ≤ 3*δ
    linarith only [h, hxTail, hBigRate]
  have hRounded : ((B*m : ℕ) : ℝ) ≤ (⌈K*L^2⌉₊ : ℝ) := calc
    _ = (B : ℝ)^2 * n := by dsimp only [m]; push_cast; ring
    _ ≤ K*L^2 := by
      dsimp only [K]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        (n : ℝ) ≤ A*L^2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        _ ≤ (A+1)*L^2 := by
          rw [add_mul, one_mul]
          exact add_le_add le_rfl (one_le_pow₀ hL)
    _ ≤ _ := Nat.le_ceil _
  exact (colour_count_error_mono N hRounded y).trans hyTail

end QG.Scalar.Laboratory
