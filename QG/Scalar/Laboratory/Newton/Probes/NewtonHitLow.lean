import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoad
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayCountFlight

/-! Low-count inputs have rapid count tails after both partial rotations. -/

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open private colour_count_error_mono from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoad
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The count tail of a column initially on a fixed count cut decays
at every fixed order, uniformly in both colours and both signed times. -/
theorem newton_hit_low {c : Constants} (D : Bool → NewtonLocalGroup c) (q k : ℕ) :
    ∀ᶠ B : ℝ in atTop, ∀ (i j : Bool) {t s : ℝ},
      |t| ≤ c.hbar⁻¹ → |s| ≤ c.hbar⁻¹ →
      ∀ (v : completedHilbert.E), finiteCount (base c) k v →
        let w := (D j).flow s ((D i).flow t v)
        let A : Spectrum completedHilbert := (base c).F.number
        ‖w - A.P (Iic B) w‖ ≤ (B^q)⁻¹ * ‖v‖ := by
  choose J hFlight using fun i => newton_ray_count_flight c (D i).stone (D i).nonneg
    (inv_pos.mpr c.quantum)
  let K := max (J false) (J true)
  have hJK (i : Bool) : J i ≤ K := by
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hK : 1 ≤ K := (hFlight false).1.trans (hJK false)
  have hK₀ : (0 : ℝ) < K := by exact_mod_cast (Nat.succ_le_iff.mp hK)
  let scale := (K : ℝ)^2
  have hScale : 0 < scale := sq_pos_of_pos hK₀
  let β := Real.log 2 / (2*scale)
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hDecay : Tendsto (fun B : ℝ => (2*(K:ℝ)) * Real.exp (-β*B) * B^q) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, mul_zero, zero_mul, mul_comm, mul_left_comm, mul_assoc] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q : ℝ) β hβ).const_mul (2*(K:ℝ))
  filter_upwards [eventually_ge_atTop (2 * ((k:ℝ) + 1) * scale), hDecay.eventually_le_const zero_lt_one]
    with B hLarge hExp
  intro i j t s ht hs v hv w A
  let n := ⌈B/(2*scale)⌉₊
  let m := J i * n
  have hB₀ : 0 < B := (by positivity : 0 < 2 * ((k:ℝ) + 1) * scale).trans_le hLarge
  have hnLower : B/(2*scale) ≤ (n : ℝ) := Nat.le_ceil _
  have hnUpper : (n : ℝ) ≤ B/(2*scale)+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hn : k ≤ n := by
    have h : (k:ℝ) ≤ B/(2*scale) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [hLarge, hScale])
    exact_mod_cast h.trans hnLower
  have hnm : n ≤ m := by
    simpa only [one_mul] using Nat.mul_le_mul_right n (hFlight i).1
  have hCutoff : ((J j*m : ℕ) : ℝ) ≤ B := calc
    _ ≤ ((K*(K*n) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul (hJK j) (Nat.mul_le_mul_right n (hJK i))
    _ = scale * (n : ℝ) := by dsimp only [scale]; push_cast; ring
    _ ≤ scale * (B/(2*scale)+1) := mul_le_mul_of_nonneg_left hnUpper hScale.le
    _ = B/2 + scale := by field_simp
    _ ≤ B := by
      linarith only [hLarge, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hScale.le]
  have hPower : (1/2 : ℝ)^n ≤ Real.exp (-β*B) := calc
    _ = Real.exp (-(n : ℝ)*Real.log 2) := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), ← inv_pow, one_div]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hnLower hLog.le
      rw [show -β*B = -(B/(2*scale)*Real.log 2) by dsimp only [β]; ring]
      linarith only [h]
  have hRate : (2*(K:ℝ)) * (1/2 : ℝ)^n ≤ (B^q)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hPower (by positivity)).trans ?_
    rw [← one_div, le_div_iff₀ (pow_pos hB₀ q)]
    exact hExp
  have rows (k : Bool) (r : ℕ) (z : completedHilbert.E) (hz : finiteCount (base c) r z) :
      ∃ y, Graph (D k).generator.operator z y ∧ finiteCount (base c) (r+1) y ∧
        ‖y‖ ≤ (D k).C * ((r:ℝ)+1) * ‖z‖ :=
    ⟨(D k).row r z, ((D k).step r z hz).1, (D k).raises r z hz, ((D k).step r z hz).2⟩
  let x := (D i).flow t v
  let x₀ := A.P (Iic (m : ℝ)) x
  let y := (D j).flow s x₀
  let cutoff : ℝ := ((J j*m : ℕ) : ℝ)
  let Q := A.P (Ioi cutoff)
  have hx₀ : finiteCount (base c) m x₀ := by
    have h := A.inter (Iic (m : ℝ)) (Iic (m : ℝ)) measurableSet_Iic measurableSet_Iic
    rw [inter_self] at h
    exact (DFunLike.congr_fun h x).symm
  have hxNorm : ‖x₀‖ ≤ ‖v‖ :=
    ((fromSpectral A).toEvents.contract measurableSet_Iic x).trans_eq (((D i).flow t).norm_map v)
  have hFirst : ‖x - x₀‖ ≤ (K : ℝ) * (1/2 : ℝ)^n * ‖v‖ := calc
    _ ≤ (J i : ℝ) * (1/2 : ℝ)^n * ‖v‖ :=
      (hFlight i).2 n (fun r _ => rows i r) ht (finiteCount_mono hn hv)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hJK i)) (by positivity)) (norm_nonneg _)
  have hSecond : ‖y - A.P (Iic cutoff) y‖ ≤ (K : ℝ) * (1/2 : ℝ)^n * ‖v‖ := calc
    _ ≤ (J j : ℝ) * (1/2 : ℝ)^m * ‖x₀‖ :=
      (hFlight j).2 m (fun r _ => rows j r) hs hx₀
    _ ≤ _ := mul_le_mul
      (mul_le_mul (Nat.cast_le.mpr (hJK j))
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm) (by positivity) (Nat.cast_nonneg K))
      hxNorm (norm_nonneg _) (by positivity)
  have hQ (z : completedHilbert.E) : z - A.P (Iic cutoff) z = Q z := by
    change z - A.P (Iic cutoff) z = A.P (Ioi cutoff) z
    rw [← compl_Iic, sub_eq_iff_eq_add, add_comm]
    exact (outer_projection_compl A measurableSet_Iic z).symm
  have hSplit : Q w = Q ((D j).flow s (x-x₀)) + Q y := by
    change Q ((D j).flow s x) = _
    rw [← map_add, ← map_add, sub_add_cancel]
  calc
    _ ≤ ‖w - A.P (Iic cutoff) w‖ := colour_count_error_mono A hCutoff w
    _ = ‖Q ((D j).flow s (x-x₀)) + Q y‖ := by rw [hQ, hSplit]
    _ ≤ ‖x-x₀‖ + ‖y - A.P (Iic cutoff) y‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ((congrArg norm (hQ y)).symm.le))
      exact ((fromSpectral A).toEvents.contract measurableSet_Ioi _).trans_eq
        (((D j).flow s).norm_map _)
    _ ≤ (2*(K:ℝ)) * (1/2 : ℝ)^n * ‖v‖ := by linarith only [hFirst, hSecond]
    _ ≤ _ := mul_le_mul_of_nonneg_right hRate (norm_nonneg _)

end QG.Scalar.Laboratory
