import QG.Scalar.Scattering.Collision.Generators.OrdinaryMeasuredExitLogJet
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitLogDerivative

/-! A summable majorant for the transported ordinary measured jets. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

open private ordinaryExitEnvelope from QG.Scalar.Scattering.Collision.Generators.OrdinaryMeasuredExitLogJet
open private exitSpinInclusion from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitLogDerivative
open private spinWeight spinWeight_pos spinWeight_eq physicalColumn_norm_le
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn

set_option maxHeartbeats 2200000 in
theorem exists_weightedOrdinaryMeasuredExitLogJet_majorant (A₀ : CollisionData) (k : ℕ)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      (∀ d, R d ≤ Real.exp (-2)) ∧
      ∀ α ≥ (0 : ℝ), ∃ B : ℕ → ℝ, Summable B ∧
        ∀ (A : CollisionData), A.χ = A₀.χ → (∀ d, A.R d ≤ R d) →
          ∀ (c : Constants) (n : ℕ) (x : ℝ) (hR : A.R (2+(2+n)) ≤ Real.exp (-2)),
            c.vertex * Real.exp (logMassOfLogCollision c x) < 1 →
            ‖(Real.exp (α*n) : ℂ) • exitSpinInclusion n
              (ordinaryMeasuredExitLogJet A c n k x hR)‖ ≤ B n := by
  choose C hC hEntry using fun n => exists_ordinaryMeasuredExitLogJet_bound A₀ n k
  let cap' (d : ℕ) := min (Real.exp 2 * cap d) 1
  obtain ⟨S,hSa,hSp,hSc,hRes⟩ := exists_ordinary_mass_ceilings (fun d => C (d-4)) cap'
    (fun d => (d-2)*d) (fun d => lt_min (mul_pos (Real.exp_pos _) (hcap d)) zero_lt_one)
  let R (d : ℕ) := Real.exp (-2) * S d
  have hES : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
  refine ⟨R, fun i j hij => mul_le_mul_of_nonneg_left (hSa hij) (Real.exp_nonneg _),
    fun d => mul_pos (Real.exp_pos _) (hSp d), ?_, ?_, ?_⟩
  · intro d
    calc
      R d ≤ Real.exp (-2) * (Real.exp 2 * cap d) :=
        mul_le_mul_of_nonneg_left ((hSc d).trans (min_le_left _ _)) (Real.exp_nonneg _)
      _ = cap d := by rw [← mul_assoc, hES, one_mul]
  · intro d
    exact (mul_le_mul_of_nonneg_left ((hSc d).trans (min_le_right _ _))
      (Real.exp_nonneg (-2))).trans_eq (mul_one _)
  intro α hα
  let θ := α + 2 * Real.log 10
  let B (n : ℕ) := 2 * ordinaryDegreeBudget 1 θ univ (n+4)
  have hBs : Summable B :=
    ((summable_nat_add_iff 4).2 (summable_ordinaryDegreeBudget zero_le_one θ univ)).mul_left 2
  refine ⟨B, hBs, ?_⟩
  intro A hχ hA c n x hR hz
  let z := c.vertex * Real.exp (logMassOfLogCollision c x)
  let J := ordinaryMeasuredExitLogJet A c n k x hR
  have hz₀ : 0 < z := mul_pos (vertex_pos c) (Real.exp_pos _)
  have hB (n : ℕ) : 0 ≤ B n := mul_nonneg (by norm_num) (ordinaryDegreeBudget_nonneg zero_le_one θ univ _)
  by_cases hJ : J = 0
  · change ‖(Real.exp (α*n) : ℂ) • exitSpinInclusion n J‖ ≤ B n
    rw [hJ, map_zero, smul_zero, norm_zero]
    exact hB n
  obtain ⟨hN, hSupport⟩ := (hEntry n A hχ hR c x).2 hJ
  have hzS : z < S (n+4) := by
    calc
      z < Real.exp 2 * A.R (2+(2+n)) := hSupport
      _ ≤ Real.exp 2 * R (n+4) :=
        mul_le_mul_of_nonneg_left (by simpa only [show 2+(2+n) = n+4 by omega] using hA (n+4))
          (Real.exp_nonneg _)
      _ = S (n+4) := by
        dsimp only [R]
        rw [← mul_assoc, mul_comm (Real.exp 2), hES, one_mul]
  have hℓ : 1 ≤ 1 + Real.log (1/z) := le_add_of_nonneg_right
    (Real.log_nonneg ((le_div_iff₀ hz₀).mpr (by simpa only [one_mul] using hz.le)))
  have hd : 5 ≤ n+4 ∧ n+4 ∈ (univ : Set ℕ) := ⟨by omega, mem_univ _⟩
  have hr := hRes (n+4) z hz₀ hzS
  rw [show n+4-4 = n by omega, show n+4-2 = n+2 by omega] at hr
  have he : z^(n+2) = z^(1/4 : ℝ) * z^((n+4 : ℕ)-2-1/4 : ℝ) := by
    rw [← Real.rpow_add hz₀, ← Real.rpow_natCast]
    push_cast
    congr 1
    ring
  have hpow : 0 ≤ ((n+4 : ℕ)-2-1/4 : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrp : z^((n+4 : ℕ)-2-1/4 : ℝ) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hz₀.le hz.le hpow
  have hJb : ‖J‖ ≤ Real.exp (-((n+4 : ℕ) : ℝ)^3) := by
    have h := (hEntry n A hχ hR c x).1
    change ‖J‖ ≤ C n * z^(n+2) * (max 1 (1+Real.log (1/z)))^((n+2)*(n+4)) at h
    refine h.trans ?_
    rw [max_eq_right hℓ, he, show C n * (z^(1/4 : ℝ) * z^((n+4 : ℕ)-2-1/4 : ℝ)) *
        (1+Real.log (1/z))^((n+2)*(n+4)) =
        (C n * z^(1/4 : ℝ) * (1+Real.log (1/z))^((n+2)*(n+4))) *
          z^((n+4 : ℕ)-2-1/4 : ℝ) by ring]
    exact (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hz₀.le _)).trans
      (mul_le_of_le_one_right (Real.exp_nonneg _) hrp)
  have hSpin : ‖exitSpinInclusion n J‖ ≤ spinWeight n * ‖J‖ :=
    physicalColumn_norm_le n ⟨(1,0), unitOccupationTotal_future⟩ J
  have hθ : 0 ≤ θ := add_nonneg hα (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  have hExp : Real.exp (α * (n : ℝ) + (2 * Real.log 10) * ((n+2 : ℕ) : ℝ)) ≤
      Real.exp (θ * ((n+4 : ℕ) : ℝ)) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ θ * ((n+2 : ℕ) : ℝ) := by
        unfold θ
        rw [add_mul]
        have hn : (n : ℝ) ≤ ((n+2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        exact add_le_add (mul_le_mul_of_nonneg_left hn hα) le_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hθ
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp (α*n) * (spinWeight n * ‖J‖) :=
      mul_le_mul_of_nonneg_left hSpin (Real.exp_nonneg _)
    _ = 2 * (Real.exp (α * (n : ℝ) + (2 * Real.log 10) * ((n+2 : ℕ) : ℝ)) * ‖J‖) := by
      rw [spinWeight_eq, Real.exp_add]
      ring
    _ ≤ 2 * (Real.exp (θ * ((n+4 : ℕ) : ℝ)) * Real.exp (-((n+4 : ℕ) : ℝ)^3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hExp hJb (norm_nonneg _) (Real.exp_nonneg _)) (by norm_num)
    _ = B n := by simp only [B, ordinaryDegreeBudget, ite_eq_left hd, Real.one_rpow, mul_one]; ring

end QG.Scalar.Scattering
