import QG.Scalar.Measurements.Stations.Pulses.StationMomentGrade
import QG.Scalar.Measurements.Stations.Pulses.StationMomentBracket

/-! Dense even grades, linear growth, and symmetry for the raw quadratic. -/

noncomputable section
open scoped Classical Matrix InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

variable {ι : Type} [Fintype ι] {H : Hilbert}

theorem stationMomentGrowth (T : Columns H (ι → ℕ))
    (R : ι × Bool → Module.End ℂ H.E)
    (h : StationMomentLadder (fun n => T.V n) R)
    (hs : ∀ i v, v ∈ stationMomentCore (fun n => T.V n) →
      ∀ z ∈ stationMomentCore (fun n => T.V n), ⟪R i v,z⟫_ℂ = ⟪v,R i z⟫_ℂ)
    (M : Matrix (ι × Bool) (ι × Bool) ℝ) (hM : Mᵀ = M) :
    let D := fun n => stationMomentGrade T (2*n)
    let A := stationMomentRaw R M
    Monotone D ∧ Dense (⋃ n, (D n : Set H.E)) ∧
    (∀ n (v : H.E), v ∈ D n → A v ∈ D (n+1) ∧
      ‖A v‖ ≤ (8 * (∑ i, ∑ j, |M i j|)) * ((n:ℝ)+1) * ‖v‖) ∧
    ∀ n (v : H.E), v ∈ D n → ∀ z ∈ D n, ⟪A v,z⟫_ℂ = ⟪v,A z⟫_ℂ := by
  let D (n : ℕ) := stationMomentGrade T (2*n)
  let A := stationMomentRaw R M
  change Monotone D ∧ Dense (⋃ n, (D n : Set H.E)) ∧
    (∀ n (v : H.E), v ∈ D n → A v ∈ D (n+1) ∧
      ‖A v‖ ≤ (8 * (∑ i, ∑ j, |M i j|)) * ((n:ℝ)+1) * ‖v‖) ∧
    ∀ n (v : H.E), v ∈ D n → ∀ z ∈ D n, ⟪A v,z⟫_ℂ = ⟪v,A z⟫_ℂ
  obtain ⟨hmono, hcore, hstep⟩ := stationMomentGrade_bounds T R h
  have hinv (i : ι × Bool) (v : H.E) (hv : v ∈ stationMomentCore (fun n => T.V n)) :
      R i v ∈ stationMomentCore (fun n => T.V n) := by
    obtain ⟨m, hm⟩ := (hcore v).mp hv
    exact (hcore _).mpr ⟨m+1, (hstep i m v hm).1⟩
  have hraw (v : H.E) : A v = ∑ i, ∑ j, (M i j : ℂ) • R i (R j v) := by
    simp only [A, stationMomentRaw, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
  refine ⟨fun _ _ hmn => hmono (Nat.mul_le_mul_left 2 hmn), ?_, ?_, ?_⟩
  · have hspan : Submodule.span ℂ (⋃ n, Set.range (T.V n)) ≤
        stationMomentCore (fun n => T.V n) := by
      refine Submodule.span_le.mpr ?_
      intro v hv
      obtain ⟨n, z, rfl⟩ := Set.mem_iUnion.mp hv
      exact Submodule.subset_span ⟨(n,z), rfl⟩
    apply T.total.mono
    intro v hv
    obtain ⟨m, hm⟩ := (hcore v).mp (hspan hv)
    exact Set.mem_iUnion.mpr ⟨m, hmono (show m ≤ 2*m by omega) hm⟩
  · intro n v hv
    let B := Real.sqrt (2*((n:ℝ)+1))
    have hB : 0 ≤ B := Real.sqrt_nonneg _
    have hBsq : B^2 = 2*((n:ℝ)+1) := Real.sq_sqrt (by positivity)
    have hcoef {k : ℕ} (hk : k ≤ 2*n+1) : 2*Real.sqrt ((k:ℝ)+1) ≤ 2*B := by
      apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
      have hcast : (k:ℝ) ≤ ((2*n+1 : ℕ) : ℝ) := by exact_mod_cast hk
      push_cast at hcast
      linarith only [hcast]
    have hprod (i j : ι × Bool) : R i (R j v) ∈ D (n+1) ∧
        ‖R i (R j v)‖ ≤ 8 * ((n:ℝ)+1) * ‖v‖ := by
      obtain ⟨hj, hjbound⟩ := hstep j (2*n) v hv
      obtain ⟨hi, hibound⟩ := hstep i (2*n+1) (R j v) hj
      refine ⟨by simpa only [D, Nat.mul_succ] using hi, ?_⟩
      have hj' := hjbound.trans
        (mul_le_mul_of_nonneg_right (hcoef (show 2*n ≤ 2*n+1 by omega)) (norm_nonneg v))
      have hi' := hibound.trans (mul_le_mul_of_nonneg_right (hcoef le_rfl) (norm_nonneg (R j v)))
      calc
        _ ≤ (2*B)*‖R j v‖ := hi'
        _ ≤ (2*B)*((2*B)*‖v‖) := mul_le_mul_of_nonneg_left hj' (by positivity)
        _ = 4*B^2*‖v‖ := by ring
        _ = _ := by rw [hBsq]; ring
    rw [hraw]
    refine ⟨(D (n+1)).sum_mem fun i _ => (D (n+1)).sum_mem fun j _ =>
      (D (n+1)).smul_mem _ (hprod i j).1, ?_⟩
    calc
      _ ≤ ∑ i, ∑ j, ‖(M i j : ℂ) • R i (R j v)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ i, ∑ j, |M i j| * (8 * ((n:ℝ)+1) * ‖v‖) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hprod i j).2 (abs_nonneg _)
      _ = _ := by simp_rw [← Finset.sum_mul]; ring
  · intro n v hv z hz
    have hvc := (hcore v).mpr ⟨2*n, hv⟩
    have hzc := (hcore z).mpr ⟨2*n, hz⟩
    rw [hraw v, hraw z]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs i (R j v) (hinv j v hvc) z hzc, hs j v hvc (R i z) (hinv i z hzc)]
    rw [show M j i = M i j from congrFun (congrFun hM i) j]

end QG.Scalar.Measurements.Stations
