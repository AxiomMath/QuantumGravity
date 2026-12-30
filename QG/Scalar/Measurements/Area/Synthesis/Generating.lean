import QG.Scalar.Measurements.Area.Synthesis.Coherent
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! The actual number projections are the coefficients of the ordinary
exponential column on every complex line. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Geometry.NativeCoherentAnalytic
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

open private insert wave_insert single inner_insert coeff_valid coeff_diag coeff_norm_bound
  from QG.Scalar.Geometry.CalibrationNative.NativeCoherentAnalytic

variable {K : Hilbert} {h : ℝ}

private theorem occupation_insert (F : Fock K h) {f : Amp} (hf : Amplitude f) (n : ℕ) :
    F.number.P {(n : ℝ)} (F.expVec f) =
      insert (sectors F) (coeff_valid (fun _ : Fin n => hf)) := by
  apply (sectors F).ext
  intro j
  filter_upwards [F.count {(n : ℝ)} (measurableSet_singleton _) j (F.expVec f),
    F.exponential f hf j, wave_insert (sectors F) (m := j) (coeff_valid (fun _ : Fin n => hf))]
    with k hP hExp hInsert
  change F.wave j (F.number.P {(n : ℝ)} (F.expVec f)) k = _
  rw [hP, hInsert, hExp, mem_singleton_iff, Nat.cast_inj, coeff_diag]
  by_cases hj : j = n
  · subst j
    simp [single]
  · simp [single, hj, Ne.symm hj]

private theorem occupation_norm_le (F : Fock K h) {f : Amp} (hf : Amplitude f) (n : ℕ) :
    ‖F.number.P {(n : ℝ)} (F.expVec f)‖ ≤ (normAmp f)^n / Real.sqrt n.factorial := by
  rw [occupation_insert F hf]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    coeff_norm_bound (sectors F) (fun _ : Fin n => hf)

private theorem summable_pow_div_sqrt_factorial {c : ℝ} (hc : 0 ≤ c) :
    Summable (fun n : ℕ => c^n / Real.sqrt n.factorial) := by
  apply summable_of_ratio_norm_eventually_le (r := (1/2 : ℝ)) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_ge (4*c^2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hs : 2*c ≤ Real.sqrt ((n:ℝ)+1) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    have hh : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    nlinarith only [hN, hh]
  have h2 : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  have hF : 0 < Real.sqrt (n.factorial : ℝ) := Real.sqrt_pos.2 (by positivity)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.sqrt_mul (by positivity), pow_succ]
  calc
    _ = (c^n / Real.sqrt n.factorial) * (c / Real.sqrt ((n:ℝ)+1)) := by
      rw [div_mul_div_comm, mul_comm (Real.sqrt ((n:ℝ)+1))]
    _ ≤ (c^n / Real.sqrt n.factorial) * (1/2) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ h2).2 (by linarith)) (by positivity)
    _ = _ := mul_comm _ _

/-- The exponential column is the absolutely convergent sum of the
projected occupations with the scalar raised to the occupation degree. -/
theorem occupation_hasSum (F : Fock K h) {f : Amp} (hf : Amplitude f) (z : ℂ) :
    HasSum (fun n : ℕ => z^n • F.number.P {(n : ℝ)} (F.expVec f)) (F.expVec (z • f)) ∧
    Summable (fun n : ℕ => ‖z^n • F.number.P {(n : ℝ)} (F.expVec f)‖) := by
  let p (n : ℕ) := z^n • F.number.P {(n : ℝ)} (F.expVec f)
  have hNorm : Summable (fun n => ‖p n‖) := by
    refine (summable_pow_div_sqrt_factorial (c := ‖z‖ * normAmp f)
      (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => ?_)
    change ‖z^n • F.number.P {(n : ℝ)} (F.expVec f)‖ ≤ _
    rw [norm_smul, norm_pow, mul_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (occupation_norm_le F hf n) (pow_nonneg (norm_nonneg _) _)
  let _ : CompleteSpace K.E := K.complete
  refine ⟨?_, hNorm⟩
  have hs : HasSum p (∑' n, p n) := hNorm.of_norm.hasSum
  suffices hEq : (∑' n, p n) = F.expVec (z • f) from hEq ▸ hs
  apply ext_inner_left ℂ
  intro v
  apply (hs.map (innerSL ℂ v) (innerSL ℂ v).continuous).unique
  refine (F.inner v (F.expVec (z • f))).congr_fun fun n => ?_
  change ⟪v, z^n • F.number.P {(n : ℝ)} (F.expVec f)⟫_ℂ =
    sectorInner (F.wave n v) (F.wave n (F.expVec (z • f)))
  rw [sectorInner_congr EventuallyEq.rfl (F.exponential _ (amplitude_smul z hf) n),
    inner_smul_right, occupation_insert F hf, inner_insert, coeff_diag, exponential_scale,
    sector_smul_right]
  rfl

end QG.Scalar.Measurements.Area.Synthesis
