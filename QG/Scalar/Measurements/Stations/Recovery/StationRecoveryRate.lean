import QG.Scalar.Measurements.Stations.Pulses.StationCubicCount
import QG.Scalar.BlackHoles.Records.Memory.Conditional
import QG.Scalar.BlackHoles.Binding.Pressure.CovarianceEntropyComparison

/-! One positive rapid error for all marked and chronological tests,
including mutual information at the cubic message size. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Scalar.Records
open QG.Scalar.Binding.CovarianceEntropyComparison
open private geometricEntropyOfMean_le_four_sqrt from QG.Scalar.BlackHoles.Binding.Pressure.CovarianceEntropyComparison

set_option autoImplicit false

private theorem station_mixing_entropy {t : ℝ} (ht : 0 < t) :
    (1+t) * binaryEntropy (mixingWeight t) ≤ 4 * Real.sqrt t := by
  apply le_trans _ (geometricEntropyOfMean_le_four_sqrt ht.le)
  have hp : 0 < 1+t := by positivity
  rw [binaryEntropy, mixingWeight, show 1 - t/(1+t) = 1/(1+t) by field_simp; ring,
    entropyWeight, entropyWeight, Real.log_div ht.ne' hp.ne',
    Real.log_div one_ne_zero hp.ne', Real.log_one, geometricEntropyOfMean]
  field_simp
  exact le_of_eq (by ring)

theorem station_message_modulus {N : ℕ} (k : Scale N) {t : ℝ} (ht : 0 < t) :
    conditionalModulus (Module.finrank ℂ k.Message.E) t ≤
      2 * t * k.qubits + 8 * Real.sqrt t := by
  have hd : Module.finrank ℂ k.Message.E = Fintype.card k.Data :=
    finrank_euclideanSpace
  have hlog : Real.log (Fintype.card k.Data) ≤ k.qubits := by
    have h := stationData_bits k
    rw [log2, div_eq_iff (Real.log_pos (show (1:ℝ) < 2 by norm_num)).ne'] at h
    rw [h]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  rw [conditionalModulus,hd]
  apply add_le_add (mul_le_mul_of_nonneg_left hlog (by positivity))
  linarith only [station_mixing_entropy ht]

variable {N : ℕ → ℕ} {f g : ℕ → ℝ}

private theorem station_rapid_add (hf : rapid atTop (fun n => N n) f)
    (hg : rapid atTop (fun n => N n) g) :
    rapid atTop (fun n => N n) (fun n => f n + g n) := by
  intro p hp
  obtain ⟨A,hA,ha⟩ := hf p hp
  obtain ⟨B,hB,hb⟩ := hg p hp
  refine ⟨A+B,add_pos hA hB,?_⟩
  filter_upwards [ha,hb] with n hn hm
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add hn hm)

private theorem station_rapid_sqrt (hf : rapid atTop (fun n => N n) f)
    (a : ℝ) (ha : 0 < a) :
    rapid atTop (fun n => N n) (fun n => a * Real.sqrt |f n|) := by
  intro p hp
  obtain ⟨A,hA,h⟩ := hf (2*p) (by positivity)
  refine ⟨a * Real.sqrt A,by positivity,?_⟩
  filter_upwards [h] with n hn
  rw [show -(2*p) = -p * (2:ℕ) by push_cast; ring,
    Real.rpow_mul_natCast (Nat.cast_nonneg _), abs_of_nonneg (sq_nonneg ((N n:ℝ) ^ (-p)))] at hn
  have hs := Real.sqrt_le_sqrt hn
  rw [Real.sqrt_mul hA.le, Real.sqrt_sq_eq_abs] at hs
  rw [abs_of_nonneg (by positivity : 0 ≤ a * Real.sqrt |f n|), mul_assoc]
  exact mul_le_mul_of_nonneg_left hs ha.le

private theorem station_rapid_cubic (hN : Tendsto N atTop atTop)
    (k : ∀ n, Scale (N n)) {C : ℝ} (hC : 0 < C)
    (hk : ∀ n, ((k n).qubits : ℝ) ≤ C * (N n : ℝ)^3)
    (hf : rapid atTop (fun n => N n) f) :
    rapid atTop (fun n => N n) (fun n => 2 * f n * (k n).qubits) := by
  intro p hp
  obtain ⟨A,hA,h⟩ := hf (p+3) (by positivity)
  refine ⟨2*A*C,by positivity,?_⟩
  filter_upwards [h,hN.eventually_gt_atTop 0] with n hn hpos
  have hn' : 0 < (N n:ℝ) := by exact_mod_cast hpos
  have hq : |((k n).qubits:ℝ)| = (k n).qubits := abs_of_nonneg (Nat.cast_nonneg _)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), hq]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hn zero_le_two)
    (hk n) (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [abs_of_nonneg (Real.rpow_nonneg hn'.le _), abs_of_nonneg (Real.rpow_nonneg hn'.le _)]
  have he : (N n:ℝ) ^ (-(p+3)) * (N n:ℝ)^3 = (N n:ℝ)^(-p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn']
    congr 1
    push_cast
    ring
  exact le_of_eq (by rw [← he]; ring)

/-- The same positive slack covers the Bell and raw error, its
square-root comparison and all finite accessible leakage tests.
The bound is uniform in the scale and realization above threshold. -/
theorem station_recovery_envelope (hN : Tendsto N atTop atTop)
    (k : ∀ n, Scale (N n)) {C : ℝ} (hC : 0 < C)
    (hk : ∀ n, ((k n).qubits : ℝ) ≤ C * (N n : ℝ)^3)
    (hf : rapid atTop (fun n => N n) f) :
    ∃ t δ : ℕ → ℝ, rapid atTop (fun n => N n) δ ∧
      ∀ n, 0 < t n ∧ |f n| ≤ t n ∧ 32 * Real.sqrt |f n| ≤ t n ∧
        t n ≤ δ n ∧ conditionalModulus (Module.finrank ℂ (k n).Message.E) (t n) ≤ δ n := by
  let slack (n : ℕ) := (max 1 (N n:ℝ)) ^ (-(N n:ℝ))
  have hs (n : ℕ) : 0 < slack n := Real.rpow_pos_of_pos (by positivity) _
  have hslack : rapid atTop (fun n => N n) slack := by
    intro p _
    refine ⟨1,zero_lt_one,?_⟩
    have ht : Tendsto (fun n => (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
    filter_upwards [ht.eventually_ge_atTop 1,ht.eventually_ge_atTop p] with n h1 hp
    rw [one_mul, abs_of_pos (hs n), abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    unfold slack
    rw [max_eq_right h1]
    exact Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hp)
  have habs : rapid atTop (fun n => N n) (fun n => |f n|) := by
    simpa only [rapid,big,abs_abs] using hf
  let t (n : ℕ) := slack n + |f n| + 32 * Real.sqrt |f n|
  have ht : rapid atTop (fun n => N n) t :=
    station_rapid_add (station_rapid_add hslack habs) (station_rapid_sqrt hf _ (by norm_num))
  let δ (n : ℕ) := t n + 2 * t n * (k n).qubits + 8 * Real.sqrt |t n|
  refine ⟨t,δ,station_rapid_add (station_rapid_add ht (station_rapid_cubic hN k hC hk ht))
    (station_rapid_sqrt ht _ (by norm_num)),?_⟩
  intro n
  have htn : 0 < t n := by unfold t; have := hs n; positivity
  refine ⟨htn, ?_, ?_, ?_, (station_message_modulus (k n) htn).trans ?_⟩
  · exact (le_add_of_nonneg_left (hs n).le).trans (le_add_of_nonneg_right (by positivity))
  · exact le_add_of_nonneg_left (add_nonneg (hs n).le (abs_nonneg _))
  · exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · unfold δ
    rw [abs_of_pos htn, add_assoc]
    exact le_add_of_nonneg_left htn.le

end QG.Scalar.Measurements.Stations
