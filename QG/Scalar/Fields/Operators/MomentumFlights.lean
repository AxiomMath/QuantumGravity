import QG.Scalar.Fields.Operators.FreeFlightDerivative
import QG.Boson.AmpSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Reconstruction by two free transports of real momentum data. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate Topology

namespace QG.Scalar.Fields
open ScalarModel Boson

private def flightAngle (δ : ℝ) (k : Space3) : ℝ := δ * ‖k‖

/-- Distinct dates give a nonzero momentum reconstruction determinant off a
countable family of Lebesgue-null spheres. -/
theorem ae_sin_flightAngle_ne_zero {δ : ℝ} (hδ : δ ≠ 0) :
    ∀ᵐ k : Space3 ∂volume, Real.sin (δ * ‖k‖) ≠ 0 := by
  apply ae_iff.mpr
  let S (n : ℤ) := Metric.sphere (0 : Space3) ((n : ℝ) * Real.pi / δ)
  refine measure_mono_null ?_ (measure_iUnion_null (s := S) fun n => volume.addHaar_sphere 0 _)
  intro k hk
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp (not_ne_iff.mp hk)
  apply mem_iUnion.mpr
  refine ⟨n, ?_⟩
  change k ∈ Metric.sphere 0 _
  rw [Metric.mem_sphere, dist_zero_right, eq_div_iff hδ, mul_comm]
  exact hn.symm

private theorem amplitude_scaled_at_momentum {y : Amp} (hy : Amplitude y)
    {m : Space3 → ℂ} (hm : Measurable m) {C : ℝ} (hC : ∀ k, ‖m k‖ ≤ C) :
    Amplitude (fun k => m k • y k) := by
  refine ⟨fun i => (hy.1 i).of_le_mul (c := C) (hm.aestronglyMeasurable.mul (hy.1 i).aestronglyMeasurable)
    (Eventually.of_forall fun k => ?_), ?_⟩
  · dsimp only
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)
  · exact hy.2.mono fun k hk => screen_smul (m k) hk

private def goodFrequencies (δ : ℝ) (N : ℕ) : Set Space3 :=
  {k | Real.sin (flightAngle δ k) ≠ 0 ∧ |Real.sin (flightAngle δ k)|⁻¹ ≤ (N : ℝ)}

private theorem goodFrequencies_measurable (δ : ℝ) (N : ℕ) :
    MeasurableSet (goodFrequencies δ N) := by
  have hm : Measurable (fun k : Space3 => Real.sin (flightAngle δ k)) := by
    unfold flightAngle
    fun_prop
  exact (measurableSet_eq_fun hm measurable_const).compl.inter
    (measurableSet_le hm.abs.inv measurable_const)

private theorem goodFrequencies_neg (δ : ℝ) (N : ℕ) (k : Space3) :
    -k ∈ goodFrequencies δ N ↔ k ∈ goodFrequencies δ N := by
  simp [goodFrequencies, flightAngle]

private def momentumFactor (δ : ℝ) (N : ℕ) (k : Space3) : ℂ :=
  if k ∈ goodFrequencies δ N then Complex.I / (2 * Real.sin (flightAngle δ k)) else 0

private theorem momentumFactor_measurable (δ : ℝ) (N : ℕ) : Measurable (momentumFactor δ N) := by
  unfold momentumFactor
  apply Measurable.ite (goodFrequencies_measurable δ N) _ measurable_const
  unfold flightAngle
  fun_prop

private theorem momentumFactor_bound (δ : ℝ) (N : ℕ) (k : Space3) :
    ‖momentumFactor δ N k‖ ≤ (N : ℝ) / 2 := by
  by_cases hk : k ∈ goodFrequencies δ N
  · rw [momentumFactor, ite_eq_left hk, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, ← inv_eq_one_div, mul_inv, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hk.2 (by norm_num)
  · rw [momentumFactor, ite_eq_right hk, norm_zero]
    positivity

private theorem amplitude_indicator {y : Amp} (hy : Amplitude y) {S : Set Space3}
    (hS : MeasurableSet S) : Amplitude (S.indicator y) := by
  refine ⟨fun i => ?_, hy.2.mono fun k hk => ?_⟩
  · convert (hy.1 i).indicator (s := S) hS.nullMeasurableSet using 1
    funext k
    by_cases hk : k ∈ S <;> simp [hk]
  · by_cases hm : k ∈ S
    · rwa [indicator_of_mem hm]
    · rw [indicator_of_notMem hm]
      exact screen_zero k

private theorem flight_exp_diff (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ)) =
      -2 * (Real.sin θ : ℂ) * Complex.I := by
  rw [show -Complex.I * (θ : ℂ) = (-(θ : ℂ)) * Complex.I by ring,
    mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
  ring

private theorem flight_add (t : ℝ) (u v : Amp) :
    freeFlight t (u + v) = freeFlight t u + freeFlight t v := by
  funext k i
  simp [freeFlight, mul_add]

private theorem flight_realMate (t : ℝ) (y : Amp) :
    realMate (freeFlight t y) = freeFlight (-t) (realMate y) := by
  funext k i
  simp [realMate, freeFlight, ← Complex.exp_conj, mul_comm Complex.I]

private theorem realMate_sub (y z : Amp) : realMate (y - z) = realMate y - realMate z := by
  funext k i
  simp [realMate]

private theorem momentum_reconstruct_cut (δ : ℝ) (N : ℕ) {u : Amp} (hu : Amplitude u) :
    ∃ p q : Amp, Amplitude p ∧ Amplitude q ∧ realMate p = -p ∧ realMate q = -q ∧
      (TensorOnly u → TensorOnly p ∧ TensorOnly q) ∧
      freeFlight δ p + q = (goodFrequencies δ N).indicator u := by
  let p : Amp := fun k => momentumFactor δ N k • (u + realMate u) k
  let q := (goodFrequencies δ N).indicator u - freeFlight δ p
  have hp : Amplitude p := amplitude_scaled_at_momentum (amplitude_add hu (mate_valid hu))
    (momentumFactor_measurable δ N) (momentumFactor_bound δ N)
  have hpr : realMate p = -p := by
    funext k i
    by_cases hk : k ∈ goodFrequencies δ N
    · have hk' := (goodFrequencies_neg δ N k).mpr hk
      simp only [p, realMate, Pi.smul_apply, Pi.add_apply, smul_eq_mul, momentumFactor,
        ite_eq_left hk, ite_eq_left hk', flightAngle, norm_neg, map_mul, map_div₀, map_ofNat,
        Complex.conj_I, Complex.conj_ofReal, neg_neg, map_add, Complex.conj_conj,
        Pi.neg_apply]
      ring
    · have hk' := mt (goodFrequencies_neg δ N k).mp hk
      simp [p, realMate, momentumFactor, hk, hk']
  have hqr : realMate q = -q := by
    dsimp only [q]
    rw [realMate_sub, flight_realMate, hpr]
    funext k i
    by_cases hk : k ∈ goodFrequencies δ N
    · have hk' := (goodFrequencies_neg δ N k).mpr hk
      simp only [realMate, Pi.sub_apply, indicator_of_mem hk, indicator_of_mem hk',
        freeFlight, Pi.neg_apply, mul_neg, neg_mul, Complex.ofReal_neg, mul_neg, neg_neg]
      rw [show -(Complex.I * ((δ * ‖k‖ : ℝ) : ℂ)) =
        -Complex.I * ((δ * ‖k‖ : ℝ) : ℂ) by ring]
      change conj (u (-k) i) - -(Complex.exp (Complex.I * (flightAngle δ k : ℂ)) * p k i) =
        -(u k i - Complex.exp (-Complex.I * (flightAngle δ k : ℂ)) * p k i)
      have hh : (Complex.exp (-Complex.I * (flightAngle δ k : ℂ)) -
          Complex.exp (Complex.I * (flightAngle δ k : ℂ))) * p k i =
          u k i + realMate u k i := by
        rw [flight_exp_diff]
        dsimp [p]
        rw [momentumFactor, ite_eq_left hk]
        have hs : (Real.sin (flightAngle δ k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.1
        field_simp [hs]
        ring_nf
        simp [pow_two, Complex.I_mul_I, mul_comm]
      unfold realMate at hh
      linear_combination -hh
    · have hk' := mt (goodFrequencies_neg δ N k).mp hk
      simp [realMate, freeFlight, p, momentumFactor, hk, hk']
  refine ⟨p, q, hp, amplitude_sub (amplitude_indicator hu (goodFrequencies_measurable δ N))
    (freeFlight_valid δ hp), hpr, hqr, ?_, ?_⟩
  · intro ht
    have hm : TensorOnly (realMate u) := by
      filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae ht] with k hk
      simp [realMate, hk]
    constructor
    · filter_upwards [ht, hm] with k h₁ h₂
      simp [p, h₁, h₂]
    · filter_upwards [ht, hm] with k h₁ h₂
      by_cases hk : k ∈ goodFrequencies δ N <;> simp [q, p, freeFlight, hk, h₁, h₂]
  · exact add_sub_cancel _ _

private theorem goodFrequencies_eventually {δ : ℝ} (hδ : δ ≠ 0) :
    ∀ᵐ k : Space3 ∂volume, ∀ᶠ N : ℕ in atTop, k ∈ goodFrequencies δ N := by
  filter_upwards [ae_sin_flightAngle_ne_zero hδ] with k hk
  obtain ⟨N, hN⟩ := exists_nat_gt |Real.sin (flightAngle δ k)|⁻¹
  filter_upwards [eventually_ge_atTop N] with n hn
  exact ⟨hk, hN.le.trans (by exact_mod_cast hn)⟩

private theorem goodFrequencies_norm_limit {δ : ℝ} (hδ : δ ≠ 0) {y : Amp}
    (hy : Amplitude y) :
    Tendsto (fun N => normAmp ((goodFrequencies δ N).indicator y - y)) atTop (𝓝 0) := by
  let error (N : ℕ) : Amp := (goodFrequencies δ N).indicator y - y
  let energy (z : Amp) (k : Space3) : ℂ := ∑ a, conj (z k a) * z k a
  have hInt (N : ℕ) : Integrable (energy (error N)) volume := by
    have hE := amplitude_sub (amplitude_indicator hy (goodFrequencies_measurable δ N)) hy
    exact amplitude_integrable hE hE
  have hbase : Integrable (energy y) volume := amplitude_integrable hy hy
  have hlim : Tendsto (fun N => ∫ k, energy (error N) k) atTop (𝓝 (0 : ℂ)) := by
    have hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ k : Space3 ∂volume,
        ‖energy (error n) k‖ ≤ ‖energy y k‖ := by
      exact Eventually.of_forall fun n => Eventually.of_forall fun k => by
        by_cases hk : k ∈ goodFrequencies δ n <;> simp [energy, error, hk]
    have hpoint : ∀ᵐ k : Space3 ∂volume,
        Tendsto (fun n => energy (error n) k) atTop (𝓝 (0 : ℂ)) := by
      filter_upwards [goodFrequencies_eventually hδ] with k hk
      apply tendsto_const_nhds.congr'
      filter_upwards [hk] with n hn
      simp [energy, error, hn]
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := fun N k => energy (error N) k) (f := fun _ => 0) (fun k => ‖energy y k‖)
      (Eventually.of_forall fun n => (hInt n).aestronglyMeasurable) hbound hbase.norm hpoint
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hlim
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hre
  simpa [Function.comp_def, normAmp, pairAmp, energy, error] using hs

private theorem flight_indicator (t : ℝ) (S : Set Space3) (y : Amp) :
    freeFlight t (S.indicator y) = S.indicator (freeFlight t y) := by
  funext k i
  by_cases hk : k ∈ S <;> simp [freeFlight, hk]

/-- The sum of free transports from any two distinct times is dense in the
physical energy norm. Both inputs are pure momentum, and can both be
chosen tensor-only for a tensor-only target. -/
theorem momentumFlights_approx {a b : ℝ} (hab : a ≠ b) {y : Amp}
    (hy : Amplitude y) {ε : ℝ} (hε : 0 < ε) :
    ∃ p q : Amp, Amplitude p ∧ Amplitude q ∧ realMate p = -p ∧ realMate q = -q ∧
      (TensorOnly y → TensorOnly p ∧ TensorOnly q) ∧
      normAmp (freeFlight a p + freeFlight b q - y) < ε := by
  have hsmall := (goodFrequencies_norm_limit (sub_ne_zero.mpr hab) hy).eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := hsmall.exists
  obtain ⟨p, q, hp, hq, hpr, hqr, hT, hcut⟩ :=
    momentum_reconstruct_cut (a - b) N (freeFlight_valid (-b) hy)
  have hsum := congrArg (freeFlight b) hcut
  rw [flight_add, ← freeFlight_add_time, sub_add_cancel, flight_indicator,
    ← freeFlight_add_time, neg_add_cancel, freeFlight_zero] at hsum
  refine ⟨p, q, hp, hq, hpr, hqr, ?_, ?_⟩
  · intro ht
    exact hT (ht.mono fun k hk => by simp [freeFlight, hk])
  · rw [hsum]
    exact hN

end QG.Scalar.Fields
