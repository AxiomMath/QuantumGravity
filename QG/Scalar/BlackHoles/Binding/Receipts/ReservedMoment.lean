import QG.Scalar.BlackHoles.Binding.Receipts.ReservedGuard
import Mathlib.MeasureTheory.Integral.Layercake

/-! Joint number and energy moments of the actual coherent reserved insertion. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open QG.Canonical.BodyPlacement (Supported)
open QG.Scalar.Binding.ReservedRegister QG.Scalar.Fields
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Binding

open private coherent_product_support_of_concat sumEnergy_parts sumEnergy_perm
  reserved_guard_nonnegative from QG.Scalar.BlackHoles.Binding.Receipts.ReservedGuard
open private parts from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFeedProduct
open private insertVector from QG.Scalar.BlackHoles.Binding.Receipts.ReservedRegister
open private measurable_sumEnergy from QG.Scalar.Fields.Occupation.Rounding
open private boundedAdd from QG.Spectral.Continuous

set_option maxHeartbeats 600000

variable {c : Constants} (x : Realized c) {H : Harmonics} (a : Body.Reserve H)

/-- The joint shell weight for the number and normalized energy moments. -/
def reservedMomentObservable (c : Constants) (R : ℝ) : ShellObservable ℝ where
  value n p := 1 + n + R * Body.energy c p
  measurable n :=
    measurable_const.add ((measurable_sumEnergy (n := n) c measurable_id).const_mul R)
  perm _ π p := by
    change 1 + _ + R * sumEnergy c (p ∘ π) id = 1 + _ + R * sumEnergy c p id
    rw [sumEnergy_perm]

private def momentSectors : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

/-- The PVM of the exact joint shell coordinate on the realized Fock sectors. -/
def reservedMomentSpectrum (R : ℝ) : Spectrum x.H :=
  (reservedMomentObservable c R).spectral (momentSectors x)

/-- The squared order-`q` graph moment, allowing infinite input moments. -/
def reservedMoment (R q : ℝ) (v : x.H.E) : ℝ≥0∞ :=
  ∫⁻ e, ENNReal.ofReal (e ^ (2 * q)) ∂(reservedMomentSpectrum x R).law v

private theorem moment_weight_ge_one {R : ℝ} (hR : 0 ≤ R) {n : ℕ} (p : Shell n) :
    1 ≤ (reservedMomentObservable c R).value n p := by
  have h := mul_nonneg hR (reserved_guard_nonnegative c p).1
  change 1 ≤ 1 + (n : ℝ) + R * Body.energy c p
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem moment_law_event {K : Hilbert} (A : Spectrum K) (v : K.E)
    {D : Set ℝ} (hD : MeasurableSet D) : A.law v D = ENNReal.ofReal (‖A.P D v‖ ^ 2) := by
  let := A.finite v
  rw [← ENNReal.ofReal_toReal (measure_ne_top (A.law v) D), ← measureReal_def, A.mass v D hD]

private theorem moment_law_ge_one {R : ℝ} (hR : 0 ≤ R) (v : x.H.E) :
    ∀ᵐ e ∂(reservedMomentSpectrum x R).law v, 1 ≤ e := by
  have hz : (reservedMomentSpectrum x R).P (Iio 1) v = 0 := by
    apply (momentSectors x).ext
    intro n
    have hzero : (momentSectors x).wave n (0 : x.H.E) =ᵐ[volume] 0 := by
      simpa only [zero_smul] using (momentSectors x).wave_smul n (0 : ℂ) v
    filter_upwards [(reservedMomentObservable c R).spectral_event (momentSectors x)
      (Iio 1) measurableSet_Iio n v, hzero] with p hp hp0
    unfold reservedMomentSpectrum
    have hn : (reservedMomentObservable c R).value n p ∉ Iio 1 :=
      not_lt_of_ge (moment_weight_ge_one hR p)
    rw [hp, ite_eq_right hn, hp0, Pi.zero_apply]
  simp only [ae_iff, not_le]
  show (reservedMomentSpectrum x R).law v (Iio 1) = 0
  rw [moment_law_event _ _ measurableSet_Iio, hz]
  norm_num

private theorem reservedInsert_sum_moment_sublevel {R : ℝ} (hR : 0 ≤ R)
    (j k : ℕ) (hk : k ∈ Body.neighbours j) (hδ : R * a.δ k ≤ 1)
    (s : Finset ℕ) (z : ℕ → ℂ) (v : x.H.E) (d : ℝ) :
    let A := reservedMomentSpectrum x R
    let T : Op x.H := ∑ m ∈ s, z m • (registerMap a x).insert j k m
    A.P (Iic (5 * d)) (T (A.P (Iic d) v)) = T (A.P (Iic d) v) := by
  let A := reservedMomentSpectrum x R
  let W := (reservedMomentObservable c R).value
  let u := A.P (Iic d) v
  let w := ∑ m ∈ s, z m • (↑(insertVector a x j k hk m) : x.H.E)
  let y := ∑ m ∈ s, z m • (registerMap a x).insert j k m u
  obtain ⟨N, hN⟩ := exists_nat_ge d
  have hu : Supported x ((registerMap a x).Q j u) (fun n p _ => n ≤ N ∧ W n p ≤ d) := by
    intro n
    filter_upwards [vacancy_wave a x j n u, (reservedMomentObservable c R).spectral_event
      (momentSectors x) (Iic d) measurableSet_Iic n v] with p hp hmask σ hne
    change x.F.wave n (vacancy a x j u) p σ ≠ 0 at hne
    change x.F.wave n u p = (if W n p ∈ Iic d then x.F.wave n v p else 0) at hmask
    rw [hp, hmask] at hne
    have hd : W n p ≤ d := by
      by_contra hd
      simp [show W n p ∉ Iic d from hd] at hne
    have hn : (n : ℝ) ≤ W n p := by
      have he := mul_nonneg hR (reserved_guard_nonnegative c p).1
      change (n : ℝ) ≤ 1 + (n : ℝ) + R * Body.energy c p
      linarith
    exact ⟨Nat.cast_le.mp (hn.trans (hd.trans hN)), hd⟩
  have hw : Supported x w (fun n p _ => n ≤ 2 ∧
      (n : ℝ) + R * Body.energy c p ≤ 4) := by
    intro n
    filter_upwards [reservedSingletSpan_shell_bounds x a k
      (reservedInsert_sum_mem_singletSpan x a j k hk s z) n] with p hp σ hne
    obtain ⟨hn, he, _, _⟩ := hp σ hne
    have hcount : (n : ℝ) ≤ 2 := by exact_mod_cast hn
    have hbudget := mul_le_mul_of_nonneg_left he hR
    exact ⟨hn, by linarith⟩
  have hy : Supported x y (fun n p _ => n ≤ N + 2 ∧ W n p ≤ 5 * d) := by
    refine coherent_product_support_of_concat ?_ ?_ hu hw
      (fun f hf => reservedInsert_sum_coherent_pairing x a j k hk s z u hf)
    · intro r t p σ hl hr
      have he : Body.energy c p = Body.energy c (parts r t p).1 +
          Body.energy c (parts r t p).2 := sumEnergy_parts c p id
      have hd : 1 ≤ d := (moment_weight_ge_one hR (parts r t p).1).trans hl
      change 1 + (r : ℝ) + R * Body.energy c (parts r t p).1 ≤ d at hl
      change 1 + ((r + t : ℕ) : ℝ) + R * Body.energy c p ≤ 5 * d
      rw [Nat.cast_add, he, mul_add]
      linarith
    · intro n π p σ hp
      simpa only [W, (reservedMomentObservable c R).perm n π p] using hp
  change A.P (Iic (5 * d)) ((∑ m ∈ s, z m • (registerMap a x).insert j k m : Op x.H) u) = _
  simp only [sum_apply, smul_apply]
  change A.P (Iic (5 * d)) y = y
  apply (momentSectors x).ext
  intro n
  filter_upwards [(reservedMomentObservable c R).spectral_event (momentSectors x)
    (Iic (5 * d)) measurableSet_Iic n y, hy n] with p hp hs
  change (momentSectors x).wave n (A.P (Iic (5 * d)) y) p = _ at hp
  rw [hp]
  split_ifs with h
  · rfl
  · funext σ
    exact (not_ne_iff.mp (fun hne => h (hs σ hne).2)).symm

open QG.Spectral QG.Recognition in
private theorem moment_compl {K : Hilbert} (A : Spectrum K) (d : ℝ) (v : K.E) :
    A.P (Iic d) v + A.P (Ioi d) v = v := by
  have h : ind (Iic d) + ind (Ioi d) = (1 : ℝ → ℂ) := by
    funext e
    by_cases he : e ≤ d
    · simp [ind, he, not_lt_of_ge he]
    · simp [ind, he, lt_of_not_ge he]
  rw [← boundedInd A measurableSet_Iic, ← boundedInd A measurableSet_Ioi,
    ← boundedAdd _ (indBB measurableSet_Iic) (indBB measurableSet_Ioi), h, boundedOne]

private theorem moment_projection_le {K : Hilbert} (P : Op K) (hP : Body.project P) (v : K.E) :
    ‖P v‖ ≤ ‖v‖ := by
  have hp : IsStarProjection P := ⟨hP.2, hP.1⟩
  exact P.le_of_opNorm_le hp.norm_le v |>.trans_eq (one_mul ‖v‖)

private theorem moment_insert_inner (T : Body.RegisterMap x a) (j k : ℕ)
    (hk : k ∈ Body.neighbours j) (m n : ℕ) (v : x.H.E) :
    ⟪T.insert j k m v, T.insert j k n v⟫_ℂ =
      if m = n then ⟪T.Q j v, T.Q j v⟫_ℂ else 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← mul_apply_eq_comp, T.joint j k hk m n]
  split_ifs with h
  · rw [← T.zero j k, ← ContinuousLinearMap.adjoint_inner_right, ← mul_apply_eq_comp,
      T.joint j k hk, ite_eq_left rfl, T.zero]
  · rw [zero_apply, inner_zero_right]

-- The register relations imply the norm identity for any harmonics.
private theorem moment_insert_norm_sq (T : Body.RegisterMap x a) (j k : ℕ)
    (hk : k ∈ Body.neighbours j) (s : Finset ℕ) (z : ℕ → ℂ) (v : x.H.E) :
    ‖∑ m ∈ s, z m • T.insert j k m v‖ ^ 2 =
      (∑ m ∈ s, ‖z m‖ ^ 2) * ‖T.Q j v‖ ^ 2 := by
  have h :
      ⟪∑ m ∈ s, z m • T.insert j k m v, ∑ n ∈ s, z n • T.insert j k n v⟫_ℂ =
        ∑ m ∈ s, (conj (z m) * z m) * ⟪T.Q j v, T.Q j v⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [inner_sum, inner_smul_left, inner_smul_right]
    rw [Finset.sum_eq_single_of_mem m hm]
    · rw [moment_insert_inner x a T j k hk m m, ite_eq_left rfl, mul_left_comm, mul_assoc]
    · intro n _ hne
      rw [moment_insert_inner x a T j k hk m n, ite_eq_right hne.symm, mul_zero, mul_zero]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), h, Finset.sum_mul]
  simp only [Complex.conj_mul', inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  exact Complex.ofReal_re _

private theorem reservedInsert_sum_norm_sq_le (j k : ℕ) (hk : k ∈ Body.neighbours j)
    (s : Finset ℕ) (z : ℕ → ℂ) (v : x.H.E) :
    ‖∑ m ∈ s, z m • (registerMap a x).insert j k m v‖ ^ 2 ≤
      (∑ m ∈ s, ‖z m‖ ^ 2) * ‖v‖ ^ 2 := by
  calc
    _ = (∑ m ∈ s, ‖z m‖ ^ 2) * ‖vacancy a x j v‖ ^ 2 :=
      moment_insert_norm_sq x a (registerMap a x) j k hk s z v
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (moment_projection_le _ (vacancy_clean a x j) v) 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem reservedInsert_sum_moment_tail {R : ℝ} (hR : 0 ≤ R)
    (j k : ℕ) (hk : k ∈ Body.neighbours j) (hδ : R * a.δ k ≤ 1)
    (s : Finset ℕ) (z : ℕ → ℂ) (v : x.H.E) (b : ℝ) :
    let A := reservedMomentSpectrum x R
    A.law (∑ m ∈ s, z m • (registerMap a x).insert j k m v) (Ioi b) ≤
      ENNReal.ofReal (∑ m ∈ s, ‖z m‖ ^ 2) * A.law v (Ioi (b / 5)) := by
  let A := reservedMomentSpectrum x R
  let T : Op x.H := ∑ m ∈ s, z m • (registerMap a x).insert j k m
  let d := b / 5
  have hbd : 5 * d = b := by dsimp [d]; ring
  have htransfer := reservedInsert_sum_moment_sublevel x a hR j k hk hδ s z v d
  change A.P (Iic (5 * d)) (T (A.P (Iic d) v)) = _ at htransfer
  rw [hbd] at htransfer
  have hz := moment_compl A b (T (A.P (Iic d) v))
  rw [htransfer, add_eq_left] at hz
  have hsplit : A.P (Ioi b) (T v) = A.P (Ioi b) (T (A.P (Ioi d) v)) := by
    calc
      _ = A.P (Ioi b) (T (A.P (Iic d) v + A.P (Ioi d) v)) := by rw [moment_compl A d v]
      _ = _ := by rw [map_add, map_add, hz, zero_add]
  have hP : Body.project (A.P (Ioi b)) := ⟨A.symm _ measurableSet_Ioi, by
    rw [← A.inter _ _ measurableSet_Ioi measurableSet_Ioi, inter_self]⟩
  have hT (w : x.H.E) : T w = ∑ m ∈ s, z m • (registerMap a x).insert j k m w := by
    simp only [T, sum_apply, smul_apply]
  simp only [← hT]
  change A.law (T v) (Ioi b) ≤ _ * A.law v (Ioi d)
  rw [moment_law_event _ _ measurableSet_Ioi, moment_law_event _ _ measurableSet_Ioi, hsplit,
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (pow_le_pow_left₀ (norm_nonneg _) (moment_projection_le _ hP _) 2).trans ?_
  simpa only [T, sum_apply, smul_apply] using
    reservedInsert_sum_norm_sq_le x a j k hk s z (A.P (Ioi d) v)

private theorem moment_rpow_tail {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : 0 ≤ᵐ[μ] f) {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    μ {e | t < f e ^ p} = μ {e | t ^ p⁻¹ < f e} := by
  apply measure_congr
  filter_upwards [hf] with e he
  apply propext
  calc
    (t < f e ^ p) ↔ (t ^ p⁻¹) ^ p < f e ^ p := by rw [Real.rpow_inv_rpow ht.le hp.ne']
    _ ↔ t ^ p⁻¹ < f e := Real.rpow_lt_rpow_iff (Real.rpow_nonneg ht.le _) he hp

/-- Uniform joint number and energy moment bound for the installed insertion
of any finite coherent superposition, on arbitrary physical input vectors. -/
theorem reservedInsert_sum_moment_le {R : ℝ} (hR : 0 ≤ R)
    (j k : ℕ) (hk : k ∈ Body.neighbours j) (hδ : R * a.δ k ≤ 1)
    (s : Finset ℕ) (z : ℕ → ℂ) (v : x.H.E) {q : ℝ} (hq : 0 ≤ q) :
    reservedMoment x R q (∑ m ∈ s, z m • (registerMap a x).insert j k m v) ≤
      ENNReal.ofReal ((5 : ℝ) ^ (2 * q) * ∑ m ∈ s, ‖z m‖ ^ 2) * reservedMoment x R q v := by
  let A := reservedMomentSpectrum x R
  let y := ∑ m ∈ s, z m • (registerMap a x).insert j k m v
  let C := ∑ m ∈ s, ‖z m‖ ^ 2
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (∫⁻ e, ENNReal.ofReal (e ^ (2 * q)) ∂A.law y) ≤
    ENNReal.ofReal (5 ^ (2 * q) * C) * ∫⁻ e, ENNReal.ofReal (e ^ (2 * q)) ∂A.law v
  rcases hq.eq_or_lt with hq | hq
  · subst q
    simp only [mul_zero, Real.rpow_zero, one_mul, ENNReal.ofReal_one, lintegral_one]
    rw [moment_law_event _ _ MeasurableSet.univ, moment_law_event _ _ MeasurableSet.univ,
      A.unit, one_apply_eq_self, one_apply_eq_self, ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (reservedInsert_sum_norm_sq_le x a j k hk s z v)
  let p := 2 * q
  have hp : 0 < p := mul_pos (by norm_num) hq
  have hnon (w : x.H.E) : 0 ≤ᵐ[A.law w] (fun e => e) :=
    (moment_law_ge_one x hR w).mono fun _ h => zero_le_one.trans h
  have hnon' : 0 ≤ᵐ[A.law v] (fun e => 5 * e) :=
    (hnon v).mono fun _ h => mul_nonneg (by norm_num) h
  have hf : Measurable fun e : ℝ => e ^ p := by fun_prop
  have hg : Measurable fun e : ℝ => (5 * e) ^ p := by fun_prop
  have ht (t : ℝ) (ht : 0 < t) :
      A.law y {e | t < e ^ p} ≤ ENNReal.ofReal C * A.law v {e | t < (5 * e) ^ p} := by
    rw [moment_rpow_tail (hnon y) hp ht, moment_rpow_tail hnon' hp ht]
    have he : {e : ℝ | t ^ p⁻¹ < 5 * e} = Ioi (t ^ p⁻¹ / 5) := by
      ext e
      change (t ^ p⁻¹ < 5 * e) ↔ t ^ p⁻¹ / 5 < e
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 5), mul_comm e 5]
    rw [he]
    exact reservedInsert_sum_moment_tail x a hR j k hk hδ s z v _
  change (∫⁻ e, ENNReal.ofReal (e ^ p) ∂A.law y) ≤
    ENNReal.ofReal (5 ^ p * C) * ∫⁻ e, ENNReal.ofReal (e ^ p) ∂A.law v
  rw [lintegral_eq_lintegral_meas_lt _ ((hnon y).mono fun _ h => Real.rpow_nonneg h p)
    hf.aemeasurable]
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal C * A.law v {e | t < (5 * e) ^ p} :=
      lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ ht))
    _ = ENNReal.ofReal C * ∫⁻ e, ENNReal.ofReal ((5 * e) ^ p) ∂A.law v := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_eq_lintegral_meas_lt _ (hnon'.mono fun _ h => Real.rpow_nonneg h p) hg.aemeasurable]
    _ = _ := by
      have h5 : 0 ≤ (5 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) _
      have he : (∫⁻ e, ENNReal.ofReal ((5 * e) ^ p) ∂A.law v) =
          ENNReal.ofReal (5 ^ p) * ∫⁻ e, ENNReal.ofReal (e ^ p) ∂A.law v := by
        rw [← lintegral_const_mul _ hf.ennreal_ofReal]
        apply lintegral_congr_ae
        filter_upwards [hnon v] with e he
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) he, ENNReal.ofReal_mul h5]
      rw [he, ← mul_assoc, mul_comm (ENNReal.ofReal C), ← ENNReal.ofReal_mul h5]

end QG.Scalar.Binding
