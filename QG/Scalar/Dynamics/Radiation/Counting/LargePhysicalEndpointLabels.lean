import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalLabels
import QG.Scalar.Fields.Slices.SliceProbeEnergy

/-! The charge labels of a reached endpoint in the two clock ranges. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Scalar.Fields
open QG.Scalar.Geometry (weighted_amplitude_of_X)
open private amplitude_of_ae_eq normAmp_ae_eq normAmp_real_smul
  from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weighted_amp_of_bound normAmp_weighted_le
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private xWeight_zero from QG.Scalar.Geometry.Dirichlet.FluxLaw

private theorem endpoint_weighted_sub (w : Space3 → ℝ) (u v : Amp) :
    weightedAmp (u - v) w = weightedAmp u w - weightedAmp v w := by
  funext k
  exact smul_sub _ _ _

private theorem endpoint_weighted_smul (w : Space3 → ℝ) (t : ℝ) (u : Amp) :
    weightedAmp (t • u) w = t • weightedAmp u w := by
  funext k
  exact smul_comm (w k) t (u k)

private theorem endpoint_remove_labelWeight {l : Filter ℕ} {f : ℕ → Amp} {g : Amp}
    (m : ℕ) (h : L2Limit l (fun n => weightAmp (labelWeight m) (f n))
      (weightAmp (labelWeight m) g)) : L2Limit l f g := by
  let w (k : Space3) := (labelWeight m k)⁻¹
  have hw : Measurable w := (LabelBounds.measurable_labelWeight m).inv
  have hOne (k : Space3) : 1 ≤ labelWeight m k := by
    unfold labelWeight
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  have hB (k : Space3) : |w k| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr ((zero_le_one : (0 : ℝ) ≤ 1).trans (hOne k)))]
    exact inv_le_one_of_one_le₀ (hOne k)
  have hEq (a : Amp) : weightedAmp (weightAmp (labelWeight m) a) w = a := by
    funext k
    change (labelWeight m k)⁻¹ • (labelWeight m k • a k) = a k
    exact inv_smul_smul₀ ((zero_lt_one : (0 : ℝ) < 1).trans_le (hOne k)).ne' _
  refine ⟨hEq g ▸ weighted_amp_of_bound h.1 hw zero_le_one hB, ?_, ?_⟩
  · exact h.2.1.mono fun n hn => hEq (f n) ▸ weighted_amp_of_bound hn hw zero_le_one hB
  · refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ h.2.2
    filter_upwards [h.2.1] with n hn
    have hD := normAmp_weighted_le (amplitude_sub hn h.1) hw zero_le_one hB
    simpa only [endpoint_weighted_sub, hEq, one_mul] using hD

/-- Every free charge label converges in each fixed label weight. The
same estimate supplies the spatial labels in the upper clock range. -/
theorem fittedEndpoint_weighted_charge_limit (c : Constants) {l : Filter ℕ}
    (u : ℕ → Amp) {r : Amp} (hr : Amplitude r) (hR : SmoothEnergy (toEnergy c r))
    (hU : ∀ᶠ n in l, Amplitude (toAmp c (u n)))
    (hAmp : Tendsto (fun n => normAmp (toAmp c (u n) - r)) l (𝓝 0))
    (m : ℕ) (i : Index) (hX : ∀ᶠ n in l, X (m+1) (u n - toEnergy c r))
    (hY : Tendsto (fun n => xNorm (m+1) (u n - toEnergy c r)) l (𝓝 0)) :
    let W (a : Amp) := weightAmp (labelWeight m) (weightedAmp a fun k => at4 (quantum c k) i)
    L2Limit l (fun n => W (toAmp c (u n))) (W r) := by
  intro W
  have hBase : Amplitude (toAmp c (toEnergy c r)) :=
    amplitude_of_ae_eq hr (toAmp_toEnergy c r).symm
  have hRef : Amplitude (W r) := amplitude_of_ae_eq
    (weighted_charge_of_energy_remainder c m i hBase (hR (m+1))).1
    ((toAmp_toEnergy c r).mono fun k hk => by simp only [W, weightAmp, weightedAmp, hk])
  have hEq : ∀ n, toAmp c (u n - toEnergy c r) =ᵐ[volume] toAmp c (u n) - r := by
    intro n
    filter_upwards [toAmp_toEnergy c r] with k hk
    simp only [toAmp, endpoint_weighted_sub, Pi.sub_apply] at hk ⊢
    rw [hk]
  have hNorm : ∀ᶠ n in l, Amplitude (W (toAmp c (u n)) - W r) ∧
      normAmp (W (toAmp c (u n)) - W r) ≤
        (2 ^ (m+1) * c.hbar) * normAmp (toAmp c (u n) - r) +
        (2 ^ (m+1) * c.hbar * (Real.sqrt c.hbar)⁻¹) * xNorm (m+1) (u n - toEnergy c r) := by
    filter_upwards [hU, hX] with n hUn hXn
    obtain ⟨hD,hBound⟩ := weighted_charge_of_energy_remainder c m i
      (amplitude_of_ae_eq (amplitude_sub hUn hr) (hEq n).symm) hXn
    have hWeightEq : W (toAmp c (u n - toEnergy c r)) =ᵐ[volume]
        W (toAmp c (u n)) - W r := (hEq n).mono fun k hk => by
      simp only [W, weightAmp, weightedAmp, Pi.sub_apply, hk, smul_sub]
    exact ⟨amplitude_of_ae_eq hD hWeightEq, by
      rw [← normAmp_ae_eq hWeightEq, ← normAmp_ae_eq (hEq n)]
      exact hBound⟩
  refine ⟨hRef, hNorm.mono fun n h => ?_, ?_⟩
  · simpa only [sub_add_cancel] using amplitude_add h.1 hRef
  · refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (hNorm.mono fun _ h => h.2) ?_
    simpa only [mul_zero, add_zero] using
      (hAmp.const_mul (2 ^ (m+1) * c.hbar)).add
        (hY.const_mul (2 ^ (m+1) * c.hbar * (Real.sqrt c.hbar)⁻¹))

private theorem endpoint_energy_weight (c : Constants) (m : ℕ) {y : Amp} (hy : X (m+1) y) :
    Amplitude (xWeight m (toEnergy c y)) ∧
      normAmp (xWeight m (toEnergy c y)) ≤ Real.sqrt c.hbar * xNorm (m+1) y := by
  have hEq : xWeight m (toEnergy c y) =
      weightedAmp y (fun k => bracket k ^ m * Real.sqrt (c.hbar * ‖k‖)) := by
    funext k
    exact smul_smul (bracket k ^ m) (Real.sqrt (c.hbar * ‖k‖)) (y k)
  rw [hEq]
  apply weighted_amplitude_of_X hy (by unfold bracket; fun_prop)
  intro k
  have hBracket : Real.sqrt ‖k‖ ≤ bracket k := by
    unfold bracket
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (‖k‖ - 1 / 2)]
  have hb : 0 ≤ bracket k := Real.sqrt_nonneg _
  rw [Real.sqrt_mul c.quantum.le, abs_of_nonneg (by positivity), pow_succ]
  calc
    _ ≤ bracket k ^ m * (Real.sqrt c.hbar * bracket k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBracket (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by ring

private theorem endpoint_time_label (c : Constants) (r : Amp) :
    toEnergy c (toEnergy c r) = weightedAmp r (fun k => at4 (quantum c k) 0) := by
  funext k
  simp only [toEnergy, weightedAmp, smul_smul, ← pow_two,
    Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg _))]
  rfl

/-- At endpoint size b² an O(b⁴) gradient correction contributes O(b²)
to the normalized time label, in every fixed positive polynomial weight. -/
theorem fittedEndpoint_time_label_limit (c : Constants) {l : Filter ℕ} {b : ℕ → ℝ}
    (y grad : ℕ → Amp) {r : Amp} (hR : SmoothEnergy (toEnergy c r))
    (hb : ∀ᶠ n in l, b n ≠ 0) (hb₀ : Tendsto b l (𝓝 0)) (m : ℕ)
    (hX : ∀ᶠ n in l, X (m+1) ((b n ^ 2)⁻¹ • y n - toEnergy c r))
    (hY : Tendsto (fun n => xNorm (m+1) ((b n ^ 2)⁻¹ • y n - toEnergy c r)) l (𝓝 0))
    {B : ℝ} (hGrad : ∀ᶠ n in l, X (m+1) (grad n - y n) ∧
      xNorm (m+1) (grad n - y n) ≤ B * |b n| ^ 4) :
    L2Limit l (fun n => xWeight m ((b n ^ 2)⁻¹ • toEnergy c (grad n)))
      (xWeight m (weightedAmp r fun k => at4 (quantum c k) 0)) := by
  let U (f : Amp) := xWeight m (toEnergy c f)
  let A (n : ℕ) := (b n ^ 2)⁻¹ • y n - toEnergy c r
  let G (n : ℕ) := grad n - y n
  let g (n : ℕ) := xWeight m ((b n ^ 2)⁻¹ • toEnergy c (grad n))
  let r₀ := U (toEnergy c r)
  have hRef : Amplitude r₀ := (endpoint_energy_weight c m (hR (m+1))).1
  have hSum (n : ℕ) : g n - r₀ = (b n ^ 2)⁻¹ • U (G n) + U (A n) := by
    simp only [g, r₀, U, G, A, xWeight, toEnergy, endpoint_weighted_sub,
      endpoint_weighted_smul, smul_sub]
    abel
  have hNorm : ∀ᶠ n in l, Amplitude (g n - r₀) ∧ normAmp (g n - r₀) ≤
      Real.sqrt c.hbar * (B * b n ^ 2 + xNorm (m+1) (A n)) := by
    filter_upwards [hb, hX, hGrad] with n hbn hAn ⟨hGn,hGradn⟩
    obtain ⟨hU,hUN⟩ := endpoint_energy_weight c m hGn
    obtain ⟨hV,hVN⟩ := endpoint_energy_weight c m hAn
    have hScaled : Amplitude ((b n ^ 2)⁻¹ • U (G n)) := by
      simpa only [Complex.coe_smul] using amplitude_smul (↑((b n ^ 2)⁻¹) : ℂ) hU
    rw [hSum]
    refine ⟨amplitude_add hScaled hV, (normAmp_add_bound hScaled hV).trans ?_⟩
    rw [normAmp_real_smul _ hU, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    calc
      _ ≤ (b n ^ 2)⁻¹ * (Real.sqrt c.hbar * (B * |b n| ^ 4)) +
          Real.sqrt c.hbar * xNorm (m+1) (A n) := by
        gcongr
        exact hUN.trans (mul_le_mul_of_nonneg_left hGradn (Real.sqrt_nonneg _))
      _ = _ := by
        rw [show |b n| ^ (4 : ℕ) = (b n ^ 2) ^ 2 by rw [pow_mul |b n| 2 2, sq_abs]]
        field_simp
  rw [← endpoint_time_label]
  change L2Limit l g r₀
  refine ⟨hRef, hNorm.mono fun n h => ?_, ?_⟩
  · simpa only [sub_add_cancel] using amplitude_add h.1 hRef
  · refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (hNorm.mono fun _ h => h.2) ?_
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add] using
      (((hb₀.pow 2).const_mul B).add hY).const_mul (Real.sqrt c.hbar)

/-- The lower clock uses all four free charge labels. The upper clock uses
the fitted time label and the same three spatial labels. -/
theorem fittedEndpoint_labels_for_moment_frames (c : Constants) {l : Filter ℕ}
    {b : ℕ → ℝ} (y grad : ℕ → Amp) {r : Amp} (hr : Amplitude r)
    (hR : SmoothEnergy (toEnergy c r)) (hb : ∀ᶠ n in l, b n ≠ 0)
    (hb₀ : Tendsto b l (𝓝 0))
    (hU : L2Limit l (fun n => toAmp c ((b n ^ 2)⁻¹ • y n)) r)
    (hX : ∀ᶠ n in l, X 1 ((b n ^ 2)⁻¹ • y n - toEnergy c r))
    (hY : Tendsto (fun n => xNorm 1 ((b n ^ 2)⁻¹ • y n - toEnergy c r)) l (𝓝 0))
    {B : ℝ} (hGrad : ∀ᶠ n in l, X 1 (grad n - y n) ∧ xNorm 1 (grad n - y n) ≤ B * |b n| ^ 4) :
    let g (n : ℕ) (i : Index) := weightedAmp (toAmp c ((b n ^ 2)⁻¹ • y n))
      (fun k => at4 (quantum c k) i)
    let g' (n : ℕ) : Index → Amp := Fin.cases ((b n ^ 2)⁻¹ • toEnergy c (grad n))
      (fun j => g n j.succ)
    let p (i : Index) := weightedAmp r (fun k => at4 (quantum c k) i)
    (∀ i, L2Limit l (fun n => g n i) (p i)) ∧ (∀ i, L2Limit l (fun n => g' n i) (p i)) := by
  intro g g' p
  have hf (i : Index) : L2Limit l (fun n => g n i) (p i) :=
    endpoint_remove_labelWeight 0 (fittedEndpoint_weighted_charge_limit c _ hr hR
      hU.2.1 hU.2.2 0 i hX hY)
  refine ⟨hf, ?_⟩
  intro i
  refine Fin.cases ?_ (fun j => hf j.succ) i
  simpa only [g', p, Fin.cases_zero, xWeight_zero] using
    fittedEndpoint_time_label_limit c y grad hR hb hb₀ 0 hX hY hGrad

/-- The L² label limit supplies the ambient convergence used by a moment
frame, including sequences whose labels are valid only eventually. -/
theorem fittedEndpoint_label_ambient_limit {l : Filter ℕ} {g : ℕ → Amp} {p : Amp}
    (h : L2Limit l g p) : Tendsto (fun n => ampLp (g n)) l (𝓝 (ampLp p)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply h.2.2.congr'
  filter_upwards [h.2.1] with n hn
  rw [dist_eq_norm, ← ampLp_sub hn h.1, ampLp_norm (amplitude_sub hn h.1)]

/-- Weighted label convergence supplies the uniform ladder prices at
each fixed order simultaneously for the four charge coordinates. -/
theorem fittedEndpoint_free_weightBounds (c : Constants) {l : Filter ℕ}
    (u : ℕ → Amp) {r : Amp} (hr : Amplitude r) (hR : SmoothEnergy (toEnergy c r))
    (hU : L2Limit l (fun n => toAmp c (u n)) r)
    (hX : ∀ m, ∀ᶠ n in l, X (m+1) (u n - toEnergy c r))
    (hY : ∀ m, Tendsto (fun n => xNorm (m+1) (u n - toEnergy c r)) l (𝓝 0)) :
    let g (n : ℕ) (i : Index) := weightedAmp (toAmp c (u n)) (fun k => at4 (quantum c k) i)
    ∃ M : ℕ → ℝ, (∀ m, 0 ≤ M m) ∧ ∀ m, ∀ᶠ n in l, ∀ i,
      Amplitude (weightAmp (labelWeight (m+1)) (g n i)) ∧
        normAmp (weightAmp (labelWeight (m+1)) (g n i)) ≤ M m := by
  intro g
  let f (m : ℕ) (i : Index) := weightAmp (labelWeight (m+1))
    (weightedAmp r fun k => at4 (quantum c k) i)
  let M (m : ℕ) : ℝ := 1 + ∑ i : Index, normAmp (f m i)
  have hNorm (m : ℕ) (i : Index) : 0 ≤ normAmp (f m i) := Real.sqrt_nonneg _
  refine ⟨M,fun m => add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hNorm m i),?_⟩
  intro m
  have hEach (i : Index) : ∀ᶠ n in l, Amplitude (weightAmp (labelWeight (m+1)) (g n i)) ∧
      normAmp (weightAmp (labelWeight (m+1)) (g n i)) ≤ M m := by
    have hw := fittedEndpoint_weighted_charge_limit c u hr hR hU.2.1 hU.2.2 (m+1) i
      (hX (m+1)) (hY (m+1))
    filter_upwards [hw.2.1, hw.2.2.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
      with n hn hSmall
    change Amplitude (weightAmp (labelWeight (m+1)) (g n i)) at hn
    refine ⟨hn,?_⟩
    let a := weightAmp (labelWeight (m+1)) (g n i)
    have hRef : Amplitude (f m i) := hw.1
    calc
      normAmp a = normAmp ((a - f m i) + f m i) := by rw [sub_add_cancel]
      _ ≤ normAmp (a - f m i) + normAmp (f m i) :=
        normAmp_add_bound (amplitude_sub hn hRef) hRef
      _ ≤ 1 + ∑ j : Index, normAmp (f m j) := add_le_add hSmall.le
        (Finset.single_le_sum (f := fun j => normAmp (f m j)) (fun j _ => hNorm m j) (Finset.mem_univ i))
  simpa only [Finset.mem_univ, true_implies] using
    (Finset.univ : Finset Index).eventually_all.mpr (fun i _ => hEach i)

end QG.Scalar.Dynamics.Radiation
