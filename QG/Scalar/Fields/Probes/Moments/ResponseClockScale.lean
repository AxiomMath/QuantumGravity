import QG.Scalar.Fields.Probes.Moments.ResponseWeightedClockComparison
import QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

/-! The physical to normalized energy estimate for the lower wait. -/

noncomputable section
open Set

namespace QG.Scalar.Fields
open ScalarModel Recognition QG.Spectral QG.Scalar.Scattering
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

private theorem response_clock_scale_term {L R δ η : ℝ}
    (hL : 1 ≤ L) (hR : 1 ≤ R) (hδ : 0 ≤ δ) (hη : 0 ≤ η) {k m : ℕ} (hk : k ≤ m) :
    L * (L / R) ^ k * (R * L ^ (-1 + 3 * η)) ^ ((k : ℝ) + 3 - δ) ≤
      L ^ (-2 + δ + (3 * (m : ℝ) + 9) * η) * R ^ (3 : ℕ) := by
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hterm :
      L * (L / R) ^ k * (R * L ^ (-1 + 3 * η)) ^ ((k : ℝ) + 3 - δ) =
        L ^ (-2 + δ + 3 * η * ((k : ℝ) + 3 - δ)) * R ^ (3 - δ) := by
    rw [← Real.rpow_natCast (L / R) k, Real.div_rpow hL'.le hR'.le,
      Real.mul_rpow hR'.le (Real.rpow_nonneg hL'.le _), ← Real.rpow_mul hL'.le,
      div_eq_mul_inv, ← Real.rpow_neg hR'.le]
    calc
      _ = L ^ (1 : ℝ) * L ^ (k : ℝ) *
          L ^ ((-1 + 3 * η) * ((k : ℝ) + 3 - δ)) *
          (R ^ (-(k : ℝ)) * R ^ ((k : ℝ) + 3 - δ)) := by rw [Real.rpow_one]; ring
      _ = _ := by
        rw [← Real.rpow_add hL', ← Real.rpow_add hL', ← Real.rpow_add hR']
        ring_nf
  rw [hterm, ← Real.rpow_natCast R 3]
  apply mul_le_mul
  · apply Real.rpow_le_rpow_of_exponent_le hL
    have hk' : (k : ℝ) ≤ m := Nat.cast_le.mpr hk
    have hb : (k : ℝ) + 3 - δ ≤ (m : ℝ) + 3 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ 3 * η by positivity)
    calc
      _ ≤ -2 + δ + 3 * η * ((m : ℝ) + 3) := add_le_add (le_refl _) hmul
      _ = _ := by ring
  · apply Real.rpow_le_rpow_of_exponent_le hR
    norm_num
    linarith
  · positivity
  · positivity

private theorem response_clock_graph_sum {H : Hilbert} (A : Spectrum H) (v : H.E)
    (s : Finset ℕ) (f : ℕ → ℝ → ℂ) (B : ℕ → ℝ)
    (h : ∀ k ∈ s, Measurable (f k) ∧ ∃ z, Graph (A.mult (f k)) v z ∧ ‖z‖ ≤ B k) :
    ∃ z, Graph (A.mult (∑ k ∈ s, f k)) v z ∧ ‖z‖ ≤ ∑ k ∈ s, B k := by
  have hm (q : Finset ℕ) (hq : q ⊆ s) : Measurable (∑ k ∈ q, f k) := by
    simpa only [← Finset.sum_apply] using (Finset.measurable_sum q fun k hk => (h k (hq hk)).1)
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0, ?_, by simp⟩
      rw [Finset.sum_empty]
      change Graph (A.mult (fun _ : ℝ => (0 : ℂ))) v 0
      simpa only [zero_smul] using graphConst A v 0
  | insert k s hk ih =>
      obtain ⟨hf, z, hz, hzn⟩ := h k (Finset.mem_insert_self _ _)
      have hs : s ⊆ insert k s := Finset.subset_insert _ _
      obtain ⟨y, hy, hyn⟩ := ih (fun j hj => h j (hs hj)) (fun q hq => hm q (hq.trans hs))
      refine ⟨z + y, ?_, ?_⟩
      · rw [Finset.sum_insert hk]
        exact graphAdd hf (hm s hs) hz hy
      · rw [Finset.sum_insert hk]
        exact (norm_add_le _ _).trans (add_le_add hzn hyn)

/-- The lower-energy physical moment bounds imply the single normalized
    `(1 + L E/R)^m` graph bound, before undoing the displacement. -/
theorem response_normalized_clockGraph {H : Hilbert} (A : Spectrum H) (v : H.E)
    {L R δ η C : ℝ} (hL : 1 ≤ L) (hR : 1 ≤ R) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (m : ℕ)
    (hPower : ∀ k ≤ m, ∃ y, Graph (A.mult fun e : ℝ => ((e ^ k : ℝ) : ℂ)) v y ∧
      ‖y‖ ≤ C * L * (R * L ^ (-1 + 3 * η)) ^ ((k : ℝ) + 3 - δ)) :
    ∃ z, Graph (A.mult fun e : ℝ => (((1 + (L/R) * e) ^ m : ℝ) : ℂ)) v z ∧
      ‖z‖ ≤ 2 ^ m * C * L ^ (-2 + δ + (3 * (m : ℝ) + 9) * η) * R ^ (3 : ℕ) := by
  let K := C * L ^ (-2 + δ + (3 * (m : ℝ) + 9) * η) * R ^ (3 : ℕ)
  let f (k : ℕ) (e : ℝ) : ℂ :=
    (((m.choose k : ℝ) * (L/R) ^ k : ℝ) : ℂ) • ((e ^ k : ℝ) : ℂ)
  have hf (k : ℕ) : Measurable (fun e : ℝ => ((e ^ k : ℝ) : ℂ)) := by fun_prop
  have h (k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
      Measurable (f k) ∧ ∃ z, Graph (A.mult (f k)) v z ∧ ‖z‖ ≤ (m.choose k : ℝ) * K := by
    have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    obtain ⟨y, hy, hyn⟩ := hPower k hkm
    let b : ℝ := (m.choose k : ℝ) * (L/R) ^ k
    have hb : 0 ≤ b := by
      dsimp [b]
      positivity
    refine ⟨(hf k).const_smul (b : ℂ), (b : ℂ) • y, graphSmul (hf k) hy (b : ℂ), ?_⟩
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hb]
    calc
      _ ≤ b * (C * L * (R * L ^ (-1 + 3 * η)) ^ ((k : ℝ) + 3 - δ)) :=
        mul_le_mul_of_nonneg_left hyn hb
      _ = (m.choose k : ℝ) * C *
          (L * (L/R) ^ k * (R * L ^ (-1 + 3 * η)) ^ ((k : ℝ) + 3 - δ)) := by
        dsimp only [b]
        ring
      _ ≤ (m.choose k : ℝ) * C * (L ^ (-2 + δ + (3 * (m : ℝ) + 9) * η) * R ^ (3 : ℕ)) :=
        mul_le_mul_of_nonneg_left (response_clock_scale_term hL hR hδ hη hkm) (by positivity)
      _ = _ := by dsimp only [K]; ring
  obtain ⟨z, hz, hzn⟩ := response_clock_graph_sum A v (Finset.range (m+1)) f
    (fun k => (m.choose k : ℝ) * K) h
  have hSymbol : (∑ k ∈ Finset.range (m+1), f k) =
      fun e : ℝ => (((1 + (L/R) * e) ^ m : ℝ) : ℂ) := by
    funext e
    simp only [Finset.sum_apply, f, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 1
    rw [add_comm (1 : ℝ), add_pow]
    apply Finset.sum_congr rfl
    intro k _
    rw [one_pow, mul_one, mul_pow]
    ring
  have hSum : (∑ k ∈ Finset.range (m+1), (m.choose k : ℝ)) = (2 : ℝ)^m := by
    simpa only [one_pow, one_mul, one_add_one_eq_two] using (add_pow (1 : ℝ) 1 m).symm
  refine ⟨z, hSymbol ▸ hz, hzn.trans_eq ?_⟩
  rw [← Finset.sum_mul, hSum]
  dsimp only [K]
  ring

/-- The small-displacement clock estimate on the retained cut. The propagated weighted
defect and the displacement graph bound are supplied for the installed operators. The
exponent retains the separate losses `δ`, `η`, and `ε`. -/
theorem response_scaled_cut_wait_comparison {c : Constants} (x : Realized c)
    (D : Unitary x.H x.H) {L R δ η ε C T t : ℝ} (m : ℕ)
    (hL : 1 ≤ L) (hR : 1 ≤ R) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hTime : |t| / c.hbar ≤ T * L)
    {v v' : x.H.E} (hv : Graph x.F.energy.operator v v')
    (hBand : boundedEnergy x (R * L ^ (-1 + 3 * η)) v)
    (hGap : ∀ q q' : x.H.E, boundedEnergy x (R * L ^ (-1 + 3 * η)) q →
      Graph x.F.energy.operator q q' → ∀ s ∈ Icc (0 : ℝ) 1, ∀ k ≤ m,
      ∃ a : x.H.E, Graph x.D.energy.operator (x.J q) a ∧
      ∃ y, Graph (x.F.energy.mult fun e : ℝ => ((e ^ k : ℝ) : ℂ))
        (x.J.symm (x.wait (t - t * s) (x.J q' - a))) y ∧
        ‖y‖ ≤ C * (R * L ^ (-1 + 3 * η)) ^ ((k : ℝ) + 3 - δ) * ‖q‖)
    (hUndo : ∀ {u y : x.H.E},
      Graph (x.F.energy.mult fun e : ℝ => (((1 + (L/R) * e) ^ m : ℝ) : ℂ)) u y →
      ∃ w, Graph (x.F.energy.mult fun e : ℝ => (((1 + (L/R) * e) ^ m : ℝ) : ℂ)) (D u) w ∧
        ‖w‖ ≤ L ^ (2 * (m : ℝ) * η + ε) * ‖y‖) :
    ∃ z, Graph (x.F.energy.mult fun e : ℝ => (((1 + (L/R) * e) ^ m : ℝ) : ℂ))
      (D (x.F.free t v - x.J.symm (x.wait t (x.J v)))) z ∧
      ‖z‖ ≤ 2 ^ m * (T * C) * L ^ (-2 + δ + (5 * (m : ℝ) + 9) * η + ε) *
        R ^ (3 : ℕ) * ‖v‖ := by
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hR' : 0 < R := zero_lt_one.trans_le hR
  let u := R * L ^ (-1 + 3 * η)
  have hu : 0 < u := mul_pos hR' (Real.rpow_pos_of_pos hL' _)
  let d := x.F.free t v - x.J.symm (x.wait t (x.J v))
  have hPower (k : ℕ) (hk : k ≤ m) :
      ∃ y, Graph (x.F.energy.mult fun e : ℝ => ((e ^ k : ℝ) : ℂ)) d y ∧
        ‖y‖ ≤ (T * C * ‖v‖) * L * u ^ ((k : ℝ) + 3 - δ) := by
    let M := C * u ^ ((k : ℝ) + 3 - δ) * ‖v‖
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    have hg : Measurable (fun e : ℝ => ((e ^ k : ℝ) : ℂ)) := by fun_prop
    obtain ⟨y, hy, hyn⟩ := response_weighted_cut_wait_comparison x hg hv t hM (by
      intro s hs
      have hFlight := boundedPreserves freqMeas (forwardBB c.hbar (t * s)) hv
      have hNorm : ‖x.F.free (t * s) v‖ = ‖v‖ := (lowerClock_freeUnitary x (t * s)).norm_map v
      simpa only [hNorm] using
        (hGap (x.F.free (t * s) v) (x.F.free (t * s) v')
          (response_free_boundedEnergy (t * s) hBand) hFlight s hs k hk))
    exact ⟨y, hy, hyn.trans ((mul_le_mul_of_nonneg_right hTime hM).trans_eq (by dsimp only [M]; ring))⟩
  obtain ⟨y, hy, hyn⟩ := response_normalized_clockGraph x.F.energy d hL hR hδ hη
    (show 0 ≤ T * C * ‖v‖ by positivity) m hPower
  obtain ⟨z, hz, hzn⟩ := hUndo hy
  refine ⟨z, hz, hzn.trans ((mul_le_mul_of_nonneg_left hyn (Real.rpow_nonneg hL'.le _)).trans_eq ?_)⟩
  calc
    _ = 2 ^ m * (T * C) *
        (L ^ (2 * (m : ℝ) * η + ε) * L ^ (-2 + δ + (3 * (m : ℝ) + 9) * η)) *
        R ^ (3 : ℕ) * ‖v‖ := by ring
    _ = _ := by rw [← Real.rpow_add hL']; ring_nf

end QG.Scalar.Fields
