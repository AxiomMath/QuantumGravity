import QG.Scalar.Fields.Occupation.SpatialEnergy
import QG.Scalar.Fields.Transfers.WindowCore
import QG.Spectral.Calculus

/-! Rounded-energy exhaustion of the fitted column graph. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Fields
open ScalarModel BH Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c} {s : Schedule}

private theorem chi_support (s : Schedule) {j : ℕ} {e : ℝ} (h : s.χ j e ≠ 0) :
    e ∈ Icc (r j / 2) (2 * r j) :=
  (s.support j).2.1 (subset_closure h)

private theorem chi_borel (c : Constants) (s : Schedule) (j : ℕ) :
    IsBoundedBorel (fun t => (s.χ j (t / c.mass) : ℂ)) := by
  have hc := ((s.support j).1 0).continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc (α := ℝ)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨(hc.measurable.comp (measurable_id.div_const c.mass)).complex_ofReal, max C 0, fun t => ?_⟩
  rw [Complex.norm_real]
  by_cases ht : s.χ j (t / c.mass) = 0
  · simpa only [ht, norm_zero] using le_max_right C (0 : ℝ)
  · exact (hC _ (chi_support s ht)).trans (le_max_left C 0)

private theorem freeWindow_wave (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (s : Schedule) (j n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, S.wave n (freeWindow x (s.χ j) v) k =
      (s.χ j (sumEnergy c k id) : ℂ) • S.wave n v k := by
  have hg := graphBounded x.F.energy (chi_borel c s j) v
  change Graph (x.F.energy.mult (fun t => (s.χ j (t / c.mass) : ℂ))) v
    (freeWindow x (s.χ j) v) at hg
  rw [hF] at hg
  filter_upwards [(S.energy_graph (chi_borel c s j).1 _ _).mp hg n] with k hk
  simpa only [freeTotal_div_mass] using hk

private theorem freeEnergy_comparison {n : ℕ} (c : Constants) (k : Shell n) :
    Guard.A c k ≤ sumEnergy c k id ∧ sumEnergy c k id ≤ 2 * Guard.A c k := by
  refine ⟨(guardA_bounds c k).2.1, ?_⟩
  have h : (1 / 2 : ℝ) ≤ (64 / 65 : ℝ) ^ 16 := by norm_num
  have hn : 0 ≤ sumEnergy c k id := Finset.sum_nonneg fun i _ => by
    unfold id frequency Constants.length
    positivity
  linarith [(mul_le_mul_of_nonneg_right h hn).trans (guardA_bounds c k).1]

/-- The dyadic cutoff of the rounded-energy resolution. -/
def roundedCoreProjection (S : Sectors x.H) (c : Constants) (N : ℕ) : Op x.H :=
  ((roundedObservable c).spectral S).P (Iic (r N))

private theorem roundedCoreProjection_wave (S : Sectors x.H) (N n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, S.wave n (roundedCoreProjection S c N v) k =
      if Guard.A c k ≤ r N then S.wave n v k else 0 :=
  (roundedObservable c).spectral_event S _ measurableSet_Iic n v

private theorem roundedCoreProjection_star (S : Sectors x.H) (N : ℕ) :
    IsStarProjection (roundedCoreProjection S c N) := by
  let A := (roundedObservable c).spectral S
  refine ⟨?_, A.symm _ measurableSet_Iic⟩
  change A.P (Iic (r N)) * A.P (Iic (r N)) = A.P (Iic (r N))
  rw [← A.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]

/-- Dyadic rounded projections tend strongly to the identity. -/
theorem roundedCoreProjection_strong (S : Sectors x.H) (v : x.H.E) :
    Tendsto (fun N => roundedCoreProjection S c N v) atTop (𝓝 v) := by
  let A := (roundedObservable c).spectral S
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have ht := boundedTendsto A (l := atTop) (u := fun n : ℕ => ind (Iic (r n)))
    (fun _ => indBB measurableSet_Iic) bbOne v (C := 1)
    (Eventually.of_forall fun n => ae_of_all _ fun e => by
      by_cases h : e ∈ Iic (r n) <;> simp [ind, h])
    (ae_of_all _ fun e => tendsto_const_nhds.congr' (by
      filter_upwards [hr.eventually (eventually_ge_atTop e)] with n hn
      exact (indicator_of_mem (show e ∈ Iic (r n) from hn) _).symm))
  simp only [boundedInd _ measurableSet_Iic, boundedOne] at ht
  exact ht

/-- Each rounded cutoff lies in a bounded free-energy spectral range. -/
theorem roundedCoreProjection_mem_core (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (N : ℕ) (v : x.H.E) : core x (roundedCoreProjection S c N v) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (c.mass * (2 * r N))
  let z := roundedCoreProjection S c N v
  refine ⟨M, S.ext fun n => ?_⟩
  have hb := indBB (s := Iic (M : ℝ)) measurableSet_Iic
  have hg := graphBounded x.F.energy hb z
  rw [boundedInd _ measurableSet_Iic, hF] at hg
  filter_upwards [(S.energy_graph hb.1 _ _).mp hg n, roundedCoreProjection_wave S N n v] with k hk hz
  rw [hF, hk]
  change ind (Iic (M : ℝ)) (freeTotal c.hbar k).1 • S.wave n z k = S.wave n z k
  change S.wave n z k = _ at hz
  by_cases h : Guard.A c k ≤ r N
  · have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
    have hd := (freeEnergy_comparison c k).2.trans (mul_le_mul_of_nonneg_left h (by norm_num))
    rw [← freeTotal_div_mass] at hd
    have ht : (freeTotal c.hbar k).1 ≤ (M : ℝ) :=
      ((div_le_iff₀ hm).mp hd).trans (by simpa only [mul_comm] using hM)
    simp [ind, ht]
  · simp [hz, h]

private theorem freeWindow_projection_wave (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (s : Schedule) (N j n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, S.wave n (freeWindow x (s.χ j) (roundedCoreProjection S c N v)) k =
      if Guard.A c k ≤ r N then (s.χ j (sumEnergy c k id) : ℂ) • S.wave n v k else 0 := by
  filter_upwards [freeWindow_wave S hF s j n (roundedCoreProjection S c N v),
    roundedCoreProjection_wave S N n v] with k hw hq
  rw [hw, hq]
  split <;> simp

private theorem freeWindow_commute_roundedCoreProjection (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (s : Schedule) (N j : ℕ) :
    Commute (freeWindow x (s.χ j)) (roundedCoreProjection S c N) := by
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  filter_upwards [freeWindow_projection_wave S hF s N j n v,
    roundedCoreProjection_wave S N n (freeWindow x (s.χ j) v),
    freeWindow_wave S hF s j n v] with k hw hq hf
  simp only [mul_apply_eq_comp, hw, hq, hf]

private theorem r_mono : Monotone r :=
  fun _ _ h => pow_le_pow_right₀ (by norm_num) h

private theorem freeWindow_proj_eq_of_low (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (s : Schedule) {N j : ℕ} (hlow : j < N - 2) (v : x.H.E) :
    freeWindow x (s.χ j) (roundedCoreProjection S c N v) = freeWindow x (s.χ j) v := by
  apply S.ext
  intro n
  filter_upwards [freeWindow_projection_wave S hF s N j n v, freeWindow_wave S hF s j n v]
    with k hw hf
  rw [hw, hf]
  by_cases hχ : s.χ j (sumEnergy c k id) = 0
  · simp [hχ]
  · have hrj : 2 * r j = r (j + 1) := by simp [r, pow_succ, mul_comm]
    have hA := (freeEnergy_comparison c k).1.trans
      ((chi_support s hχ).2.trans (hrj ▸ r_mono (show j + 1 ≤ N by omega)))
    exact ite_eq_left hA

private theorem freeWindow_proj_eq_of_high (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (s : Schedule) {N j : ℕ} (hhigh : N + 2 < j) (v : x.H.E) :
    freeWindow x (s.χ j) (roundedCoreProjection S c N v) = 0 := by
  apply S.ext
  intro n
  have hz : S.wave n (0 : x.H.E) =ᵐ[volume] 0 := by simpa using S.wave_smul n (0 : ℂ) v
  filter_upwards [freeWindow_projection_wave S hF s N j n v, hz] with k hw hzero
  rw [hw, hzero]
  by_cases hχ : s.χ j (sumEnergy c k id) = 0
  · simp [hχ]
  · have hNr := r_mono (show N + 3 ≤ j by omega)
    rw [show r (N + 3) = r N * 8 by norm_num [r, pow_add]] at hNr
    have hp : 0 < r N := by unfold r; positivity
    have hl := (chi_support s hχ).1
    have hu := (freeEnergy_comparison c k).2
    exact ite_eq_right (by linarith)

private theorem freeWindow_error_norm (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (s : Schedule) (N j : ℕ) (v : x.H.E) :
    ‖freeWindow x (s.χ j) ((1 - roundedCoreProjection S c N) v)‖ ≤ ‖freeWindow x (s.χ j) v‖ := by
  let W := freeWindow x (s.χ j)
  let Q := roundedCoreProjection S c N
  have hc := (Commute.one_right W).sub_right (freeWindow_commute_roundedCoreProjection S hF s N j)
  change ‖W ((1 - Q) v)‖ ≤ ‖W v‖
  have he : W ((1 - Q) v) = (1 - Q) (W v) := DFunLike.congr_fun hc.eq v
  rw [he]
  have hnorm : ‖1 - Q‖ ≤ 1 := (roundedCoreProjection_star S (c := c) N).one_sub.norm_le
  calc
    _ ≤ ‖1 - Q‖ * ‖W v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖W v‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hnorm (norm_nonneg (W v))

/-- The fitted column errors on rounded-cut inputs are square summable and vanish in
square sum along a strict exhaustion subsequence. The row comparison is the one
given by the lower and upper bounds on the spectral clip. -/
theorem fittedColumn_error_subseq (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (s : Schedule) (U : ℕ → Op x.H) (T : Op x.H)
    (hT : ∀ N, Commute T (roundedCoreProjection S c N))
    (hzero : ∀ j < s.floor, U j = 0)
    (hfactor : ∀ j ≥ s.floor, ∃ V : Op x.H, U j = V * freeWindow x (s.χ j))
    (hlo : ∀ j ≥ s.floor, ∀ u : x.H.E,
      r j / selectorWeight (r j) * ‖freeWindow x (s.χ j) u‖ ^ 2 ≤ ‖U j u‖ ^ 2)
    (hhi : ∀ j ≥ s.floor, ∀ u : x.H.E,
      ‖U j u‖ ^ 2 ≤ r j * selectorWeight (r j) * ‖freeWindow x (s.χ j) u‖ ^ 2)
    (v : x.H.E) (hv : Summable (fun j => ‖U j (T v)‖ ^ 2)) :
    (∀ N, Summable (fun j => ‖U j (T ((1 - roundedCoreProjection S c N) v))‖ ^ 2)) ∧
      ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun n => ∑' j, ‖U j (T ((1 - roundedCoreProjection S c (ns n)) v))‖ ^ 2)
          atTop (𝓝 0) := by
  let u := T v
  let E (N : ℕ) : Op x.H := 1 - roundedCoreProjection S c N
  let err (N j : ℕ) : ℝ := ‖U j (T (E N v))‖ ^ 2
  have hcomm (N : ℕ) : T (E N v) = E N u :=
    DFunLike.congr_fun ((Commute.one_right T).sub_right (hT N)).eq v
  have hwindow (N j : ℕ) :
      freeWindow x (s.χ j) (E N u) = freeWindow x (s.χ j) u -
        freeWindow x (s.χ j) (roundedCoreProjection S c N u) := by
    simp only [E, sub_apply, one_apply_eq_self, map_sub]
  have hbelow (N j : ℕ) (hjN : j < N - 2) : err N j = 0 := by
    by_cases hj : s.floor ≤ j
    · obtain ⟨V, hV⟩ := hfactor j hj
      have he : U j (T (E N v)) = 0 := by
        rw [hcomm, hV, mul_apply_eq_comp, hwindow, freeWindow_proj_eq_of_low S hF s hjN,
          sub_self, map_zero]
      simp only [err, he, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    · simp [err, hzero j (lt_of_not_ge hj)]
  have habove (N j : ℕ) (hjN : N + 2 < j) : |err N j| ≤ ‖U j (T v)‖ ^ 2 := by
    by_cases hj : s.floor ≤ j
    · obtain ⟨V, hV⟩ := hfactor j hj
      have he : U j (T (E N v)) = U j u := by
        simp only [hcomm, hV, mul_apply_eq_comp, hwindow,
          freeWindow_proj_eq_of_high S hF s hjN, sub_zero]
      simp only [err, he, abs_pow, abs_norm, u, le_refl]
    · simp [err, hzero j (lt_of_not_ge hj)]
  have hmiddle (N j : ℕ) : |err N j| ≤ 1 * selectorWeight (r j) ^ 2 * ‖U j (T v)‖ ^ 2 := by
    rw [one_mul, abs_of_nonneg (sq_nonneg _)]
    by_cases hj : s.floor ≤ j
    · let w := selectorWeight (r j)
      have hw : 0 < w := lt_of_lt_of_le (by norm_num) (selectorWeight_lower (r j))
      have hr : 0 < r j := by unfold r; positivity
      have hW := pow_le_pow_left₀ (norm_nonneg _)
        (freeWindow_error_norm S hF s N j u) 2
      change ‖U j (T (E N v))‖ ^ 2 ≤ w ^ 2 * ‖U j u‖ ^ 2
      rw [hcomm]
      calc
        _ ≤ r j * w * ‖freeWindow x (s.χ j) (E N u)‖ ^ 2 := hhi j hj _
        _ ≤ r j * w * ‖freeWindow x (s.χ j) u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hW (mul_nonneg hr.le hw.le)
        _ = w ^ 2 * (r j / w * ‖freeWindow x (s.χ j) u‖ ^ 2) := by field_simp [hw.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (hlo j hj u) (sq_nonneg w)
    · simp [err, hzero j (lt_of_not_ge hj)]
  simpa only [err, E, abs_pow, abs_norm] using
    selectorWeight_column_error_subseq hv (fun _ => sq_nonneg _) 2 zero_le_one err
      hbelow (fun N j _ => hmiddle N j) habove

end QG.Scalar.Fields
