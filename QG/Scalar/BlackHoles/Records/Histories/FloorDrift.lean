import QG.Scalar.BlackHoles.Records.Histories.FloorConcentration
import QG.Scalar.BlackHoles.Records.Histories.Drift

/-! Exact finite conditional mean identities for the driven mass drift. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

private theorem binomial_weighted_sum (T : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) *
      (T ^ k * (1 - T) ^ (n - k) * (n.choose k : ℝ))) = n * T := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have h (k : ℕ) :
        ((k + 1 : ℕ) : ℝ) * (T ^ (k + 1) * (1 - T) ^ (n + 1 - (k + 1)) *
          ((n + 1).choose (k + 1) : ℝ)) =
          ((n + 1 : ℕ) : ℝ) * T * (T ^ k * (1 - T) ^ (n - k) * (n.choose k : ℝ)) := by
      have hchoose : ((k + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
        exact_mod_cast (show (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k from
          (Nat.mul_comm _ _).trans (Nat.add_one_mul_choose_eq n k).symm)
      rw [Nat.add_sub_add_right, pow_succ]
      calc
        _ = (((k + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ)) *
            (T ^ k * (1 - T) ^ (n - k) * T) := by ring
        _ = _ := by rw [hchoose]; ring
    simp_rw [h]
    rw [← Finset.mul_sum, ← add_pow, add_sub_cancel, one_pow, mul_one]

private theorem binomial_mixture_weighted_sum (w : ℕ → ℝ) (T : ℝ) {m cap : ℕ} (hm : m ≤ cap) :
    (∑ k : Fin (cap + 1), (k.val : ℝ) *
      (∑ n ∈ Finset.Icc k.val m, w n * n.choose k.val * T ^ k.val * (1 - T) ^ (n - k.val))) =
      T * ∑ n ∈ Finset.range (m + 1), (n : ℝ) * w n := by
  have htri (k : ℕ) : Finset.Icc k m = (Finset.range (m + 1)).filter (fun n => k ≤ n) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, and_comm]
  let f (k : ℕ) := (k : ℝ) *
    (∑ n ∈ Finset.Icc k m, w n * n.choose k * T ^ k * (1 - T) ^ (n - k))
  change (∑ k : Fin (cap + 1), f k.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  unfold f
  simp only [htri, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnc : n ≤ cap := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans hm
  have hfilter : (Finset.range (cap + 1)).filter (fun k => k ≤ n) = Finset.range (n + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨And.right, fun hk => ⟨hk.trans hnc, hk⟩⟩
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter, hfilter]
  have hweighted :
      (∑ k ∈ Finset.range (n + 1), (k : ℝ) *
        (w n * (n.choose k : ℝ) * T ^ k * (1 - T) ^ (n - k))) =
      w n * (∑ k ∈ Finset.range (n + 1), (k : ℝ) *
        (T ^ k * (1 - T) ^ (n - k) * (n.choose k : ℝ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hweighted, binomial_weighted_sum]
  ring

private theorem multiplicity_weighted_sum (hR : 0 < R) {s j : ℕ} (hj : 0 < j) :
    (∑ n ∈ Finset.range (s / j + 1), (n : ℝ) * (Driven.multiplicity d R s j n : ℝ)) =
      ∑ k ∈ Finset.range (s / j), (D d R (s - (k + 1) * j) : ℝ) := by
  let m := s / j
  let f (n : ℕ) : ℝ := if n ≤ m then D d R (s - n * j) else 0
  have hterm (n : ℕ) (hn : n ∈ Finset.range (m + 1)) :
      (Driven.multiplicity d R s j n : ℝ) = f n - f (n + 1) := by
    have hn' := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hnj := (Nat.le_div_iff_mul_le hj).mp hn'
    by_cases hnext : n + 1 ≤ m
    · have hnxt := (Nat.le_div_iff_mul_le hj).mp hnext
      have hmono := dimension_mono d hR
        (Nat.sub_le_sub_left (Nat.mul_le_mul_right j (Nat.le_succ n)) s)
      simp only [Driven.multiplicity, f, ite_eq_left hnj, ite_eq_left hnxt, ite_eq_left hn',
        ite_eq_left hnext, Nat.cast_sub hmono]
    · have hnxt : ¬ (n + 1) * j ≤ s := fun h => hnext ((Nat.le_div_iff_mul_le hj).mpr h)
      simp only [Driven.multiplicity, f, ite_eq_left hnj, ite_eq_right hnxt, ite_eq_left hn',
        ite_eq_right hnext, Nat.sub_zero, sub_zero]
  change (∑ n ∈ Finset.range (m + 1), (n : ℝ) * (Driven.multiplicity d R s j n : ℝ)) =
    ∑ k ∈ Finset.range m, (D d R (s - (k + 1) * j) : ℝ)
  calc
    _ = ∑ n ∈ Finset.range (m + 1), (n : ℝ) * (f n - f (n + 1)) := by
      exact Finset.sum_congr rfl fun n hn => by rw [hterm n hn]
    _ = (∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * f (k + 1)) -
        ∑ k ∈ Finset.range m, (k : ℝ) * f (k + 1) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [Finset.sum_range_succ' (fun n : ℕ => (n : ℝ) * f n),
        Finset.sum_range_succ (f := fun n : ℕ => (n : ℝ) * f (n + 1))]
      simp [f]
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
      simp only [f, ite_eq_left hkm, Nat.cast_add, Nat.cast_one]
      ring

/-- Exact thinning of the mean occupation. The right side uses the
rounded-dimension survival probabilities of all nonzero incoming occupations. -/
theorem contactLaw_mean_occupation (hR : 0 < R) (u : t.Port) {s : ℕ}
    (hs : s ≤ s₀) (hs₀ : s ≠ 0) (he : ¬ exception t u s) :
    (∑ k : Fin (s₀ + 1), (k.val : ℝ) * contactLaw t u s k.val) =
      Γ F (t.lineAt u).type (t.lineAt u).degree (massLevel d R s * massLevel d R (t.freq u)) *
        ∑ k ∈ Finset.range (s / t.freq u),
          (D d R (s - (k + 1) * t.freq u) : ℝ) / D d R s := by
  let j := t.freq u
  let T := Γ F (t.lineAt u).type (t.lineAt u).degree (massLevel d R s * massLevel d R j)
  have hj : 0 < j := (t.whole.mapsTo (Set.mem_univ (t.index u))).2.1
  have hcap : s / j ≤ s₀ := (Nat.div_le_self _ _).trans hs
  simp only [contactLaw, ite_eq_right hs₀, ite_eq_right he]
  change (∑ k : Fin (s₀ + 1), (k.val : ℝ) *
    (∑ n ∈ Finset.Icc k.val (s / j), ((Driven.multiplicity d R s j n : ℝ) / D d R s) *
      n.choose k.val * T ^ k.val * (1 - T) ^ (n - k.val))) = _
  rw [binomial_mixture_weighted_sum _ _ hcap]
  have hsum : (∑ n ∈ Finset.range (s / j + 1), (n : ℝ) *
      ((Driven.multiplicity d R s j n : ℝ) / D d R s)) =
      ∑ k ∈ Finset.range (s / j), (D d R (s - (k + 1) * j) : ℝ) / D d R s := by
    simp_rw [← mul_div_assoc, ← Finset.sum_div, multiplicity_weighted_sum hR hj]
  rw [hsum]

/-- The one-tail comparison underlying the finite thermal drift. The first
term bounds integer rounding and the second bounds the curvature of the entropy exponent. -/
theorem dimensionRatio_thermal_error (hR : 0 < R) {s a : ℕ} (ha : a ≤ s) :
    let E := massLevel d R s
    let e := massLevel d R a
    |(D d R (s - a) : ℝ) / D d R s - Real.exp (-(2 * d.rate * E * e))| ≤
      4 * Real.exp (-(d.rate * E ^ 2)) + d.rate * e ^ 2 * Real.exp (-(d.rate * E * e)) := by
  let E := massLevel d R s
  let e := massLevel d R a
  let r := d.rate
  let A := Real.exp (r * (E - e) ^ 2)
  let B := Real.exp (r * E ^ 2)
  let A₀ := (D d R (s - a) : ℝ)
  let B₀ := (D d R s : ℝ)
  have hg : 0 ≤ gap d R := (div_pos d.positive.2.1 hR).le
  have he : 0 ≤ e := mul_nonneg (Nat.cast_nonneg _) hg
  have heE : e ≤ E := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hg
  have hr : 0 ≤ r := d.positive.2.2.2.2.2.1.le
  have hA₀ : A₀ = (⌊A⌋₊ : ℝ) := by
    have hs : massLevel d R (s - a) = E - e := by
      simp only [massLevel, E, e, Nat.cast_sub ha, sub_mul]
    change (⌊Real.exp (r * (massLevel d R (s - a)) ^ 2)⌋₊ : ℝ) = _
    rw [hs]
  have hB₀ : B₀ = (⌊B⌋₊ : ℝ) := rfl
  have hBpos : 0 < B := Real.exp_pos _
  have hBlarge : 1 ≤ B := Real.one_le_exp (mul_nonneg hr (sq_nonneg _))
  have hhalf : B / 2 ≤ B₀ := by
    have hfloor : (1 : ℝ) ≤ ⌊B⌋₊ := by
      exact_mod_cast Nat.le_floor (n := 1) (by simpa only [Nat.cast_one] using hBlarge)
    rw [hB₀]
    linarith [Nat.lt_floor_add_one B]
  have hB₀pos : 0 < B₀ := (half_pos hBpos).trans_le hhalf
  have hAB : A / B ≤ 1 := (div_le_one hBpos).mpr
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr heE) (sub_le_self E he) 2) hr))
  have hfloorA : |A₀ - A| ≤ 1 := by
    rw [hA₀, abs_sub_comm]
    exact Nat.abs_sub_floor_le (Real.exp_pos _).le
  have hfloorB : |B - B₀| ≤ 1 := by
    rw [hB₀]
    exact Nat.abs_sub_floor_le hBpos.le
  have hround : |A₀ / B₀ - A / B| ≤ 4 * Real.exp (-(r * E ^ 2)) := by
    have hsplit : A₀ / B₀ - A / B = ((A₀ - A) + (A / B) * (B - B₀)) / B₀ := by
      field_simp
      ring
    rw [hsplit, abs_div, abs_of_pos hB₀pos]
    calc
      _ ≤ (1 + A / B) / B₀ := by
        apply div_le_div_of_nonneg_right _ hB₀pos.le
        refine (abs_add_le _ _).trans (add_le_add hfloorA ?_)
        rw [abs_mul, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hBpos.le)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hfloorB
          (div_nonneg (Real.exp_pos _).le hBpos.le)
      _ ≤ 2 / B₀ := div_le_div_of_nonneg_right (by linarith) hB₀pos.le
      _ ≤ 2 / (B / 2) := div_le_div_of_nonneg_left (by norm_num) (half_pos hBpos) hhalf
      _ = _ := by rw [Real.exp_neg]; dsimp only [B]; ring
  let x := -(2 * r * E * e)
  let y := r * (E - e) ^ 2 - r * E ^ 2
  have hxy : y - x = r * e ^ 2 := by dsimp only [x, y]; ring
  have hxy' : x ≤ y := sub_nonneg.mp (hxy.symm ▸ mul_nonneg hr (sq_nonneg e))
  have hy : y ≤ -(r * E * e) := by
    have h := mul_nonneg hr (mul_nonneg he (sub_nonneg.mpr heE))
    dsimp only [y]
    nlinarith
  have hcurv : |A / B - Real.exp x| ≤ r * e ^ 2 * Real.exp (-(r * E * e)) := by
    change |Real.exp (r * (E - e) ^ 2) / Real.exp (r * E ^ 2) - Real.exp x| ≤ _
    rw [← Real.exp_sub]
    change |Real.exp y - Real.exp x| ≤ _
    have hmon := Real.exp_le_exp.mpr hxy'
    rw [abs_of_nonneg (sub_nonneg.mpr hmon)]
    have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(y - x))) (Real.exp_pos y).le
    rw [← Real.exp_add, show -(y - x) + y = x by ring] at ht
    have ht' : Real.exp y - Real.exp x ≤ (y - x) * Real.exp y := by linarith
    rw [hxy] at ht'
    exact ht'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) (mul_nonneg hr (sq_nonneg _)))
  change |A₀ / B₀ - Real.exp x| ≤ _
  exact (abs_sub_le _ (A / B) _).trans (add_le_add hround hcurv)

/-- The finite conditional occupation mean compared directly with the thermal
summand used in the deterministic mass ODE. The error displays rounding,
curvature, and the geometric tail above the available mass. -/
theorem contactLaw_mean_occupation_thermal_error (hR : 0 < R) (u : t.Port) {s : ℕ}
    (hs : s ≤ s₀) (hs₀ : s ≠ 0) (he : ¬ exception t u s) :
    let E := massLevel d R s
    let ω := massLevel d R (t.freq u)
    let q := Real.exp (-(2 * d.rate * E * ω))
    let m := s / t.freq u
    |(∑ k : Fin (s₀ + 1), (k.val : ℝ) * contactLaw t u s k.val) -
      nThermal d F (E / R) (t.lineAt u) (t.freq u - 1)| ≤
      (∑ k ∈ Finset.range m,
        let e := massLevel d R ((k + 1) * t.freq u)
        4 * Real.exp (-(d.rate * E ^ 2)) + d.rate * e ^ 2 * Real.exp (-(d.rate * E * e))) +
      q ^ (m + 1) / (1 - q) := by
  let E := massLevel d R s
  let j := t.freq u
  let ω := massLevel d R j
  let v := 2 * d.rate * E * ω
  let q := Real.exp (-v)
  let m := s / j
  let T := Γ F (t.lineAt u).type (t.lineAt u).degree (E * ω)
  let a (k : ℕ) := (D d R (s - (k + 1) * j) : ℝ) / D d R s
  let e (k : ℕ) := massLevel d R ((k + 1) * j)
  let b (k : ℕ) := 4 * Real.exp (-(d.rate * E ^ 2)) + d.rate * e k ^ 2 * Real.exp (-(d.rate * E * e k))
  have hj : 0 < j := (t.whole.mapsTo (Set.mem_univ (t.index u))).2.1
  have hg : 0 < gap d R := div_pos d.positive.2.1 hR
  have hr : 0 < d.rate := d.positive.2.2.2.2.2.1
  have hE : 0 < E := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs₀)) hg
  have hω : 0 < ω := mul_pos (Nat.cast_pos.mpr hj) hg
  have hv : 0 < v := by dsimp only [v]; positivity
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv)
  have hden : 0 < 1 - q := sub_pos.mpr hq₁
  have hT : 0 < T ∧ T ≤ 1 :=
    QG.Scalar.Barriers.transmission_bounds F (t.lineAt u).high (mul_pos hE hω)
  have hslot : E / R * ((((j - 1 : ℕ) : ℝ) + 1) * d.δ) = E * ω := by
    have hindex : (((j - 1 : ℕ) : ℝ) + 1) = (j : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.one_le_of_lt hj)
    rw [hindex]
    simp only [ω, massLevel, gap]
    ring
  have hthermal : nThermal d F (E / R) (t.lineAt u) (j - 1) = T * (q / (1 - q)) := by
    dsimp only [nThermal]
    rw [hslot, show 2 * d.rate * (E / R) * ((((j - 1 : ℕ) : ℝ) + 1) * d.δ) = v by
      rw [mul_assoc, hslot]
      dsimp only [v]
      ring]
    change T / (Real.exp v - 1) = T * (q / (1 - q))
    have hq : q * Real.exp v = 1 := by dsimp only [q]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hden' : Real.exp v - 1 ≠ 0 := sub_ne_zero.mpr ((Real.one_lt_exp_iff.mpr hv).ne')
    field_simp [hden.ne', hden']
    linear_combination -T * hq
  have hfinite : (∑ k ∈ Finset.range m, q ^ (k + 1)) + q ^ (m + 1) / (1 - q) =
      q / (1 - q) := by
    have hgeom : (∑ k ∈ Finset.range m, q ^ k) = (1 - q ^ m) / (1 - q) :=
      (eq_div_iff hden.ne').mpr (by linarith [geom_sum_mul q m])
    simp_rw [pow_succ, ← Finset.sum_mul, hgeom]
    field_simp
    ring
  have hpoint (k : ℕ) (hk : k ∈ Finset.range m) : |a k - q ^ (k + 1)| ≤ b k := by
    have hks : (k + 1) * j ≤ s := (Nat.le_div_iff_mul_le hj).mp (Finset.mem_range.mp hk)
    have hpow : q ^ (k + 1) = Real.exp (-(2 * d.rate * E * e k)) := by
      dsimp only [q]
      rw [← Real.exp_nat_mul]
      congr 1
      simp only [e, v, ω, massLevel, Nat.cast_mul]
      ring
    rw [hpow]
    exact dimensionRatio_thermal_error (d := d) hR hks
  change |(∑ k : Fin (s₀ + 1), (k.val : ℝ) * contactLaw t u s k.val) -
    nThermal d F (E / R) (t.lineAt u) (j - 1)| ≤ (∑ k ∈ Finset.range m, b k) +
      q ^ (m + 1) / (1 - q)
  rw [contactLaw_mean_occupation t hR u hs hs₀ he, hthermal]
  change |T * (∑ k ∈ Finset.range m, a k) - T * (q / (1 - q))| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos hT.1, ← hfinite]
  refine (mul_le_mul_of_nonneg_right hT.2 (abs_nonneg _)).trans ?_
  rw [one_mul, sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpoint)
  · rw [abs_of_nonneg (div_nonneg (pow_nonneg hq₀.le _) hden.le)]

/-- On a positive mass interval the curvature error has a summable frequency
envelope. The two other errors are exponentially small in the squared mass. -/
theorem contactLaw_mean_occupation_thermal_uniform {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Barrier} {R : ℝ} {s₀ : ℕ}
      (t : Schedule F d R s₀), 0 < R → ∀ (u : t.Port) (s : ℕ), s ≤ s₀ → s ≠ 0 → ¬ exception t u s →
      let E := massLevel d R s
      let j := t.freq u
      let ν := d.δ * (j : ℝ)
      let ω := massLevel d R j
      x₀ ≤ E / R →
      |(∑ k : Fin (s₀ + 1), (k.val : ℝ) * contactLaw t u s k.val) -
        nThermal d F (E / R) (t.lineAt u) (j - 1)| ≤
        4 * (s / j : ℕ) * Real.exp (-(d.rate * E ^ 2)) +
          C * ω ^ 2 * Real.exp (-(d.rate * x₀ * ν / 2)) +
          Real.exp (-(2 * d.rate * E ^ 2)) / (1 - Real.exp (-(2 * d.rate * x₀ * d.δ))) := by
  let r := d.rate
  let g := Real.exp (-(r * x₀ * d.δ / 2))
  let M := ∑' k : ℕ, (k : ℝ) ^ 2 * g ^ k
  have hr : 0 < r := d.positive.2.2.2.2.2.1
  have hδ : 0 < d.δ := d.positive.2.1
  have hg : 0 < g := Real.exp_pos _
  have hg₁ : g < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hgN : ‖g‖ < 1 := by rw [Real.norm_of_nonneg hg.le]; exact hg₁
  have hsum : Summable (fun k : ℕ => (k : ℝ) ^ 2 * g ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hgN
  have hM : 0 ≤ M := tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (pow_nonneg hg.le _)
  refine ⟨r * M, mul_nonneg hr.le hM, ?_⟩
  intro F R s₀ t hR u s hs hs₀ he
  dsimp only
  intro hx
  let E := massLevel d R s
  let j := t.freq u
  let ν := d.δ * (j : ℝ)
  let ω := massLevel d R j
  let m := s / j
  let q := Real.exp (-(2 * r * E * ω))
  let q₀ := Real.exp (-(2 * r * x₀ * d.δ))
  have hj : 0 < j := (t.whole.mapsTo (Set.mem_univ (t.index u))).2.1
  have hν : d.δ ≤ ν := by
    change d.δ ≤ d.δ * (j : ℝ)
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_of_lt hj
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hj' hδ.le
  have hν₀ : 0 < ν := hδ.trans_le hν
  have hω : 0 < ω := mul_pos (Nat.cast_pos.mpr hj) (div_pos hδ hR)
  have hE : 0 < E := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs₀)) (div_pos hδ hR)
  have hscale : r * x₀ * ν ≤ r * E * ω := by
    have heq : r * E * ω = r * (E / R) * ν := by simp only [ω, ν, massLevel, gap]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hr.le) (hδ.le.trans hν)
  have hrateFloor : r * x₀ * d.δ ≤ r * E * ω :=
    (mul_le_mul_of_nonneg_left hν (mul_nonneg hr.le hx₀.le)).trans hscale
  have hTail : q ^ (m + 1) / (1 - q) ≤ Real.exp (-(2 * r * E ^ 2)) / (1 - q₀) := by
    have hq : q ≤ q₀ := Real.exp_le_exp.mpr (by linarith)
    have hq₀ : q₀ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    have hMass : E ≤ ((m + 1 : ℕ) : ℝ) * ω := by
      have hs' : s < (m + 1) * j := (Nat.div_lt_iff_lt_mul hj).mp (Nat.lt_succ_self m)
      have hcast : (s : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (j : ℝ) := by exact_mod_cast hs'.le
      dsimp only [E, ω, massLevel]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcast (div_pos hδ hR).le
    have hnum : q ^ (m + 1) ≤ Real.exp (-(2 * r * E ^ 2)) := by
      dsimp only [q]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hMass (show 0 ≤ 2 * r * E by positivity)
      nlinarith
    exact (div_le_div_of_nonneg_right hnum (sub_pos.mpr (hq.trans_lt hq₀)).le).trans
      (div_le_div_of_nonneg_left (Real.exp_pos _).le (sub_pos.mpr hq₀) (sub_le_sub_left hq _))
  have hcurv : (∑ k ∈ Finset.range m,
        r * (massLevel d R ((k + 1) * j)) ^ 2 *
          Real.exp (-(r * E * massLevel d R ((k + 1) * j)))) ≤
      (r * M) * ω ^ 2 * Real.exp (-(r * x₀ * ν / 2)) := by
    let z := Real.exp (-(r * x₀ * ν / 2))
    have hz : 0 < z := Real.exp_pos _
    have hpoint (k : ℕ) :
        r * (massLevel d R ((k + 1) * j)) ^ 2 *
          Real.exp (-(r * E * massLevel d R ((k + 1) * j))) ≤
        (r * ω ^ 2 * z) * (((k + 1 : ℕ) : ℝ) ^ 2 * g ^ (k + 1)) := by
      let l : ℝ := ((k + 1 : ℕ) : ℝ)
      have hl : 1 ≤ l := by
        dsimp only [l]
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      have heq : massLevel d R ((k + 1) * j) = l * ω := by
        simp only [l, ω, massLevel, Nat.cast_mul, mul_assoc]
      have hh₁ := mul_le_mul_of_nonneg_right hl
        (show 0 ≤ r * x₀ * ν / 2 by positivity)
      have hh₂ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hν (mul_nonneg hr.le hx₀.le)) (zero_le_one.trans hl)
      have hh₃ := mul_le_mul_of_nonneg_left hscale (zero_le_one.trans hl)
      have hexp : Real.exp (-(r * E * (l * ω))) ≤ z * g ^ (k + 1) := by
        dsimp only [z, g]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        change -(r * E * (l * ω)) ≤ -(r * x₀ * ν / 2) + l * -(r * x₀ * d.δ / 2)
        nlinarith
      rw [heq]
      refine (mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ r * (l * ω) ^ 2)).trans_eq ?_
      change r * (l * ω) ^ 2 * (z * g ^ (k + 1)) =
        (r * ω ^ 2 * z) * (l ^ 2 * g ^ (k + 1))
      ring
    have hgeo : (∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) ^ 2 * g ^ (k + 1)) ≤ M := by
      have hh := hsum.sum_le_tsum (Finset.range (m + 1))
        (fun k _ => mul_nonneg (sq_nonneg (k : ℝ)) (pow_nonneg hg.le _))
      rw [Finset.sum_range_succ'] at hh
      simpa only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] using hh
    calc
      _ ≤ ∑ k ∈ Finset.range m, (r * ω ^ 2 * z) * (((k + 1 : ℕ) : ℝ) ^ 2 * g ^ (k + 1)) :=
        Finset.sum_le_sum fun k _ => hpoint k
      _ ≤ (r * ω ^ 2 * z) * M := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = _ := by dsimp only [z]; ring
  refine (contactLaw_mean_occupation_thermal_error t hR u hs hs₀ he).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [mul_left_comm (m : ℝ) 4, ← mul_assoc]
  exact add_le_add (add_le_add_right hcurv _) hTail

theorem contactLaw_mean_occupation_thermal_compact (hR : 0 < R) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : t.Port) (s : ℕ), s ≤ s₀ → s ≠ 0 → ¬ exception t u s →
      let E := massLevel d R s
      let j := t.freq u
      let ν := d.δ * (j : ℝ)
      let ω := massLevel d R j
      x₀ ≤ E / R →
      |(∑ k : Fin (s₀ + 1), (k.val : ℝ) * contactLaw t u s k.val) -
        nThermal d F (E / R) (t.lineAt u) (j - 1)| ≤
        4 * (s / j : ℕ) * Real.exp (-(d.rate * E ^ 2)) +
          C * ω ^ 2 * Real.exp (-(d.rate * x₀ * ν / 2)) +
          Real.exp (-(2 * d.rate * E ^ 2)) / (1 - Real.exp (-(2 * d.rate * x₀ * d.δ))) := by
  obtain ⟨C, hC, hbound⟩ := contactLaw_mean_occupation_thermal_uniform (d := d) hx₀
  exact ⟨C, hC, hbound t hR⟩

/-- The unscaled thermal mass increment at the actual port and incoming level. -/
def thermalContactLevelIncrement (u : t.Port) (s : ℕ) : ℝ :=
  -(d.δ * (t.freq u : ℝ)) *
    nThermal d F (massLevel d R s / R) (t.lineAt u) (t.freq u - 1)

/-- Accumulated discrepancy between the finite predictable mass drift and
the sum of thermal increments evaluated at the same actual parent levels. -/
theorem contactMeanPrefix_thermal_error_uniform {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Barrier} {R : ℝ} {s₀ : ℕ}
      (t : Schedule F d R s₀), 0 < R → ∀ (floor : ℕ) (π : Path t) (m : ℕ),
      1 < D d R floor → x₀ ≤ massLevel d R floor / R →
      (∀ u : t.Port, u.val < m → floor ≤ prior t π u.val) →
      |contactMeanPrefix t (contactLevelIncrement t d.δ) π m -
        ∑ u : t.Port, if u.val < m then thermalContactLevelIncrement t u (prior t π u.val) else 0| ≤
        ∑ u : t.Port, if u.val < m then
          let s := prior t π u.val
          let E := massLevel d R s
          let j := t.freq u
          let ν := d.δ * (j : ℝ)
          let ω := massLevel d R j
          ν * (4 * (s / j : ℕ) * Real.exp (-(d.rate * E ^ 2)) +
            C * ω ^ 2 * Real.exp (-(d.rate * x₀ * ν / 2)) +
            Real.exp (-(2 * d.rate * E ^ 2)) / (1 - Real.exp (-(2 * d.rate * x₀ * d.δ))))
        else 0 := by
  obtain ⟨C, hC, hCbound⟩ := contactLaw_mean_occupation_thermal_uniform (d := d) hx₀
  refine ⟨C, hC, ?_⟩
  intro F R s₀ t hR floor π m hfloor hxFloor halive
  unfold contactMeanPrefix
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  by_cases hu : u.val < m
  · simp only [ite_eq_left hu]
    let s := prior t π u.val
    let ν := d.δ * (t.freq u : ℝ)
    have hν : 0 ≤ ν := mul_nonneg d.positive.2.1.le (Nat.cast_nonneg _)
    have hd : 1 < D d R s := hfloor.trans_le (dimension_mono d hR (halive u hu))
    have hs : s ≠ 0 := by
      intro h
      rw [h, zeroLevel] at hd
      exact (Nat.lt_irrefl _) hd
    have he : ¬ exception t u s := by
      intro h
      rw [h.2.2.2] at hd
      exact (Nat.lt_irrefl _) hd
    have hx : x₀ ≤ massLevel d R s / R := hxFloor.trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (halive u hu))
          (div_pos d.positive.2.1 hR).le) hR.le)
    have hbound := hCbound t hR u s (Nat.sub_le _ _) hs he hx
    have hmean :
        (∑ k : Fin (s₀ + 1), contactLaw t u s k.val * contactLevelIncrement t d.δ u s k) =
        -ν * ∑ k : Fin (s₀ + 1), (k.val : ℝ) * contactLaw t u s k.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ν, contactLevelIncrement, Nat.cast_mul]
      ring
    change |(∑ k : Fin (s₀ + 1), contactLaw t u s k.val * contactLevelIncrement t d.δ u s k) -
      thermalContactLevelIncrement t u s| ≤ _
    rw [hmean, thermalContactLevelIncrement, ← mul_sub, abs_mul, abs_neg, abs_of_nonneg hν]
    exact mul_le_mul_of_nonneg_left hbound hν
  · simp [hu]

theorem contactMeanPrefix_thermal_error (hR : 0 < R) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (floor : ℕ) (π : Path t) (m : ℕ),
      1 < D d R floor → x₀ ≤ massLevel d R floor / R →
      (∀ u : t.Port, u.val < m → floor ≤ prior t π u.val) →
      |contactMeanPrefix t (contactLevelIncrement t d.δ) π m -
        ∑ u : t.Port, if u.val < m then thermalContactLevelIncrement t u (prior t π u.val) else 0| ≤
        ∑ u : t.Port, if u.val < m then
          let s := prior t π u.val
          let E := massLevel d R s
          let j := t.freq u
          let ν := d.δ * (j : ℝ)
          let ω := massLevel d R j
          ν * (4 * (s / j : ℕ) * Real.exp (-(d.rate * E ^ 2)) +
            C * ω ^ 2 * Real.exp (-(d.rate * x₀ * ν / 2)) +
            Real.exp (-(2 * d.rate * E ^ 2)) / (1 - Real.exp (-(2 * d.rate * x₀ * d.δ))))
        else 0 := by
  obtain ⟨C, hC, hbound⟩ := contactMeanPrefix_thermal_error_uniform (d := d) hx₀
  exact ⟨C, hC, hbound t hR⟩

/-- The thermal increment evaluated at a reference mass in unscaled level units. -/
def thermalReferenceContactIncrement (u : t.Port) (x : ℝ) : ℝ :=
  -(d.δ * (t.freq u : ℝ)) * nThermal d F (x / R ^ 2) (t.lineAt u) (t.freq u - 1)

/-- The drift estimate needed by discrete Grönwall follows from the finite
thermal comparison, a thermal quadrature estimate, and a local Lipschitz bound. -/
theorem contactMeanPrefix_compare_of_thermal
    (π : Path t) {m : ℕ} (hm : m ≤ t.slots * t.rounds) (reference L : ℕ → ℝ)
    {εfinite εquad : ℝ}
    (hfinite : |contactMeanPrefix t (contactLevelIncrement t d.δ) π m -
      ∑ u : t.Port, if u.val < m then thermalContactLevelIncrement t u (prior t π u.val) else 0| ≤ εfinite)
    (hquad : |d.δ * s₀ +
      (∑ u : t.Port, if u.val < m then thermalReferenceContactIncrement t u (reference u.val) else 0) -
      reference m| ≤ εquad)
    (hLip : ∀ u : t.Port, u.val < m →
      |thermalContactLevelIncrement t u (prior t π u.val) -
        thermalReferenceContactIncrement t u (reference u.val)| ≤
          L u.val * |d.δ * (prior t π u.val : ℝ) - reference u.val|) :
    |d.δ * s₀ + contactMeanPrefix t (contactLevelIncrement t d.δ) π m - reference m| ≤
      (εfinite + εquad) + ∑ i ∈ Finset.range m, L i * |d.δ * (prior t π i : ℝ) - reference i| := by
  let A := contactMeanPrefix t (contactLevelIncrement t d.δ) π m
  let B := ∑ u : t.Port, if u.val < m then thermalContactLevelIncrement t u (prior t π u.val) else 0
  let C := ∑ u : t.Port, if u.val < m then thermalReferenceContactIncrement t u (reference u.val) else 0
  let b (i : ℕ) := L i * |d.δ * (prior t π i : ℝ) - reference i|
  have hBC : |B - C| ≤ ∑ i ∈ Finset.range m, b i := by
    calc
      _ ≤ ∑ u : t.Port, if u.val < m then b u.val else 0 := by
        dsimp only [B, C]
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        by_cases hu : u.val < m
        · simpa only [ite_eq_left hu] using hLip u hu
        · simp [hu]
      _ = _ := by
        change (∑ u : Fin (t.slots * t.rounds), (fun j : ℕ => if j < m then b j else 0) u.val) = _
        rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < m then b j else 0), ← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨And.right, fun hi => ⟨hi.trans_le hm, hi⟩⟩
  change |d.δ * s₀ + A - reference m| ≤ _
  rw [show d.δ * s₀ + A - reference m =
    (A - B) + (d.δ * s₀ + C - reference m) + (B - C) by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hfinite hquad)) hBC)


end QG.Scalar.Records
