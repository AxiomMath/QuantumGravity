import QG.Scalar.BlackHoles.Records.Histories.ThermalRoundDrift
import QG.Scalar.BlackHoles.Records.Histories.ThermalNoiseTransport
import QG.Scalar.BlackHoles.Records.Histories.ThermalCharacteristic
import QG.Scalar.BlackHoles.Records.Histories.ThermalMassWindow

/-! Gaussian comparison for chronologically propagated, stopped contact noise. -/

noncomputable section

open Filter Set
open scoped Classical Matrix Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

private theorem pathProbability_contact_expectation_complex (hR : 0 < R) (u : t.Port)
    (f : Path t → ℂ)
    (hf : ∀ π π' : Path t, (∀ j : t.Port, j.val < u.val → π j = π' j) → f π = f π')
    (G : ℕ → Fin (s₀ + 1) → ℂ) :
    (∑ π : Path t, (probability t π : ℂ) * (f π * G (prior t π u.val) (π u))) =
      ∑ π : Path t, (probability t π : ℂ) *
        (f π * ∑ k : Fin (s₀ + 1), (contactLaw t u (prior t π u.val) k.val : ℂ) *
          G (prior t π u.val) k) := by
  have hRe := pathProbability_contact_expectation t hR u (fun π => (f π).re)
    (fun π π' h => congrArg Complex.re (hf π π' h))
  have hIm := pathProbability_contact_expectation t hR u (fun π => (f π).im)
    (fun π π' h => congrArg Complex.im (hf π π' h))
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, mul_sub, Finset.sum_sub_distrib]
    rw [hRe (fun s k => (G s k).re), hIm (fun s k => (G s k).im)]
  · simp only [Complex.im_sum, Complex.re_sum, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, mul_add, Finset.sum_add_distrib]
    rw [hRe (fun s k => (G s k).im), hIm (fun s k => (G s k).re)]

/-- The scaled stopped contact innovation in an arbitrary deterministic row.
Taking that row to be constant on a round gives its projected martingale
increment after deterministic transport. -/
def thermalNoiseContact (A B : t.Port → ℝ) (live : t.Port → ℕ → Prop)
    (u : t.Port) (s : ℕ) (k : Fin (s₀ + 1)) : ℝ :=
  if live u s then contactCentered t (contactCovarianceIncrement t (A u) (B u)) u s k / R else 0

/-- The characteristic function at a fixed row of the actual stopped contact
noise through a chronological prefix. The projection row includes the test
frequency. -/
def thermalNoiseCharacteristic (A B : t.Port → ℝ) (live : t.Port → ℕ → Prop) (m : ℕ) : ℂ :=
  ∑ π : Path t, (probability t π : ℂ) *
    Complex.exp (((∑ u : t.Port, if u.val < m then thermalNoiseContact t A B live u
      (prior t π u.val) (π u) else 0 : ℝ) : ℂ) * Complex.I)

/-- The scaled predictable variance of the chronological innovation. -/
def thermalNoiseContactVariance (A B : t.Port → ℝ) (live : t.Port → ℕ → Prop)
    (u : t.Port) (s : ℕ) : ℝ :=
  if live u s then contactProjectedVariance t (A u) (B u) u s / R ^ 2 else 0

private theorem thermalNoiseContact_variance_eq (A B : t.Port → ℝ) (live : t.Port → ℕ → Prop)
    (u : t.Port) (s : ℕ) :
    (∑ k : Fin (s₀ + 1), contactLaw t u s k.val * thermalNoiseContact t A B live u s k ^ 2) =
      thermalNoiseContactVariance t A B live u s := by
  simp only [thermalNoiseContact, thermalNoiseContactVariance]
  split_ifs
  · simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div, contactProjectedVariance]
  · simp

/-- Exact finite characteristic-function comparison for the actual path law.
The Gaussian variances v are deterministic for each chronological port. -/
theorem thermalNoiseCharacteristic_gaussian_error (hR : 0 < R)
    (A B : t.Port → ℝ) (live : t.Port → ℕ → Prop) (v : t.Port → ℝ) (hv : ∀ u, 0 ≤ v u)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) :
    ‖thermalNoiseCharacteristic t A B live m -
      (Real.exp (-(∑ u : t.Port, if u.val < m then v u else 0) / 2) : ℂ)‖ ≤
      ∑ u : t.Port, if u.val < m then
        ∑ π : Path t, probability t π *
          (4 * (∑ k : Fin (s₀ + 1), contactLaw t u (prior t π u.val) k.val *
            |thermalNoiseContact t A B live u (prior t π u.val) k| ^ 3) +
            |thermalNoiseContactVariance t A B live u (prior t π u.val) - v u| / 2 + v u ^ 2)
        else 0 := by
  let X (j : ℕ) (π : Path t) := if hj : j < t.slots * t.rounds then
    thermalNoiseContact t A B live ⟨j, hj⟩ (prior t π j) (π ⟨j, hj⟩) else 0
  let κ (j : ℕ) (π : Path t) (k : Fin (s₀ + 1)) :=
    if hj : j < t.slots * t.rounds then contactLaw t ⟨j, hj⟩ (prior t π j) k.val else 0
  let Y (j : ℕ) (π : Path t) (k : Fin (s₀ + 1)) :=
    if hj : j < t.slots * t.rounds then
      thermalNoiseContact t A B live ⟨j, hj⟩ (prior t π j) k else 0
  let V (j : ℕ) := if hj : j < t.slots * t.rounds then v ⟨j, hj⟩ else 0
  let phase (j : ℕ) (π : Path t) :=
    Complex.exp (((∑ i ∈ Finset.range j, X i π : ℝ) : ℂ) * Complex.I)
  have hphase (j : ℕ) (π π' : Path t)
      (h : ∀ u : t.Port, u.val < j → π u = π' u) : phase j π = phase j π' := by
    apply congrArg (fun z : ℝ => Complex.exp ((z : ℂ) * Complex.I))
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    dsimp only [X]
    split_ifs with hi'
    · have hp := prior_eq_of_prefix_agrees t (fun u hu => h u (hu.trans hi))
      rw [hp, h ⟨i, hi'⟩ hi]
    · rfl
  have hκs (j : ℕ) (hj : j < m) (π : Path t) : ∑ k, κ j π k = 1 := by
    simpa only [κ, dite_eq_left (hj.trans_le hm)] using
      contactLaw_sum t hR ⟨j, hj.trans_le hm⟩ (s := prior t π j) (Nat.sub_le _ _)
  have hκm (j : ℕ) (hj : j < m) (π : Path t) : ∑ k, κ j π k * Y j π k = 0 := by
    simp only [κ, Y, dite_eq_left (hj.trans_le hm), thermalNoiseContact]
    split_ifs
    · simp only [← mul_div_assoc, ← Finset.sum_div,
        contactCentered_mean_zero t hR _ _ (s := prior t π j) (Nat.sub_le _ _), zero_div]
    · simp
  have hcond (j : ℕ) (hj : j < m) :
      (∑ π : Path t, (probability t π : ℂ) * phase (j + 1) π) =
        ∑ π : Path t, (probability t π : ℂ) * phase j π *
          (∑ k, (κ j π k : ℂ) * Complex.exp ((Y j π k : ℂ) * Complex.I)) := by
    have hj' := hj.trans_le hm
    let u : t.Port := ⟨j, hj'⟩
    have h := pathProbability_contact_expectation_complex t hR u (phase j)
      (hphase j) (fun s k => Complex.exp ((thermalNoiseContact t A B live u s k : ℂ) * Complex.I))
    have hstep (π : Path t) :
        phase (j + 1) π = phase j π *
          Complex.exp ((thermalNoiseContact t A B live u (prior t π j) (π u) : ℂ) * Complex.I) := by
      simp only [phase, Finset.sum_range_succ, Complex.ofReal_add, add_mul, Complex.exp_add,
        X, dite_eq_left hj', u]
    simpa only [κ, Y, dite_eq_left hj', hstep, mul_assoc, u] using h
  have h := martingaleCharacteristic_gaussian_error (probability t) (path_probability_nonneg t hR)
    (path_probability_sum t hR) X κ Y V m
    (fun j hj => by simpa only [V, dite_eq_left (hj.trans_le hm)] using hv ⟨j, hj.trans_le hm⟩)
    (fun j hj π k => by simpa only [κ, dite_eq_left (hj.trans_le hm)] using
        contactLaw_nonneg t hR ⟨j, hj.trans_le hm⟩ (prior t π j) k.val)
    hκs hκm hcond
  have hprefix (f : ℕ → ℝ) :
      (∑ i ∈ Finset.range m, f i) = ∑ u : t.Port, if u.val < m then f u.val else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < m then f i else 0), ← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hi => ⟨hi.trans_le hm, hi⟩, And.right⟩
  have hport (u : t.Port) : u.val < t.slots * t.rounds := u.isLt
  simpa only [hprefix, X, κ, Y, V, hport, dite_true, Fin.eta, thermalNoiseContact_variance_eq,
    thermalNoiseCharacteristic] using h


private theorem projected_centered_eq (A B : ℝ) (u : t.Port) (s : ℕ) (k : Fin (s₀ + 1)) :
    contactCentered t (contactCovarianceIncrement t A B) u s k =
      A * contactCentered t (contactLevelIncrement t d.δ) u s k +
      B * contactCentered t (contactSurprisalIncrement t) u s k := by
  simp only [contactCentered, contactCovarianceIncrement, mul_add, Finset.sum_add_distrib]
  have h (C : ℝ) (f : Fin (s₀ + 1) → ℝ) :
      (∑ l, contactLaw t u s l.val * (C * f l)) =
        C * ∑ l, contactLaw t u s l.val * f l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h, h]
  ring

private theorem pow_abs_add_le (n : ℕ) (hn : 1 ≤ n) (x y : ℝ) :
    |x + y| ^ n ≤ 2 ^ n * (|x| ^ n + |y| ^ n) := by
  have h := convexOn_rpow (p := (n : ℝ)) (by exact_mod_cast hn)
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hx : |x| ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr (abs_nonneg x)
  have hy : |y| ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr (abs_nonneg y)
  have hhalf := h.2 hx hy hh hh (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul, Real.rpow_natCast] at hhalf
  calc
    _ ≤ (|x| + |y|) ^ n := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) _
    _ = 2 ^ n * ((1 / 2) * |x| + (1 / 2) * |y|) ^ n := by
      rw [← mul_pow]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hhalf.trans
      (add_le_add (mul_le_of_le_one_left (by positivity) (by norm_num))
        (mul_le_of_le_one_left (by positivity) (by norm_num)))) (by positivity)

private theorem abs_pow_le_secondExp {c : ℝ} (hc : 0 < c) (n : ℕ) (z : ℝ) :
    |z| ^ (n + 2) ≤ ((n.factorial : ℝ) / c ^ n) * (z ^ 2 * Real.exp (c * |z|)) := by
  have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h := (div_le_iff₀ hf).mp
    (Real.pow_div_factorial_le_exp (c * |z|) (mul_nonneg hc.le (abs_nonneg _)) n)
  rw [mul_pow, mul_comm (c ^ n)] at h
  have h' := (le_div_iff₀ (pow_pos hc n)).mpr h
  calc
    _ = |z| ^ n * z ^ 2 := by rw [pow_add, sq_abs]
    _ ≤ (Real.exp (c * |z|) * n.factorial / c ^ n) * z ^ 2 :=
      mul_le_mul_of_nonneg_right h' (sq_nonneg _)
    _ = _ := by ring

/-- At fixed design a positive live guard gives a common geometric frequency
envelope for every integral absolute moment of order at least two. The bound
is conditional on the actual parent and uniform in bounded deterministic rows. -/
theorem thermalNoiseContact_moment_decay_uniform (d : Mesh) {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (n : ℕ) :
    ∃ C ≥ 0, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ {F R s₀} (t : Schedule F d R s₀), 0 < R →
      ∀ (A B : t.Port → ℝ) (live : t.Port → ℕ → Prop),
      (∀ u, |A u| ≤ L ∧ |B u| ≤ L) →
      (∀ u s, live u s → s ≠ 0 ∧ ¬ exception t u s ∧ a ≤ massLevel d R s / R) →
      ∀ u s, s ≤ s₀ →
        (∑ k : Fin (s₀ + 1), contactLaw t u s k.val * |thermalNoiseContact t A B live u s k| ^ (n + 2)) ≤
          C * ρ ^ (t.freq u) / R ^ (n + 2) := by
  have hr := d.positive.2.2.2.2.2.1
  let q := d.rate * a
  have hq : 0 < q := mul_pos hr ha
  let c := min (q / 4) (1 / 4)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  obtain ⟨E, hE, hEbound⟩ :=
    contactLevelCentered_secondExp_decay_uniform (d := d) hq hc.le (min_le_left _ _)
  obtain ⟨S, hS, hSbound⟩ :=
    contactSurprisalCentered_secondExp_decay_uniform (d := d) hq hc.le (min_le_right _ _)
  let ρ := Real.exp (-(q / 2) * d.δ)
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ₁ : ρ < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (half_pos hq)) d.positive.2.1)
  let H := (n.factorial : ℝ) / c ^ n
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  refine ⟨2 ^ (n + 2) * L ^ (n + 2) * (H * E + H * S), by positivity, ρ, ⟨hρ, hρ₁⟩, ?_⟩
  intro F R s₀ t hR A B live hAB hlive u s hs
  by_cases hl : live u s
  · obtain ⟨hs₀, he, ha'⟩ := hlive u s hl
    have hm : q ≤ d.rate * massLevel d R s / R := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ha' hr.le
    let X := contactCentered t (contactLevelIncrement t d.δ) u s
    let Y := contactCentered t (contactSurprisalIncrement t) u s
    let p (k : Fin (s₀ + 1)) := contactLaw t u s k.val
    let w := Real.exp (-(q / 2) * (d.δ * (t.freq u : ℝ)))
    have hw : w = ρ ^ t.freq u := by
      dsimp only [w, ρ]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hX : (∑ k, p k * |X k| ^ (n + 2)) ≤ H * E * w := by
      calc
        _ ≤ ∑ k, p k * (H * (X k ^ 2 * Real.exp (c * |X k|))) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (abs_pow_le_secondExp hc n _) (contactLaw_nonneg t hR u s k.val)
        _ = H * (∑ k, p k * (X k ^ 2 * Real.exp (c * |X k|))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (hEbound t hR u s hs hs₀ he hm) hH).trans_eq (by ring)
    have hY : (∑ k, p k * |Y k| ^ (n + 2)) ≤ H * S * w := by
      calc
        _ ≤ ∑ k, p k * (H * (Y k ^ 2 * Real.exp (c * |Y k|))) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (abs_pow_le_secondExp hc n _) (contactLaw_nonneg t hR u s k.val)
        _ = H * (∑ k, p k * (Y k ^ 2 * Real.exp (c * |Y k|))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (hSbound t hR u s hs hs₀ he hm) hH).trans_eq (by ring)
    let J : ℝ := 2 ^ (n + 2) * L ^ (n + 2)
    have hJ : 0 ≤ J := by dsimp only [J]; positivity
    have hpow (k : Fin (s₀ + 1)) :
        |A u * X k + B u * Y k| ^ (n + 2) ≤ J * (|X k| ^ (n + 2) + |Y k| ^ (n + 2)) := by
      refine (pow_abs_add_le (n + 2) (by omega) _ _).trans ?_
      simp only [abs_mul, mul_pow, J, mul_assoc]
      rw [mul_add (L ^ (n + 2))]
      exact mul_le_mul_of_nonneg_left
        (add_le_add
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hAB u).1 _) (by positivity))
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hAB u).2 _) (by positivity)))
        (by positivity)
    simp only [thermalNoiseContact, ite_eq_left hl, projected_centered_eq, abs_div, abs_of_pos hR,
      div_pow, ← mul_div_assoc, ← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hR.le _)
    rw [← hw]
    change (∑ k, p k * |A u * X k + B u * Y k| ^ (n + 2)) ≤ J * (H * E + H * S) * w
    calc
      _ ≤ ∑ k, p k * (J * (|X k| ^ (n + 2) + |Y k| ^ (n + 2))) := Finset.sum_le_sum
        fun k _ => mul_le_mul_of_nonneg_left (hpow k) (contactLaw_nonneg t hR u s k.val)
      _ = J * ((∑ k, p k * |X k| ^ (n + 2)) + ∑ k, p k * |Y k| ^ (n + 2)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add hX hY) hJ).trans_eq (by ring)
  · simp only [thermalNoiseContact, ite_eq_right hl, abs_zero, zero_pow (by omega : n + 2 ≠ 0),
      mul_zero, Finset.sum_const_zero]
    positivity


private theorem roundAbove_ordinary_eventually (d : Mesh) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ R : ℝ in atTop, ∀ {F s₀} (t : Schedule F d R s₀) u s,
      thermalRoundAbove t a u s → s ≠ 0 ∧ ¬ exception t u s ∧ a ≤ massLevel d R s / R := by
  have hr := d.positive.2.2.2.2.2.1
  filter_upwards [eventually_ge_atTop (max a⁻¹ (d.rate * a)⁻¹)] with R hR F s₀ t u s hs
  have hp := (inv_pos.mpr ha).trans_le ((le_max_left _ _).trans hR)
  have hm : a * R ≤ massLevel d R s := (le_div_iff₀ hp).mp hs
  have h₁ : 1 ≤ massLevel d R s := by
    calc
      _ = a * a⁻¹ := (mul_inv_cancel₀ ha.ne').symm
      _ ≤ a * R := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hR) ha.le
      _ ≤ _ := hm
  have h₂ : 1 ≤ d.rate * massLevel d R s := by
    calc
      _ = (d.rate * a) * (d.rate * a)⁻¹ := (mul_inv_cancel₀ (mul_pos hr ha).ne').symm
      _ ≤ (d.rate * a) * R :=
        mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hR) (by positivity)
      _ = d.rate * (a * R) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hr.le
  have hd : 2 ≤ D d R s := by
    apply Nat.le_floor
    have h := mul_le_mul h₂ h₁ zero_le_one (zero_le_one.trans h₂)
    rw [one_mul, mul_assoc, ← pow_two] at h
    change (2 : ℝ) ≤ Real.exp (d.rate * massLevel d R s ^ 2)
    linarith only [h, Real.add_one_le_exp (d.rate * massLevel d R s ^ 2)]
  refine ⟨?_, ?_, hs⟩
  · intro hz
    rw [hz, zeroLevel] at hd
    omega
  · intro he
    rw [he.2.2.2] at hd
    omega

/-- The sum of the conditional absolute moments over an actual chronological
prefix is uniformly bounded at the fluctuation scale, even pathwise before
averaging. Orders three and four give O(R⁻¹) and O(R⁻²) over a quadratic
calendar. -/
theorem thermalNoiseContact_prefixMoment_bound (d : Mesh) {a L H : ℝ}
    (ha : 0 < a) (hL : 0 ≤ L) (hH : 0 ≤ H) (n : ℕ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop, 0 < R ∧ ∀ {F s₀} (t : Schedule F d R s₀),
      (t.rounds : ℝ) ≤ H * R ^ 2 → ∀ (A B : t.Port → ℝ),
      (∀ u, |A u| ≤ L ∧ |B u| ≤ L) → ∀ (m : ℕ) (π : Path t),
      (∑ u : t.Port, if u.val < m then
        ∑ k : Fin (s₀ + 1), contactLaw t u (prior t π u.val) k.val *
          |thermalNoiseContact t A B (thermalRoundAbove t a) u (prior t π u.val) k| ^ (n + 2)
        else 0) ≤ C / R ^ n := by
  obtain ⟨C, hC, ρ, hρ, hbound⟩ := thermalNoiseContact_moment_decay_uniform d ha hL n
  let Q := (d.list.card : ℝ) * (ρ / (1 - ρ))
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity [hρ.1, sub_pos.mpr hρ.2]
  refine ⟨C * H * Q, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), roundAbove_ordinary_eventually d ha]
    with R hR hord
  refine ⟨hR, ?_⟩
  intro F s₀ t hround A B hAB m π
  have hgeo := ((hasSum_geometric_of_lt_one hρ.1.le hρ.2).mul_left ρ)
  have hsum : (∑ u : t.Port, ρ ^ t.freq u) ≤ (t.rounds : ℝ) * Q := by
    have hj (u : t.Port) : t.freq u - 1 + 1 = t.freq u :=
      Nat.sub_add_cancel (t.whole.mapsTo (Set.mem_univ (t.index u))).2.1
    have ht : (∑ u : t.Port, ρ ^ t.freq u) =
        (t.rounds : ℝ) * ∑ a ∈ d.list, ∑ j ∈ Finset.range (jMax d R), ρ ^ (j + 1) := by
      simpa only [hj] using thermalPorts_sum t (fun _ j => ρ ^ (j + 1))
    rw [ht, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [show ρ / (1 - ρ) = ∑' j : ℕ, ρ * ρ ^ j by rw [hgeo.tsum_eq, div_eq_mul_inv]]
    simpa only [pow_succ'] using (hgeo.summable.sum_le_tsum (Finset.range (jMax d R))
      (fun j _ => by positivity [hρ.1]))
  calc
    _ ≤ ∑ u : t.Port, C * ρ ^ t.freq u / R ^ (n + 2) := by
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs
      · exact hbound t hR A B (thermalRoundAbove t a) hAB (hord t) u _ (Nat.sub_le _ _)
      · positivity [hρ.1]
    _ = C * (∑ u : t.Port, ρ ^ t.freq u) / R ^ (n + 2) := by
      rw [Finset.mul_sum, Finset.sum_div]
    _ ≤ C * ((t.rounds : ℝ) * Q) / R ^ (n + 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC) (pow_nonneg hR.le _)
    _ ≤ C * ((H * R ^ 2) * Q) / R ^ (n + 2) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hround hQ) hC) (pow_nonneg hR.le _)
    _ = _ := by rw [pow_add]; field_simp

private theorem thermalNoise_sum_complete_rounds (n : ℕ) (hn : n ≤ t.rounds) (f : t.Port → ℝ) :
    (∑ u : t.Port, if u.val < t.slots * n then f u else 0) =
      ∑ r : Fin n, ∑ i : Fin t.slots, f (thermalRoundPort t (Fin.castLE hn r) i) := by
  let g (j : ℕ) := if hj : j < t.slots * t.rounds then f ⟨j, hj⟩ else 0
  have hg (u : t.Port) : g u.val = f u := by simp only [g, dite_eq_left u.isLt, Fin.eta]
  simp only [← hg]
  rw [thermalPrefix_sum_rounds t g _ (Nat.mul_le_mul_left _ hn)]
  have hs := t.nonempty
  rw [Nat.mul_div_cancel_left n hs, Nat.mul_mod_right, Finset.range_zero, Finset.sum_empty, add_zero,
    ← Fin.sum_univ_eq_sum_range]
  rfl

/-- The round containing an actual port, indexed chronologically. -/
def thermalNoisePortRound (u : t.Port) : Fin t.rounds :=
  ⟨u.val / t.slots, (Nat.div_lt_iff_lt_mul t.nonempty).mpr (by simpa [Nat.mul_comm] using u.isLt)⟩

@[simp] theorem thermalNoisePortRound_roundPort (r : Fin t.rounds) (i : Fin t.slots) :
    thermalNoisePortRound t (thermalRoundPort t r i) = r := by
  apply Fin.ext
  simp only [thermalNoisePortRound, thermalRoundPort_val, Nat.add_mul_div_left _ _ t.nonempty,
    Nat.div_eq_of_lt i.isLt, zero_add]

/-- The tested row propagated from the completion of a round to the terminal
date. -/
def thermalNoiseRoundTransportRow (row : Fin 2 → ℝ) (terminal : ℝ) (r : Fin t.rounds)
    (j : Fin 2) : ℝ :=
  ∑ i : Fin 2, row i * thermalNoiseTransport t terminal
    (thermalPrefixDate t (t.slots * (r.val + 1))) i j

/-- The transported row used by an actual chronological contact. -/
def thermalNoiseTransportRow (row : Fin 2 → ℝ) (terminal : ℝ) (u : t.Port) (j : Fin 2) : ℝ :=
  thermalNoiseRoundTransportRow t row terminal (thermalNoisePortRound t u) j


private theorem contactProjectedVariance_expand (A B : ℝ) (u : t.Port) (s : ℕ) :
    contactProjectedVariance t A B u s =
      (A ^ 2 - A * B) * contactProjectedVariance t 1 0 u s +
      (B ^ 2 - A * B) * contactProjectedVariance t 0 1 u s +
      (A * B) * contactProjectedVariance t 1 1 u s := by
  simp only [contactProjectedVariance, Finset.mul_sum, ← Finset.sum_add_distrib,
    projected_centered_eq, one_mul, zero_mul, add_zero, zero_add]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem thermalProjectedCovarianceModal_expand (A B x : ℝ) (i : ModeIndex) (j : ℕ) :
    thermalProjectedCovarianceModal d F A B x i j =
      (A ^ 2 - A * B) * thermalProjectedCovarianceModal d F 1 0 x i j +
      (B ^ 2 - A * B) * thermalProjectedCovarianceModal d F 0 1 x i j +
      (A * B) * thermalProjectedCovarianceModal d F 1 1 x i j := by
  unfold thermalProjectedCovarianceModal
  ring

private def stoppedPortVariance (A B a : ℝ) (u : t.Port) (π : Path t) : ℝ :=
  let s := prior t π u.val
  if thermalRoundAbove t a u s then contactProjectedVariance t A B u s else 0

private def frozenPortVariance (A B x : ℝ) (u : t.Port) : ℝ :=
  thermalProjectedCovarianceModal d F A B x (t.lineAt u) (t.freq u - 1)

def thermalNoiseRoundVarianceDiscrepancy (A B a x : ℝ) (r : Fin t.rounds) (π : Path t) : ℝ :=
  ∑ i : Fin t.slots, |stoppedPortVariance t A B a (thermalRoundPort t r i) π -
    frozenPortVariance t A B x (thermalRoundPort t r i)|

private theorem frozenPortVariance_nonneg (A B : ℝ) {x : ℝ} (hx : 0 < x) (u : t.Port) :
    0 ≤ frozenPortVariance t A B x u := by
  have h := (nThermal_pos d F hx (t.lineAt u) (t.freq u - 1)).le
  unfold frozenPortVariance thermalProjectedCovarianceModal
  positivity

private theorem frozenPortVariance_slot (A B x : ℝ) (r : Fin t.rounds) (i : Fin t.slots) :
    frozenPortVariance t A B x (thermalRoundPort t r i) =
      thermalProjectedCovarianceModal d F A B x (t.line i) (t.j i - 1) := by
  simp only [frozenPortVariance, Schedule.lineAt, Schedule.freq, thermalRoundPort_index]

private theorem roundVariance_singleDirection (d : Mesh) (F : Barrier)
    {a b M : ℝ} (ha : 0 < a) (hab : a < b) (A B : ℝ) :
    ∃ C ≥ 0, ∀ {ε : ℝ}, 0 < ε → ∃ η > 0, ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀), massLevel d R s₀ / R ≤ M →
        ∀ (r : Fin t.rounds) (π : Path t) {x : ℝ}, x ∈ Icc b M →
          thermalNoiseRoundVarianceDiscrepancy t A B a x r π ≤ C ∧
          ((∀ i : Fin t.slots, |thermalRoundMass t r π i.val - x| < η) →
            thermalNoiseRoundVarianceDiscrepancy t A B a x r π ≤ ε) := by
  obtain ⟨D, hD, ρ, hρ, hDom⟩ := thermalProjectedCovarianceModal_decay d ha A B
  let W (j : ℕ) := (D * ρ) * ρ ^ j
  have hW₀ (j : ℕ) : 0 ≤ W j := by dsimp only [W]; positivity [hρ.1]
  have hW := ((hasSum_geometric_of_lt_one hρ.1.le hρ.2).mul_left (D * ρ)).summable
  let C := 1 + 2 * ((d.list.card : ℝ) * ∑' j, W j)
  have hsum₀ : 0 ≤ ∑' j, W j := tsum_nonneg hW₀
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro ε hε
  let e := min 1 (ε / 2)
  have he : 0 < e := lt_min one_pos (half_pos hε)
  obtain ⟨η₀, hη₀, hChange⟩ := thermalRoundModalCovariance_uniformChange d F
    (b := M) ha A B (half_pos hε)
  obtain ⟨R₀, hR₀, hParent⟩ := thermalRound_actualParentCovariance_uniform d ha A B he
  let η := min η₀ (b - a)
  have hη : 0 < η := lt_min hη₀ (sub_pos.mpr hab)
  refine ⟨η, hη, ?_⟩
  filter_upwards [eventually_ge_atTop R₀, roundAbove_ordinary_eventually d ha]
    with R hR hord s₀ t hcap r π x hx
  let y (i : Fin t.slots) := thermalRoundMass t r π i.val
  let m (i : Fin t.slots) (z : ℝ) :=
    thermalProjectedCovarianceModal d F A B z (t.line i) (t.j i - 1)
  let s (i : Fin t.slots) := prior t π (thermalRoundPort t r i).val
  have hp := hR₀.trans_le hR
  have hy (i : Fin t.slots) : y i = massLevel d R (s i) / R := by
    simp only [y, s, thermalRoundMass, thermalRoundPort_val, Nat.add_comm]
  have hx' : x ∈ Icc a M := ⟨hab.le.trans hx.1, hx.2⟩
  have hbnd (i : Fin t.slots) (z : ℝ) (hz : a ≤ z) : |m i z| ≤ W (t.j i - 1) := by
    obtain ⟨h₀, h₁⟩ := hDom F (t.line i) (t.j i - 1) hz
    rw [abs_of_nonneg h₀]
    exact h₁.trans_eq (by unfold W; rw [pow_succ']; ring)
  let error (i : Fin t.slots) :=
    let u := thermalRoundPort t r i
    if thermalRoundAbove t a u (s i) then |contactProjectedVariance t A B u (s i) - m i (y i)| else 0
  have herror : ∑ i, error i ≤ e := by
    simpa only [error, s, m, hy, Schedule.lineAt, Schedule.freq, thermalRoundPort_index] using
      hParent t hR r π (thermalRoundAbove t a) (hord t)
  have hsumW : (∑ i : Fin t.slots, W (t.j i - 1)) ≤ (d.list.card : ℝ) * ∑' j, W j :=
    thermalSlots_sum_le t W hW hW₀
  have hlocal (i : Fin t.slots) :
      |stoppedPortVariance t A B a (thermalRoundPort t r i) π -
        frozenPortVariance t A B x (thermalRoundPort t r i)| ≤ error i + 2 * W (t.j i - 1) := by
    rw [frozenPortVariance_slot]
    change |stoppedPortVariance t A B a (thermalRoundPort t r i) π - m i x| ≤ _
    simp only [stoppedPortVariance, error, s]
    split_ifs with hl
    · have hpos : a ≤ y i := by rw [hy]; exact hl
      exact (abs_sub_le _ (m i (y i)) _).trans
        (add_le_add le_rfl ((abs_sub _ _).trans
          ((add_le_add (hbnd i _ hpos) (hbnd i _ hx'.1)).trans_eq (by ring))))
    · rw [zero_sub, abs_neg, zero_add]
      exact (hbnd i _ hx'.1).trans (le_mul_of_one_le_left (hW₀ _) (by norm_num))
  constructor
  · apply (Finset.sum_le_sum fun i _ => hlocal i).trans
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (herror.trans (min_le_left _ _))
      (mul_le_mul_of_nonneg_left hsumW (by norm_num))
  · intro hclose
    have ha' (i : Fin t.slots) : a ≤ y i := by
      have h := (abs_lt.mp (hclose i)).1
      have hη' : η ≤ b - a := min_le_right _ _
      linarith only [h, hη', hx.1]
    have hupper (i : Fin t.slots) : y i ≤ M := by
      rw [hy]
      apply le_trans _ hcap
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
          (div_pos d.positive.2.1 hp).le) hp.le
    have hchange := hChange t hx' y (fun i =>
      ⟨⟨ha' i, hupper i⟩, (hclose i).trans_le (min_le_left _ _)⟩)
    calc
      _ ≤ ∑ i : Fin t.slots, (error i + |m i (y i) - m i x|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [frozenPortVariance_slot]
        change |stoppedPortVariance t A B a (thermalRoundPort t r i) π - m i x| ≤ _
        have hl : thermalRoundAbove t a (thermalRoundPort t r i) (s i) := by
          have h := ha' i
          rw [hy] at h
          exact h
        simpa only [stoppedPortVariance, error, s, ite_eq_left hl] using
          abs_sub_le (contactProjectedVariance t A B (thermalRoundPort t r i) (s i)) (m i (y i)) (m i x)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact (add_le_add (herror.trans (min_le_right _ _)) hchange).trans_eq (by ring)

private theorem roundVarianceDiscrepancy_expand (A B a x : ℝ) (r : Fin t.rounds) (π : Path t) :
    thermalNoiseRoundVarianceDiscrepancy t A B a x r π ≤
      |A ^ 2 - A * B| * thermalNoiseRoundVarianceDiscrepancy t 1 0 a x r π +
      |B ^ 2 - A * B| * thermalNoiseRoundVarianceDiscrepancy t 0 1 a x r π +
      |A * B| * thermalNoiseRoundVarianceDiscrepancy t 1 1 a x r π := by
  unfold thermalNoiseRoundVarianceDiscrepancy
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let u := thermalRoundPort t r i
  let E (a' b' : ℝ) := stoppedPortVariance t a' b' a u π - frozenPortVariance t a' b' x u
  change |E A B| ≤ |A ^ 2 - A * B| * |E 1 0| + |B ^ 2 - A * B| * |E 0 1| + |A * B| * |E 1 1|
  have he : E A B = (A ^ 2 - A * B) * E 1 0 + (B ^ 2 - A * B) * E 0 1 + A * B * E 1 1 := by
    simp only [E, stoppedPortVariance, frozenPortVariance]
    rw [thermalProjectedCovarianceModal_expand A B]
    split_ifs
    · rw [contactProjectedVariance_expand t A B]
      ring
    · ring
  rw [he]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq
    (by rw [abs_mul, abs_mul, abs_mul])

/-- Uniform pathwise control of the summed absolute predictable-variance
discrepancy on a stopped round, with an arbitrarily small bound when its
actual parent masses stay close to the reference. -/
theorem thermalNoiseRound_varianceDiscrepancy_uniform (d : Mesh) (F : Barrier)
    {a b M L : ℝ} (ha : 0 < a) (hab : a < b) (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ {ε : ℝ}, 0 < ε → ∃ η > 0, ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀), massLevel d R s₀ / R ≤ M →
        ∀ (r : Fin t.rounds) (π : Path t) {A B x : ℝ},
          |A| ≤ L → |B| ≤ L → x ∈ Icc b M →
          thermalNoiseRoundVarianceDiscrepancy t A B a x r π ≤ C ∧
          ((∀ i : Fin t.slots, |thermalRoundMass t r π i.val - x| < η) →
            thermalNoiseRoundVarianceDiscrepancy t A B a x r π ≤ ε) := by
  obtain ⟨C₀, hC₀, h0⟩ := roundVariance_singleDirection d F (M := M) ha hab 1 0
  obtain ⟨C₁, hC₁, h1⟩ := roundVariance_singleDirection d F (M := M) ha hab 0 1
  obtain ⟨C₂, hC₂, h2⟩ := roundVariance_singleDirection d F (M := M) ha hab 1 1
  let K := 1 + 2 * L ^ 2
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K * (C₀ + C₁ + C₂), by positivity, ?_⟩
  intro ε hε
  let e := ε / (3 * K)
  have he : 0 < e := by dsimp only [e]; positivity
  obtain ⟨η₀, hη₀, h0⟩ := h0 he
  obtain ⟨η₁, hη₁, h1⟩ := h1 he
  obtain ⟨η₂, hη₂, h2⟩ := h2 he
  refine ⟨min η₀ (min η₁ η₂), lt_min hη₀ (lt_min hη₁ hη₂), ?_⟩
  filter_upwards [h0, h1, h2] with R h0 h1 h2 s₀ t hcap r π A B x hA hB hx
  have habs : |A * B| ≤ L ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul hA hB (abs_nonneg _) hL
  have hfactor (v : ℝ) (hv : |v| ≤ L) : |v ^ 2 - A * B| ≤ K := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hv' := pow_le_pow_left₀ (abs_nonneg v) hv 2
    dsimp only [K]
    linarith only [hv', habs]
  have hsum (U V W : ℝ) (hU : thermalNoiseRoundVarianceDiscrepancy t 1 0 a x r π ≤ U)
      (hV : thermalNoiseRoundVarianceDiscrepancy t 0 1 a x r π ≤ V)
      (hW : thermalNoiseRoundVarianceDiscrepancy t 1 1 a x r π ≤ W) :
      thermalNoiseRoundVarianceDiscrepancy t A B a x r π ≤ K * (U + V + W) := by
    refine (roundVarianceDiscrepancy_expand t A B a x r π).trans ?_
    rw [mul_add, mul_add]
    exact add_le_add (add_le_add
      (mul_le_mul (hfactor A hA) hU (Finset.sum_nonneg fun _ _ => abs_nonneg _) hK.le)
      (mul_le_mul (hfactor B hB) hV (Finset.sum_nonneg fun _ _ => abs_nonneg _) hK.le))
      (mul_le_mul (habs.trans (by dsimp [K]; nlinarith [sq_nonneg L])) hW
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) hK.le)
  obtain ⟨h₀, h₀'⟩ := h0 t hcap r π hx
  obtain ⟨h₁, h₁'⟩ := h1 t hcap r π hx
  obtain ⟨h₂, h₂'⟩ := h2 t hcap r π hx
  refine ⟨hsum _ _ _ h₀ h₁ h₂, ?_⟩
  intro hclose
  refine (hsum _ _ _ (h₀' fun i => (hclose i).trans_le (min_le_left _ _))
    (h₁' fun i => (hclose i).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    (h₂' fun i => (hclose i).trans_le ((min_le_right _ _).trans (min_le_right _ _)))).trans_eq ?_
  unfold e
  field_simp
  ring


/-- The deterministic variance of a port evaluated at its round's reference
mass, with the same row and fluctuation normalization as the innovation. -/
def thermalNoiseReferencePortVariance (A B x : Fin t.rounds → ℝ) (u : t.Port) : ℝ :=
  let r := thermalNoisePortRound t u
  frozenPortVariance t (A r) (B r) (x r) u / R ^ 2

/-- The history leaves the requested tolerance around some frozen round mass. -/
def thermalNoiseRoundMassError {n : ℕ} (hn : n ≤ t.rounds) (x : Fin t.rounds → ℝ) (η : ℝ)
    (π : Path t) : Prop :=
  ∃ (r : Fin n) (i : Fin t.slots),
    η ≤ |thermalRoundMass t (Fin.castLE hn r) π i.val - x (Fin.castLE hn r)|

/-- The total expected absolute error of the tested predictable variances
from deterministic frozen port variances. The only path-dependent error
remaining is the probability of failing the round mass tolerance. -/
theorem thermalNoiseVariance_prefix_bound (d : Mesh) (F : Barrier)
    {a b M L H : ℝ} (ha : 0 < a) (hab : a < b) (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ {ε : ℝ}, 0 < ε → ∃ η > 0, ∀ᶠ R : ℝ in atTop,
      0 < R ∧ ∀ {s₀ : ℕ} (t : Schedule F d R s₀), massLevel d R s₀ / R ≤ M →
        (t.rounds : ℝ) ≤ H * R ^ 2 → ∀ {n : ℕ} (hn : n ≤ t.rounds) (A B x : Fin t.rounds → ℝ),
          (∀ r : Fin n, |A (Fin.castLE hn r)| ≤ L ∧ |B (Fin.castLE hn r)| ≤ L ∧
            x (Fin.castLE hn r) ∈ Icc b M) →
          (∑ u : t.Port, if u.val < t.slots * n then
            ∑ π : Path t, probability t π *
              |thermalNoiseContactVariance t (A ∘ thermalNoisePortRound t) (B ∘ thermalNoisePortRound t)
                (thermalRoundAbove t a) u (prior t π u.val) - thermalNoiseReferencePortVariance t A B x u|
            else 0) ≤ H * (ε + C * pathEventWeight t (thermalNoiseRoundMassError t hn x η)) := by
  obtain ⟨C, hC, h⟩ := thermalNoiseRound_varianceDiscrepancy_uniform d F (M := M) ha hab hL
  refine ⟨C, hC, ?_⟩
  intro ε hε
  obtain ⟨η, hη, hbound⟩ := h hε
  refine ⟨η, hη, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hbound] with R hR hround
  refine ⟨hR, ?_⟩
  intro s₀ t hcap hN n hn A B x hgood
  let bad := thermalNoiseRoundMassError t hn x η
  have hb0 : 0 ≤ pathEventWeight t bad := by
    refine Finset.sum_nonneg fun π _ => ?_
    split_ifs
    · exact path_probability_nonneg t hR π
    · rfl
  have hErr (r : Fin n) (π : Path t) :
      thermalNoiseRoundVarianceDiscrepancy t (A (Fin.castLE hn r)) (B (Fin.castLE hn r))
        a (x (Fin.castLE hn r)) (Fin.castLE hn r) π ≤ ε + (if bad π then C else 0) := by
    obtain ⟨hA, hB, hx⟩ := hgood r
    obtain ⟨hC', hε'⟩ := hround t hcap (Fin.castLE hn r) π hA hB hx
    split_ifs with hb
    · exact hC'.trans (le_add_of_nonneg_left hε.le)
    · rw [add_zero]
      exact hε' (fun i => lt_of_not_ge fun hbad => hb ⟨r, i, hbad⟩)
  rw [thermalNoise_sum_complete_rounds t n hn]
  calc
    _ = ∑ r : Fin n, (∑ π : Path t, probability t π *
        thermalNoiseRoundVarianceDiscrepancy t (A (Fin.castLE hn r)) (B (Fin.castLE hn r))
          a (x (Fin.castLE hn r)) (Fin.castLE hn r) π) / R ^ 2 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [thermalNoiseRoundVarianceDiscrepancy, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [thermalNoiseContactVariance, Function.comp_apply, thermalNoiseReferencePortVariance,
        thermalNoisePortRound_roundPort, stoppedPortVariance]
      split_ifs
      · rw [← sub_div, abs_div, abs_of_nonneg (sq_nonneg R), mul_div_assoc]
      · rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_div, abs_of_nonneg (sq_nonneg R), mul_div_assoc]
    _ ≤ ∑ _ : Fin n, (ε + C * pathEventWeight t bad) / R ^ 2 := by
      refine Finset.sum_le_sum fun r _ => div_le_div_of_nonneg_right ?_ (sq_nonneg R)
      calc
        _ ≤ ∑ π : Path t, probability t π * (ε + if bad π then C else 0) :=
          Finset.sum_le_sum fun π _ =>
            mul_le_mul_of_nonneg_left (hErr r π) (path_probability_nonneg t hR π)
        _ = ε + C * pathEventWeight t bad := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            path_probability_sum t hR, one_mul, pathEventWeight, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun π _ => by split_ifs <;> ring
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      have hN' : (n : ℝ) ≤ H * R ^ 2 := (Nat.cast_le.mpr hn).trans hN
      refine (mul_le_mul_of_nonneg_right hN' (by positivity)).trans_eq ?_
      field_simp
      rfl


/-- The schedule's deterministic normalized mass at the start of a round. -/
def thermalNoiseRoundReferenceMass (r : Fin t.rounds) : ℝ :=
  t.flow (thermalPrefixDate t (t.slots * r.val))

private theorem portCount_plusOne_le {H : ℝ} (hR : 1 ≤ R)
    (hN : (t.rounds : ℝ) ≤ H * R ^ 2) :
    ((t.slots * t.rounds : ℕ) : ℝ) + 1 ≤
      (((d.list.card : ℝ) / d.δ) * H + 1) * R ^ 4 := by
  have hp := zero_lt_one.trans_le hR
  have hδ := d.positive.2.1
  have hlog : Real.log R ≤ R :=
    (Real.log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)
  have hj : (jMax d R : ℝ) ≤ R ^ 2 / d.δ := by
    unfold jMax
    exact (Nat.floor_le (div_nonneg (sq_nonneg _) hδ.le)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.log_nonneg hR) hlog 2) hδ.le)
  have hslots : (t.slots : ℝ) ≤ ((d.list.card : ℝ) / d.δ) * R ^ 2 := by
    rw [thermalSlots_card, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)).trans_eq (by ring)
  rw [Nat.cast_mul]
  have hs := mul_le_mul hslots hN (Nat.cast_nonneg _) (by positivity)
  have h₁ : 1 ≤ R ^ 4 :=
    (by norm_num : (1 : ℝ) ≤ 1 ^ 4).trans (pow_le_pow_left₀ zero_le_one hR 4)
  exact (add_le_add hs h₁).trans_eq (by ring)

/-- On a physical prefix with a fixed positive terminal margin the mass of
histories that fail any prescribed round tolerance tends uniformly to zero.
This uses the actual finite history law and the all-prefix mass window. -/
theorem thermalNoiseRoundMassError_eventually_small (d : Mesh) (F : Barrier)
    {b M H η ε : ℝ} (hb : 0 < b) (hM : d.θ ≤ M) (hH : 0 < H) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧ ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ H * R ^ 2 →
      ∀ {n : ℕ} (hn : n ≤ t.rounds), thermalPrefixDate t (t.slots * n) ≤ t.endDate →
        b ≤ t.flow (thermalPrefixDate t (t.slots * n)) →
        pathEventWeight t (thermalNoiseRoundMassError t hn (thermalNoiseRoundReferenceMass t) η) ≤ ε := by
  obtain ⟨E, W, K, ηmax, hE, _, hK, hηmax, hWindow⟩ :=
    thermalMassWindow_allPrefixes_uniform (d := d) (F := F) (half_pos hb)
      (show b / 2 < b from by linarith only [hb]) hM hH
  obtain ⟨C, hC, hDrift⟩ := scheduleFlow_uniform_bound (d := d) (F := F) hM
  have hτ : 0 < τ₀ d := by
    have hδ := d.positive.2.1
    have hv := d.positive.2.2.2.2.1.1
    unfold τ₀
    positivity
  let ξ := min ηmax ((η / 4) / (H * Real.exp W))
  have hξ : 0 < ξ := lt_min hηmax (by positivity)
  have hξmax : ξ ≤ ηmax := min_le_left _ _
  have hξsize : ξ * (H * Real.exp W) ≤ η / 4 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let c := ξ ^ 2 * H / (4 * K)
  have hc : 0 < c := by dsimp only [c]; positivity
  let P := (((d.list.card : ℝ) / d.δ) * H + 1) * 2
  have hδ := d.positive.2.1
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hpow : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop (by decide : 2 ≠ 0)
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc).comp hpow).const_mul P
  simp only [Function.comp_def, Real.rpow_two, ← pow_mul, Nat.reduceMul, mul_zero] at hlim
  have hscale := (tendsto_const_mul_pow_atTop (n := 2) (by decide : 2 ≠ 0)
    (show 0 < η / 4 by positivity)).eventually_ge_atTop (E * Real.exp W + C * τ₀ d)
  filter_upwards [hWindow, eventually_ge_atTop (1 : ℝ), hscale, hlim.eventually (gt_mem_nhds hε)]
    with R hwin hR hscale hsmall
  have hp := zero_lt_one.trans_le hR
  have hR₂ := sq_pos_of_pos hp
  refine ⟨hp, ?_⟩
  intro s₀ t hcap hN n hn hdate hterminal
  let m := t.slots * n
  have hm : m ≤ t.slots * t.rounds := Nat.mul_le_mul_left _ hn
  let Q := (ξ * (H * R ^ 2) + E) * Real.exp W
  let bad (π : Path t) := ∃ j : Fin (m + 1),
    prior t π j.val < thermalMassFloor d (b / 2) R ∨
    Q < |d.δ * (prior t π j.val : ℝ) - thermalPrefixReference t j.val|
  have hprox : pathEventWeight t (thermalNoiseRoundMassError t hn (thermalNoiseRoundReferenceMass t) η) ≤
      pathEventWeight t bad := by
    apply pathEventWeight_mono t hp
    intro π _ hbad
    obtain ⟨r, i, hi⟩ := hbad
    let r₀ := t.slots * r.val
    let j := r₀ + i.val
    have hr₁ : t.slots * (r.val + 1) ≤ m := Nat.mul_le_mul_left _ r.isLt
    have hstep : j ≤ t.slots * (r.val + 1) := by
      dsimp only [j, r₀]
      rw [Nat.mul_succ]
      exact Nat.add_le_add_left i.isLt.le _
    have hjm := hstep.trans hr₁
    have h₀j : r₀ ≤ j := Nat.le_add_right _ _
    let y₀ := thermalPrefixDate t r₀
    let yj := thermalPrefixDate t j
    have h₀ := thermalPrefixDate_mem t hp (h₀j.trans hjm) hdate
    have hj := thermalPrefixDate_mem t hp hjm hdate
    have hy : |yj - y₀| ≤ τ₀ d / R ^ 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (thermalPrefixDate_monotone t hp h₀j))]
      apply (sub_le_sub_right (thermalPrefixDate_monotone t hp hstep) _).trans_eq
      exact thermalPrefixDate_step t r.val
    have hflow : |t.flow yj - t.flow y₀| ≤ C * (τ₀ d / R ^ 2) :=
      (scheduleFlow_abs_sub_le t hcap hDrift h₀ hj).trans (mul_le_mul_of_nonneg_left hy hC.le)
    refine ⟨⟨j, Nat.lt_succ_of_le hjm⟩, Or.inr ?_⟩
    by_contra hq
    have hq' := le_of_not_gt hq
    have he : massLevel d R (prior t π j) / R - t.flow yj =
        (d.δ * (prior t π j : ℝ) - thermalPrefixReference t j) / R ^ 2 := by
      unfold thermalPrefixReference yj massLevel gap
      field_simp
    have hmass : |massLevel d R (prior t π j) / R - t.flow y₀| ≤
        Q / R ^ 2 + C * (τ₀ d / R ^ 2) := by
      refine (abs_sub_le _ (t.flow yj) _).trans (add_le_add ?_ hflow)
      rw [he, abs_div, abs_of_pos hR₂]
      exact div_le_div_of_nonneg_right hq' hR₂.le
    have htotal : Q / R ^ 2 + C * (τ₀ d / R ^ 2) ≤ η / 2 := by
      rw [← mul_div_assoc, ← add_div]
      apply (div_le_iff₀ hR₂).mpr
      have hx := mul_le_mul_of_nonneg_right hξsize hR₂.le
      dsimp only [Q]
      nlinarith only [hx, hscale]
    have hi' : η ≤ |massLevel d R (prior t π j) / R - t.flow y₀| := hi
    linarith only [hi', hmass, htotal, hη]
  have hwindow := hwin t hcap hN hm hdate hterminal hξ.le hξmax
  calc
    _ ≤ pathEventWeight t bad := hprox
    _ ≤ ((m : ℝ) + 1) * (2 * Real.exp (-(ξ ^ 2 * (H * R ^ 2) / (4 * K)))) := by
      simpa only [bad, Q] using hwindow
    _ ≤ P * (R ^ 4 * Real.exp (-(c * R ^ 2))) := by
      have hcard : (m : ℝ) + 1 ≤ (((d.list.card : ℝ) / d.δ) * H + 1) * R ^ 4 :=
        (add_le_add (Nat.cast_le.mpr hm) le_rfl).trans (portCount_plusOne_le t hR hN)
      rw [show ξ ^ 2 * (H * R ^ 2) / (4 * K) = c * R ^ 2 by unfold c; ring]
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by unfold P; ring)
    _ ≤ ε := by simpa only [neg_mul] using hsmall.le


private theorem thermalModal_envelope (d : Mesh) {b L : ℝ} (hb : 0 < b) :
    ∃ C ≥ 0, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (F : Barrier) {A B x : ℝ},
      |A| ≤ L → |B| ≤ L → b ≤ x → ∀ i j,
        0 ≤ thermalProjectedCovarianceModal d F A B x i j ∧
        thermalProjectedCovarianceModal d F A B x i j ≤ C * ρ ^ (j + 1) := by
  obtain ⟨C₀, hC₀, ρ₀, hρ₀, h0⟩ := thermalProjectedCovarianceModal_decay d hb 1 0
  obtain ⟨C₁, hC₁, ρ₁, hρ₁, h1⟩ := thermalProjectedCovarianceModal_decay d hb 0 1
  let ρ := max ρ₀ ρ₁
  have hρ : ρ ∈ Ioo (0 : ℝ) 1 := ⟨hρ₀.1.trans_le (le_max_left _ _), max_lt hρ₀.2 hρ₁.2⟩
  refine ⟨2 * L ^ 2 * (C₀ + C₁), by positivity, ρ, hρ, ?_⟩
  intro F A B x hA hB hx i j
  let ν := d.δ * ((j : ℝ) + 1)
  let w := nThermal d F x i j
  let Q := Real.log (1 + w⁻¹)
  have hw : 0 ≤ w := (nThermal_pos d F (hb.trans_le hx) i j).le
  have hv : 0 ≤ w * (1 + w) := by positivity
  have hA₂ : A ^ 2 ≤ L ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hA 2
  have hB₂ : B ^ 2 ≤ L ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
  have h0' := (h0 F i j hx).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hρ₀.1.le (le_max_left ρ₀ ρ₁) _) hC₀)
  have h1' := (h1 F i j hx).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hρ₁.1.le (le_max_right ρ₀ ρ₁) _) hC₁)
  refine ⟨mul_nonneg hv (sq_nonneg _), ?_⟩
  change w * (1 + w) * (-A * ν + B * Q) ^ 2 ≤ _
  calc
    _ ≤ w * (1 + w) * (2 * ((-A * ν) ^ 2 + (B * Q) ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (-A * ν - B * Q)]) hv
    _ ≤ w * (1 + w) * (2 * (L ^ 2 * ν ^ 2 + L ^ 2 * Q ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hv
      simpa only [mul_pow, neg_sq] using (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right hA₂ (sq_nonneg ν)) (mul_le_mul_of_nonneg_right hB₂ (sq_nonneg Q)))
        (by norm_num : (0 : ℝ) ≤ 2))
    _ = 2 * L ^ 2 * (thermalProjectedCovarianceModal d F 1 0 x i j +
        thermalProjectedCovarianceModal d F 0 1 x i j) := by
      unfold thermalProjectedCovarianceModal ν w Q
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add h0' h1') (by positivity)).trans_eq (by ring)

/-- Covariance of the full thermal frequency menu, sampled at round starting
masses and projected in the deterministic row of each round. -/
def thermalNoiseDeterministicVariance {n : ℕ} (hn : n ≤ t.rounds) (A B x : Fin t.rounds → ℝ) : ℝ :=
  ∑ r : Fin n, τ₀ d * thermalProjectedCovarianceRate d F
    (A (Fin.castLE hn r)) (B (Fin.castLE hn r)) (x (Fin.castLE hn r)) / R ^ 2

/-- Both the sum of the squares of the deterministic port variances and the
error from the finite frequency cutoff vanish on a quadratic calendar. -/
theorem thermalNoiseDeterministicVariance_bounds (d : Mesh) (F : Barrier)
    {b L H : ℝ} (hb : 0 < b) (hH : 0 ≤ H) :
    ∃ J ≥ 0, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ {R s₀} (t : Schedule F d R s₀), 0 < R →
      (t.rounds : ℝ) ≤ H * R ^ 2 → ∀ {n : ℕ} (hn : n ≤ t.rounds) (A B x : Fin t.rounds → ℝ),
        (∀ r : Fin n, |A (Fin.castLE hn r)| ≤ L ∧ |B (Fin.castLE hn r)| ≤ L ∧
          b ≤ x (Fin.castLE hn r)) →
        (∑ u : t.Port, if u.val < t.slots * n then (thermalNoiseReferencePortVariance t A B x u) ^ 2
          else 0) ≤ J / R ^ 2 ∧
        |(∑ u : t.Port, if u.val < t.slots * n then thermalNoiseReferencePortVariance t A B x u
          else 0) - thermalNoiseDeterministicVariance t hn A B x| ≤ J * ρ ^ jMax d R ∧
        0 ≤ thermalNoiseDeterministicVariance t hn A B x := by
  obtain ⟨C, hC, ρ, hρ, hmodal⟩ := thermalModal_envelope d (L := L) hb
  let W (j : ℕ) := (C * ρ) * ρ ^ j
  have hW₀ (j : ℕ) : 0 ≤ W j := by dsimp only [W]; positivity [hρ.1]
  have hW := (hasSum_geometric_of_lt_one hρ.1.le hρ.2).mul_left (C * ρ)
  let D := (d.list.card : ℝ) * (C * ρ) * (1 - ρ)⁻¹
  have hD : 0 ≤ D := by dsimp only [D]; positivity [hρ.1, sub_pos.mpr hρ.2]
  have hτ : τ₀ d ≠ 0 := by
    have hδ := d.positive.2.1
    have hv := d.positive.2.2.2.2.1.1
    unfold τ₀
    positivity
  refine ⟨H * (C + 1) * D, by positivity, ρ, hρ, ?_⟩
  intro R s₀ t hR hN n hn A B x hrow
  let V (r : Fin n) (i : Fin t.slots) :=
    frozenPortVariance t (A (Fin.castLE hn r)) (B (Fin.castLE hn r))
      (x (Fin.castLE hn r)) (thermalRoundPort t (Fin.castLE hn r) i)
  let U (r : Fin n) := τ₀ d * thermalProjectedCovarianceRate d F (A (Fin.castLE hn r))
    (B (Fin.castLE hn r)) (x (Fin.castLE hn r))
  have hv (r : Fin n) (i : Fin t.slots) : 0 ≤ V r i ∧ V r i ≤ W (t.j i - 1) := by
    have h := hrow r
    unfold V
    rw [frozenPortVariance_slot]
    exact (hmodal F h.1 h.2.1 h.2.2 _ _).imp id (fun heq => heq.trans_eq (by rw [pow_succ']; unfold W; ring))
  have hwC (j : ℕ) : W j ≤ C := by
    calc
      _ = C * ρ ^ (j + 1) := by unfold W; rw [pow_succ']; ring
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hρ.1.le hρ.2.le) hC
      _ = C := mul_one _
  have hVsum (r : Fin n) : (∑ i, V r i) ≤ D := by
    refine (Finset.sum_le_sum fun i _ => (hv r i).2).trans
      ((thermalSlots_sum_le t W hW.summable hW₀).trans_eq ?_)
    rw [hW.tsum_eq]
    unfold D
    ring
  have hU (r : Fin n) : 0 ≤ U r ∧ |(∑ i, V r i) - U r| ≤ D * ρ ^ jMax d R := by
    let g := thermalProjectedCovarianceModal d F (A (Fin.castLE hn r)) (B (Fin.castLE hn r))
      (x (Fin.castLE hn r))
    have hdom (i : ModeIndex) (j : ℕ) : 0 ≤ g i j ∧ g i j ≤ W j := by
      have h := hrow r
      exact (hmodal F h.1 h.2.1 h.2.2 _ _).imp id (fun h => h.trans_eq (by rw [pow_succ']; unfold W; ring))
    have hU' : U r = ∑ i ∈ d.list, ∑' j, g i j := by
      unfold U thermalProjectedCovarianceRate
      rw [mul_comm (τ₀ d), div_mul_cancel₀ _ hτ]
    rw [hU']
    refine ⟨Finset.sum_nonneg fun i _ => tsum_nonneg fun j => (hdom i j).1, ?_⟩
    have heq : (∑ i, V r i) = ∑ i ∈ d.list, ∑ j ∈ Finset.range (jMax d R), g i j :=
      thermalRound_frozenCovariance_sum t _ _ _ _
    rw [heq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have htail (i : ModeIndex) :
        |(∑ j ∈ Finset.range (jMax d R), g i j) - ∑' j, g i j| ≤
          (C * ρ) * (1 - ρ)⁻¹ * ρ ^ jMax d R := by
      have hs := hW.summable.of_nonneg_of_le (fun j => (hdom i j).1) (fun j => (hdom i j).2)
      have hwShift : Summable (fun j => W (j + jMax d R)) := (summable_nat_add_iff _).mpr hW.summable
      have hgShift : Summable (fun j => g i (j + jMax d R)) := (summable_nat_add_iff _).mpr hs
      rw [← hs.sum_add_tsum_nat_add (jMax d R), sub_add_cancel_left, abs_neg,
        abs_of_nonneg (tsum_nonneg fun j => (hdom i (j + jMax d R)).1)]
      refine (hgShift.tsum_le_tsum (fun j => (hdom i _).2) hwShift).trans_eq ?_
      simp only [W, pow_add, mul_assoc, tsum_mul_left, tsum_mul_right,
        tsum_geometric_of_lt_one hρ.1.le hρ.2]
    refine (Finset.sum_le_sum fun i _ => htail i).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold D
    ring
  have hn' : (n : ℝ) ≤ H * R ^ 2 := (Nat.cast_le.mpr hn).trans hN
  refine ⟨?_, ?_, ?_⟩
  · rw [thermalNoise_sum_complete_rounds t n hn]
    simp only [thermalNoiseReferencePortVariance, thermalNoisePortRound_roundPort, div_pow, ← Finset.sum_div]
    change (∑ r, ∑ i, (V r i) ^ 2) / (R ^ 2) ^ 2 ≤ _
    have hr (r : Fin n) : (∑ i, (V r i) ^ 2) ≤ C * D := by
      calc
        _ ≤ ∑ i, C * V r i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right ((hv r i).2.trans (hwC _)) (hv r i).1
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hVsum r) hC
    calc
      _ ≤ ((n : ℝ) * (C * D)) / (R ^ 2) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using
          (Finset.sum_le_sum (s := Finset.univ) fun r _ => hr r)
      _ ≤ (H * R ^ 2 * (C * D)) / (R ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn' (mul_nonneg hC hD)) (sq_nonneg _)
      _ = H * C * D / R ^ 2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hH) hD) (sq_nonneg _)
  · rw [thermalNoise_sum_complete_rounds t n hn, thermalNoiseDeterministicVariance]
    simp only [thermalNoiseReferencePortVariance, thermalNoisePortRound_roundPort, ← Finset.sum_div]
    change |(∑ r, ∑ i, V r i) / R ^ 2 - (∑ r, U r) / R ^ 2| ≤ _
    rw [← sub_div, abs_div, abs_of_nonneg (sq_nonneg R), ← Finset.sum_sub_distrib]
    calc
      _ ≤ (∑ _ : Fin n, D * ρ ^ jMax d R) / R ^ 2 := div_le_div_of_nonneg_right
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => (hU r).2)) (sq_nonneg _)
      _ ≤ ((H * R ^ 2) * (D * ρ ^ jMax d R)) / R ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn' (by positivity [hρ.1]))
          (sq_nonneg _)
      _ = H * D * ρ ^ jMax d R := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hH (by linarith only [hC])) hD)
        (pow_nonneg hρ.1.le _)
  · exact Finset.sum_nonneg fun r _ => div_nonneg (hU r).1 (sq_nonneg _)


private theorem gaussian_factor_change {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ‖(Real.exp (-u / 2) : ℂ) - (Real.exp (-v / 2) : ℂ)‖ ≤ |u - v| / 2 := by
  have h := (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => show ‖Real.exp z‖ ≤ 1 by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr hz)
    (show -v / 2 ∈ Iic (0 : ℝ) from by simp only [mem_Iic]; linarith only [hv])
    (show -u / 2 ∈ Iic (0 : ℝ) from by simp only [mem_Iic]; linarith only [hu])
  rw [← Complex.ofReal_sub, Complex.norm_real]
  refine h.trans_eq ?_
  rw [one_mul, Real.norm_eq_abs, show -u / 2 - -v / 2 = -(u - v) / 2 by ring,
    abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- At fixed design the actual stopped innovations have characteristic
functions uniformly close to the Gaussian with the deterministic thermal
round-sum variance, for bounded deterministic projection rows and complete
round prefixes lying inside the positive physical mass interval. -/
theorem thermalNoiseCharacteristic_gaussian_uniform (d : Mesh) (F : Barrier)
    {a b M L H ε : ℝ} (ha : 0 < a) (hab : a < b) (hM : d.θ ≤ M)
    (hL : 0 ≤ L) (hH : 0 < H) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧ ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ H * R ^ 2 →
      ∀ {n : ℕ} (hn : n ≤ t.rounds), thermalPrefixDate t (t.slots * n) ≤ t.endDate →
      b ≤ t.flow (thermalPrefixDate t (t.slots * n)) → ∀ (A B : Fin t.rounds → ℝ),
      (∀ r, |A r| ≤ L ∧ |B r| ≤ L) →
      ‖thermalNoiseCharacteristic t (A ∘ thermalNoisePortRound t) (B ∘ thermalNoisePortRound t)
        (thermalRoundAbove t a) (t.slots * n) -
        (Real.exp (-thermalNoiseDeterministicVariance t hn A B (thermalNoiseRoundReferenceMass t) / 2) : ℂ)‖
        ≤ ε := by
  have hb := ha.trans hab
  obtain ⟨C, hC, hVar⟩ := thermalNoiseVariance_prefix_bound d F (M := M) (H := H) ha hab hL
  let e := ε / (8 * (H + 1))
  let q := ε / (8 * (H * C + 1))
  have he : 0 < e := by dsimp only [e]; positivity
  have hq : 0 < q := by dsimp only [q]; positivity
  have herror : H * (e + C * q) ≤ ε / 4 := by
    have h₀ : H * e ≤ ε / 8 := by
      calc
        _ ≤ (H + 1) * e := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le
        _ = _ := by dsimp only [e]; field_simp
    have h₁ : (H * C) * q ≤ ε / 8 := by
      calc
        _ ≤ (H * C + 1) * q := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hq.le
        _ = _ := by dsimp only [q]; field_simp
    linarith only [h₀, h₁, show H * (e + C * q) = H * e + (H * C) * q by ring]
  obtain ⟨η, hη, hVar⟩ := hVar he
  obtain ⟨N, hN, hMoment⟩ := thermalNoiseContact_prefixMoment_bound d ha hL hH.le 1
  obtain ⟨J, hJ, ρ, hρ, hDet⟩ := thermalNoiseDeterministicVariance_bounds d F (L := L) hb hH.le
  have hInv : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hInv₂ : Tendsto (fun R : ℝ => (R ^ 2)⁻¹) atTop (𝓝 0) :=
    hInv.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hlim₃ : Tendsto (fun R : ℝ => 4 * (N / R)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (hInv.const_mul N).const_mul 4
  have hlim₂ : Tendsto (fun R : ℝ => J / R ^ 2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hInv₂.const_mul J
  have hlimTail : Tendsto (fun R : ℝ => J * ρ ^ jMax d R) atTop (𝓝 0) := by
    have h := (jMax_geometric_rapid d hρ.1 hρ.2 0).const_mul J
    simpa only [Real.rpow_zero, one_mul, mul_zero] using h
  have hε₄ : 0 < ε / 4 := by positivity
  filter_upwards [hVar, hMoment, thermalNoiseRoundMassError_eventually_small d F hb hM hH hη hq,
    hlim₃.eventually (gt_mem_nhds hε₄), hlim₂.eventually (gt_mem_nhds hε₄),
    hlimTail.eventually (gt_mem_nhds hε₄)] with R ⟨hR, hVar⟩ ⟨_, hMoment⟩ ⟨_, hBad⟩ h₃ h₂ hTail
  refine ⟨hR, ?_⟩
  intro s₀ t hcap hround n hn hdate hterminal A B hAB
  let m := t.slots * n
  let X := thermalNoiseRoundReferenceMass t
  let live := thermalRoundAbove t a
  let v (u : t.Port) := if u.val < m then thermalNoiseReferencePortVariance t A B X u else 0
  let I := (Finset.univ : Finset t.Port).filter fun u => u.val < m
  have hm : m ≤ t.slots * t.rounds := Nat.mul_le_mul_left _ hn
  have hcut (f : t.Port → ℝ) :
      (∑ u : t.Port, if u.val < m then f u else 0) = ∑ u ∈ I, f u := by
    rw [Finset.sum_filter]
  have hmass (r : Fin n) : X (Fin.castLE hn r) ∈ Icc b M := by
    have hr : t.slots * r.val ≤ m := Nat.mul_le_mul_left _ r.isLt.le
    have hy := thermalPrefixDate_mem t hR hr hdate
    have hy' := thermalPrefixDate_mem t hR (le_refl m) hdate
    exact ⟨hterminal.trans (scheduleFlow_antitoneOn t hy hy' (thermalPrefixDate_monotone t hR hr)),
      (scheduleFlow_mem_massInterval t hcap hy).2⟩
  have hv (u : t.Port) : 0 ≤ v u := by
    dsimp only [v]
    split_ifs with hu
    · have hlt : (thermalNoisePortRound t u).val < n :=
        (Nat.div_lt_iff_lt_mul t.nonempty).mpr (by simpa only [m, Nat.mul_comm] using hu)
      let r : Fin n := ⟨(thermalNoisePortRound t u).val, hlt⟩
      have hr : Fin.castLE hn r = thermalNoisePortRound t u := Fin.ext rfl
      exact div_nonneg (frozenPortVariance_nonneg t _ _ (hb.trans_le ((hr ▸ hmass r).1)) u) (sq_nonneg _)
    · rfl
  have hV (u : t.Port) (hu : u ∈ I) : v u = thermalNoiseReferencePortVariance t A B X u :=
    ite_eq_left (Finset.mem_filter.mp hu).2
  obtain ⟨hQ, hT, hFull⟩ := hDet t hR hround hn A B X
    (fun r => ⟨(hAB _).1, (hAB _).2, (hmass r).1⟩)
  rw [hcut] at hQ hT
  have hbdd : pathEventWeight t (thermalNoiseRoundMassError t hn X η) ≤ q :=
    hBad t hcap hround hn hdate hterminal
  let cubic (u : t.Port) (π : Path t) :=
    ∑ k : Fin (s₀ + 1), contactLaw t u (prior t π u.val) k.val *
      |thermalNoiseContact t (A ∘ thermalNoisePortRound t) (B ∘ thermalNoisePortRound t)
        live u (prior t π u.val) k| ^ 3
  let err (u : t.Port) (π : Path t) :=
    |thermalNoiseContactVariance t (A ∘ thermalNoisePortRound t) (B ∘ thermalNoisePortRound t)
      live u (prior t π u.val) - v u|
  have hCubic : (∑ u ∈ I, ∑ π : Path t, probability t π * cubic u π) ≤ N / R := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    calc
      _ ≤ ∑ π : Path t, probability t π * (N / R) := by
        refine Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left ?_ (path_probability_nonneg t hR π)
        simpa only [hcut, pow_one, cubic, live] using
          hMoment t hround (A ∘ thermalNoisePortRound t) (B ∘ thermalNoisePortRound t)
            (fun u => hAB _) m π
      _ = _ := by rw [← Finset.sum_mul, path_probability_sum t hR, one_mul]
  have hErr : (∑ u ∈ I, ∑ π : Path t, probability t π * err u π) ≤ ε / 4 := by
    have h := hVar t hcap hround hn A B X (fun r => ⟨(hAB _).1, (hAB _).2, hmass r⟩)
    rw [hcut] at h
    have hh : (∑ u ∈ I, ∑ π : Path t, probability t π * err u π) =
        ∑ u ∈ I, ∑ π : Path t, probability t π *
          |thermalNoiseContactVariance t (A ∘ thermalNoisePortRound t) (B ∘ thermalNoisePortRound t)
            live u (prior t π u.val) - thermalNoiseReferencePortVariance t A B X u| := by
      exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun π _ => by dsimp only [err]; rw [hV u hu]
    rw [hh]
    exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hbdd hC)) hH.le).trans herror)
  have hSquare : (∑ u ∈ I, v u ^ 2) ≤ J / R ^ 2 :=
    (Finset.sum_congr rfl fun u hu => by rw [hV u hu]).le.trans hQ
  have hTail' : |(∑ u ∈ I, v u) - thermalNoiseDeterministicVariance t hn A B X| ≤ ε / 4 := by
    rw [show (∑ u ∈ I, v u) = ∑ u ∈ I, thermalNoiseReferencePortVariance t A B X u from
      Finset.sum_congr rfl hV]
    exact hT.trans hTail.le
  have hfinite := thermalNoiseCharacteristic_gaussian_error t hR
    (A ∘ thermalNoisePortRound t) (B ∘ thermalNoisePortRound t) live v hv hm
  rw [hcut, hcut] at hfinite
  have hsplit :
      (∑ u ∈ I, ∑ π : Path t, probability t π * (4 * cubic u π + err u π / 2 + v u ^ 2)) =
        4 * (∑ u ∈ I, ∑ π : Path t, probability t π * cubic u π) +
        (∑ u ∈ I, ∑ π : Path t, probability t π * err u π) / 2 + ∑ u ∈ I, v u ^ 2 := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ =>
          Finset.sum_congr rfl fun π _ => by ring
      · simp only [Finset.sum_div]; exact Finset.sum_congr rfl fun u _ =>
          Finset.sum_congr rfl fun π _ => by ring
    · exact Finset.sum_congr rfl fun u _ => by
        rw [← Finset.sum_mul, path_probability_sum t hR, one_mul]
  have hGauss := (gaussian_factor_change (Finset.sum_nonneg fun u _ => hv u) hFull).trans
    (div_le_div_of_nonneg_right hTail' (by norm_num))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (hfinite.trans_eq hsplit |>.trans
      (add_le_add (add_le_add ((mul_le_mul_of_nonneg_left hCubic (by norm_num)).trans h₃.le)
        (div_le_div_of_nonneg_right hErr (by norm_num))) (hSquare.trans h₂.le))) hGauss).trans
      (by linarith only [hε]))


/-- A finite projection of the actual stopped round innovations, propagated
with the deterministic fundamental solution of the schedule. -/
def thermalNoisePropagatedProjection {n : ℕ} (hn : n ≤ t.rounds) (a : ℝ) (row : Fin 2 → ℝ)
    (π : Path t) : ℝ :=
  let terminal := thermalPrefixDate t (t.slots * n)
  ∑ r : Fin n,
    let r' := Fin.castLE hn r
    let v := thermalNoiseRoundTransportRow t row terminal r'
    thermalRoundCenteredProjection t (v 0) (v 1) (thermalRoundAbove t a) r' Finset.univ π / R

private theorem thermalNoiseRoundTransportRow_bound (d : Mesh) (F : Barrier)
    {M : ℝ} (row : Fin 2 → ℝ) :
    ∃ L ≥ 0, ∀ {R s₀} (t : Schedule F d R s₀) {y : ℝ} (r : Fin t.rounds),
      t.flow y ∈ Icc d.θ M → t.flow (thermalPrefixDate t (t.slots * (r.val + 1))) ∈ Icc d.θ M →
      ∀ j, |thermalNoiseRoundTransportRow t row y r j| ≤ L := by
  obtain ⟨C, hC, hT⟩ := thermalNoiseTransport_mulVec_bound d F (b := M) d.positive.2.2.2.1.1
  have hC₀ := zero_le_one.trans hC
  refine ⟨∑ i : Fin 2, |row i| * C, Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) hC₀, ?_⟩
  intro R s₀ t y r hy hz j
  let z := thermalPrefixDate t (t.slots * (r.val + 1))
  let G := thermalNoiseTransport t y z
  let e : Fin 2 → ℝ := fun i => if i = j then 1 else 0
  have he : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by
    dsimp only [e]
    split_ifs <;> simp)
  have hGj (i : Fin 2) : (G *ᵥ e) i = G i j := by
    simp [Matrix.mulVec, dotProduct, e, mul_ite]
  have hentry (i : Fin 2) : |G i j| ≤ C := by
    rw [← Real.norm_eq_abs, ← hGj]
    exact (norm_le_pi_norm _ i).trans ((hT t hy hz e).trans
      (mul_le_of_le_one_right hC₀ he))
  unfold thermalNoiseRoundTransportRow
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hentry i) (abs_nonneg _)

/-- For any fixed tested row, the characteristic function of the actual
propagated stopped round innovations approaches its deterministic Gaussian
comparison uniformly over the live completed prefixes at fixed design. -/
theorem thermalNoisePropagatedProjection_gaussian_uniform (d : Mesh) (F : Barrier)
    {a b M H ε : ℝ} (ha : 0 < a) (hab : a < b) (hM : d.θ ≤ M)
    (hH : 0 < H) (hε : 0 < ε) (row : Fin 2 → ℝ) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧ ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ H * R ^ 2 →
      ∀ {n : ℕ} (hn : n ≤ t.rounds), thermalPrefixDate t (t.slots * n) ≤ t.endDate →
      b ≤ t.flow (thermalPrefixDate t (t.slots * n)) →
      let V := thermalNoiseRoundTransportRow t row (thermalPrefixDate t (t.slots * n))
      ‖(∑ π : Path t, (probability t π : ℂ) *
          Complex.exp ((thermalNoisePropagatedProjection t hn a row π : ℂ) * Complex.I)) -
        (Real.exp (-thermalNoiseDeterministicVariance t hn (fun r => V r 0) (fun r => V r 1)
          (thermalNoiseRoundReferenceMass t) / 2) : ℂ)‖ ≤ ε := by
  obtain ⟨L, hL, hBound⟩ := thermalNoiseRoundTransportRow_bound d F (M := M) row
  filter_upwards [thermalNoiseCharacteristic_gaussian_uniform d F ha hab hM hL hH hε]
    with R ⟨hR, hGaussian⟩
  refine ⟨hR, ?_⟩
  intro s₀ t hcap hround n hn hdate hterminal
  let terminal := thermalPrefixDate t (t.slots * n)
  let V := thermalNoiseRoundTransportRow t row terminal
  let A (r : Fin t.rounds) := if r.val < n then V r 0 else 0
  let B (r : Fin t.rounds) := if r.val < n then V r 1 else 0
  have hEnd := thermalPrefixDate_mem t hR (le_refl (t.slots * n)) hdate
  have hcoef (r : Fin t.rounds) (hr : r.val < n) (j : Fin 2) : |V r j| ≤ L := by
    have hr' := Nat.mul_le_mul_left t.slots (Nat.succ_le_of_lt hr)
    have ht := thermalPrefixDate_mem t hR hr' hdate
    exact hBound t r (scheduleFlow_mem_massInterval t hcap hEnd)
      (scheduleFlow_mem_massInterval t hcap ht) j
  have hAB (r : Fin t.rounds) : |A r| ≤ L ∧ |B r| ≤ L := by
    dsimp only [A, B]
    split_ifs with hr
    · exact ⟨hcoef r hr 0, hcoef r hr 1⟩
    · simpa only [abs_zero, and_self] using hL
  have h := hGaussian t hcap hround hn hdate hterminal A B hAB
  have htest : thermalNoiseDeterministicVariance t hn A B (thermalNoiseRoundReferenceMass t) =
      thermalNoiseDeterministicVariance t hn (fun r => V r 0) (fun r => V r 1)
        (thermalNoiseRoundReferenceMass t) := by
    unfold thermalNoiseDeterministicVariance
    exact Finset.sum_congr rfl fun r _ => by simp only [A, B, Fin.val_castLE, ite_eq_left r.isLt]
  have hchar :
      thermalNoiseCharacteristic t (A ∘ thermalNoisePortRound t) (B ∘ thermalNoisePortRound t)
        (thermalRoundAbove t a) (t.slots * n) =
        ∑ π : Path t, (probability t π : ℂ) *
          Complex.exp ((thermalNoisePropagatedProjection t hn a row π : ℂ) * Complex.I) := by
    unfold thermalNoiseCharacteristic
    refine Finset.sum_congr rfl fun π _ => ?_
    congr 4
    rw [thermalNoise_sum_complete_rounds t n hn]
    unfold thermalNoisePropagatedProjection
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [thermalRoundCenteredProjection, thermalRoundCenteredContact, Finset.sum_div,
      thermalNoiseContact, Function.comp_apply, thermalNoisePortRound_roundPort,
      A, B, Fin.val_castLE, ite_eq_left r.isLt]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp only [zero_div, V, terminal]
  rw [hchar, htest] at h
  exact h

end QG.Scalar.Records
