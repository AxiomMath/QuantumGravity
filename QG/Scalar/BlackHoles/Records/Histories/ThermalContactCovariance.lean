import QG.Scalar.BlackHoles.Records.Histories.ThermalContactLaw
import QG.Scalar.BlackHoles.Records.Histories.FloorConcentration
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Occupation and surprisal second moments of the actual thermal contact. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

/-- A probability weighted raw moment of the occupation and its surprisal.
The product by the probability makes the value at zero weight immaterial. -/
def occupationLogMoment (p : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑' j : ℕ, (j : ℝ) ^ a * (p j * (-Real.log (p j)) ^ b)

private theorem probability_logPower_le {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {b : ℕ}
    (hb : b ≤ 2) : p * (-Real.log p) ^ b ≤ 16 * Real.sqrt p := by
  rcases hp.1.eq_or_lt with hpz | hpp
  · simp [← hpz]
  let u := -Real.log p
  have hu : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos hp.1 hp.2)
  have hlin : u ≤ 4 * Real.exp (u / 4) := by linarith [Real.add_one_le_exp (u / 4)]
  have hs : u ^ 2 ≤ 16 * Real.exp (u / 2) := by
    have hsq := pow_le_pow_left₀ hu hlin 2
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, show u / 4 + u / 4 = u / 2 by ring] at hsq
    norm_num at hsq
    exact hsq
  have hpoly : u ^ b ≤ 16 * Real.exp (u / 2) := by
    have h : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases h with rfl | rfl | rfl
    · rw [pow_zero]
      linarith [Real.one_le_exp (show 0 ≤ u / 2 by positivity)]
    · rw [pow_one]
      have he : Real.exp (u / 4) ≤ Real.exp (u / 2) := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_nonneg (u / 4)]
    · exact hs
  have hex : Real.exp (-u) = p := by simp [u, Real.exp_log hpp]
  have hroot : Real.exp (-u / 2) = Real.sqrt p := by
    rw [← Real.sqrt_sq (Real.exp_nonneg (-u / 2)), pow_two, ← Real.exp_add,
      show -u / 2 + -u / 2 = -u by ring, hex]
  change p * u ^ b ≤ _
  calc
    _ ≤ p * (16 * Real.exp (u / 2)) := mul_le_mul_of_nonneg_left hpoly hp.1
    _ = 16 * Real.exp (-u / 2) := by
      rw [← hex, mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ = _ := by rw [hroot]

private theorem probability_logPower_nonneg {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (b : ℕ) :
    0 ≤ p * (-Real.log p) ^ b :=
  mul_nonneg hp.1 (pow_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.1 hp.2)) b)

private theorem probability_logPower_continuousOn {b : ℕ} (hb : b ≤ 2) :
    ContinuousOn (fun p : ℝ => p * (-Real.log p) ^ b) (Icc 0 1) := by
  intro p hp
  rcases hp.1.eq_or_lt with hpz | hpp
  · subst p
    change Tendsto (fun p : ℝ => p * (-Real.log p) ^ b) (𝓝[Icc 0 1] 0) (𝓝 (0 * _))
    rw [zero_mul]
    have hel : ∀ᶠ p : ℝ in 𝓝[Icc 0 1] 0, p ∈ Icc 0 1 := eventually_mem_nhdsWithin
    have hhigh : Tendsto (fun p : ℝ => 16 * Real.sqrt p) (𝓝[Icc 0 1] 0) (𝓝 0) := by
      simpa only [Real.sqrt_zero, mul_zero] using
        ((Real.continuous_sqrt.continuousWithinAt (s := Icc 0 1) (x := 0)).tendsto.const_mul 16)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhigh
      (hel.mono fun _ hp' => probability_logPower_nonneg hp' b)
      (hel.mono fun _ hp' => probability_logPower_le hp' hb)
  · exact ((continuousAt_id.mul (((Real.continuousAt_log hpp.ne').neg).pow b))).continuousWithinAt

/-- Closed first and second moments of the geometric occupation. -/
theorem geometricOccupation_number_moments {v : ℝ} (hv : 0 < v) (hv₁ : v < 1) :
    let μ := v / (1 - v)
    HasSum (fun j : ℕ => (j : ℝ) * geometricOccupationWeight v j) μ ∧
    HasSum (fun j : ℕ => (j : ℝ) ^ 2 * geometricOccupationWeight v j) (μ + 2 * μ ^ 2) := by
  have hvN : ‖v‖ < 1 := by rwa [Real.norm_of_nonneg hv.le]
  have hden := (sub_pos.mpr hv₁).ne'
  constructor
  · convert (hasSum_coe_mul_geometric_of_norm_lt_one hvN).mul_left (1 - v) using 1
    · funext j
      dsimp [geometricOccupationWeight]
      ring
    · field_simp [hden]
  · convert (hasSum_sq_mul_geometric_of_norm_lt_one hvN).mul_left (1 - v) using 1
    · funext j
      dsimp [geometricOccupationWeight]
      ring
    · field_simp [hden]
      ring

private theorem geometricOccupation_surprisal {v : ℝ} (hv : 0 < v) (hv₁ : v < 1) (j : ℕ) :
    -Real.log (geometricOccupationWeight v j) =
      -Real.log (1 - v) + (-Real.log v) * (j : ℝ) := by
  rw [geometricOccupationWeight, Real.log_mul (sub_pos.mpr hv₁).ne' (pow_ne_zero j hv.ne'),
    Real.log_pow]
  ring

/-- Closed mixed occupation-surprisal and second surprisal moments under the
geometric law, with the full natural occupation alphabet. -/
theorem geometricOccupation_log_moments {v : ℝ} (hv : 0 < v) (hv₁ : v < 1) :
    let μ := v / (1 - v)
    let A := -Real.log (1 - v)
    let B := -Real.log v
    occupationLogMoment (geometricOccupationWeight v) 0 1 = A + B * μ ∧
    occupationLogMoment (geometricOccupationWeight v) 1 1 = A * μ + B * (μ + 2 * μ ^ 2) ∧
    occupationLogMoment (geometricOccupationWeight v) 0 2 =
      A ^ 2 + 2 * A * B * μ + B ^ 2 * (μ + 2 * μ ^ 2) := by
  let p := geometricOccupationWeight v
  let μ := v / (1 - v)
  let A := -Real.log (1 - v)
  let B := -Real.log v
  obtain ⟨h₁, h₂⟩ := geometricOccupation_number_moments hv hv₁
  have h₀ := hasSum_geometricOccupationWeight hv.le hv₁
  change occupationLogMoment p 0 1 = A + B * μ ∧
    occupationLogMoment p 1 1 = A * μ + B * (μ + 2 * μ ^ 2) ∧
    occupationLogMoment p 0 2 = A ^ 2 + 2 * A * B * μ + B ^ 2 * (μ + 2 * μ ^ 2)
  refine ⟨?_, ?_, ?_⟩
  · have hsum := (h₀.mul_left A).add (h₁.mul_left B)
    apply HasSum.tsum_eq
    convert hsum using 1
    · funext j
      rw [show -Real.log (p j) = A + B * (j : ℝ) from geometricOccupation_surprisal hv hv₁ j]
      ring
    · simp only [μ, mul_one]
  · have hsum := (h₁.mul_left A).add (h₂.mul_left B)
    apply HasSum.tsum_eq
    convert hsum using 1
    funext j
    rw [show -Real.log (p j) = A + B * (j : ℝ) from geometricOccupation_surprisal hv hv₁ j]
    ring
  · have hsum := ((h₀.mul_left (A ^ 2)).add (h₁.mul_left (2 * A * B))).add
      (h₂.mul_left (B ^ 2))
    apply HasSum.tsum_eq
    convert hsum using 1
    · funext j
      rw [show -Real.log (p j) = A + B * (j : ℝ) from geometricOccupation_surprisal hv hv₁ j]
      ring
    · simp only [μ, mul_one]

/-- The covariance matrix of number and surprisal, evaluated in the direction
whose two coefficients are `A` and `B`. -/
def occupationProjectedVariance (p : ℕ → ℝ) (A B : ℝ) : ℝ :=
  A ^ 2 * (occupationLogMoment p 2 0 - occupationLogMoment p 1 0 ^ 2) +
  2 * A * B * (occupationLogMoment p 1 1 -
    occupationLogMoment p 1 0 * occupationLogMoment p 0 1) +
  B ^ 2 * (occupationLogMoment p 0 2 - occupationLogMoment p 0 1 ^ 2)

/-- The geometric covariance is rank one, because surprisal is affine in
the occupation. Here `A` can absorb the signed frequency debit. -/
theorem geometricOccupation_projectedVariance {v : ℝ} (hv : 0 < v) (hv₁ : v < 1)
    (A B : ℝ) :
    let μ := v / (1 - v)
    occupationProjectedVariance (geometricOccupationWeight v) A B =
      μ * (1 + μ) * (A + B * Real.log (1 + μ⁻¹)) ^ 2 := by
  let μ := v / (1 - v)
  obtain ⟨h₁, h₂⟩ := geometricOccupation_number_moments hv hv₁
  obtain ⟨hS, hNS, hSS⟩ := geometricOccupation_log_moments hv hv₁
  have hN : occupationLogMoment (geometricOccupationWeight v) 1 0 = μ := by
    simpa only [occupationLogMoment, pow_one, pow_zero, mul_one] using h₁.tsum_eq
  have hNN : occupationLogMoment (geometricOccupationWeight v) 2 0 = μ + 2 * μ ^ 2 := by
    simpa only [occupationLogMoment, pow_zero, mul_one] using h₂.tsum_eq
  have hlog : Real.log (1 + μ⁻¹) = -Real.log v := by
    rw [show 1 + μ⁻¹ = v⁻¹ by dsimp only [μ]; field_simp [hv.ne']; ring, Real.log_inv]
  dsimp only at hS hNS hSS ⊢
  rw [occupationProjectedVariance, hN, hNN, hS, hNS, hSS, hlog]
  dsimp only [μ]
  ring

/-- Projection of the actual signed energy debit and surprisal increment. -/
def contactCovarianceIncrement {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ}
    (t : Schedule F d R s₀) (A B : ℝ) (u : t.Port) (s : ℕ) (j : Fin (s₀ + 1)) : ℝ :=
  A * contactLevelIncrement t d.δ u s j + B * contactSurprisalIncrement t u s j

/-- Conditional variance of the projected increment at the actual parent level. -/
def contactProjectedVariance {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ}
    (t : Schedule F d R s₀) (A B : ℝ) (u : t.Port) (s : ℕ) : ℝ :=
  ∑ j : Fin (s₀ + 1), contactLaw t u s j.val *
    contactCentered t (contactCovarianceIncrement t A B) u s j ^ 2

private theorem contactMoment_eq_sum {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ}
    (t : Schedule F d R s₀) (u : t.Port) {s : ℕ} (hs : s ≤ s₀) (a b : ℕ) :
    occupationLogMoment (contactLaw t u s) a b =
      ∑ j : Fin (s₀ + 1), (j.val : ℝ) ^ a *
        (contactLaw t u s j.val * (-Real.log (contactLaw t u s j.val)) ^ b) := by
  rw [occupationLogMoment, Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℝ) ^ a *
    (contactLaw t u s j * (-Real.log (contactLaw t u s j)) ^ b)),
    tsum_eq_sum (s := Finset.range (s₀ + 1))]
  intro j hj
  have hj' : s₀ < j := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj
  rw [contactLaw_eq_zero_of_alphabet_lt t u hs hj', zero_mul, mul_zero]

/-- The finite conditional projected variance agrees with the raw-moment
formula on the actual law extended by zero outside the finite alphabet. -/
theorem contactProjectedVariance_eq_occupation {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ}
    (t : Schedule F d R s₀) (hR : 0 < R) (A B : ℝ) (u : t.Port) {s : ℕ} (hs : s ≤ s₀) :
    contactProjectedVariance t A B u s =
      occupationProjectedVariance (contactLaw t u s) (-A * (d.δ * (t.freq u : ℝ))) B := by
  let H := -A * (d.δ * (t.freq u : ℝ))
  let Z := contactCovarianceIncrement t A B
  let p := contactLaw t u s
  let m := ∑ j : Fin (s₀ + 1), p j.val * Z u s j
  have hZ (j : Fin (s₀ + 1)) : Z u s j = H * (j.val : ℝ) + B * (-Real.log (p j.val)) := by
    simp only [Z, H, p, contactCovarianceIncrement, contactLevelIncrement,
      contactSurprisalIncrement, Nat.cast_mul]
    ring
  have hm : m = H * occupationLogMoment p 1 0 + B * occupationLogMoment p 0 1 := by
    dsimp only [m, p]
    rw [contactMoment_eq_sum t u hs, contactMoment_eq_sum t u hs,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hZ]
    ring
  have hsquare : (∑ j : Fin (s₀ + 1), p j.val * (Z u s j) ^ 2) =
      H ^ 2 * occupationLogMoment p 2 0 + 2 * H * B * occupationLogMoment p 1 1 +
        B ^ 2 * occupationLogMoment p 0 2 := by
    dsimp only [p]
    rw [contactMoment_eq_sum t u hs, contactMoment_eq_sum t u hs, contactMoment_eq_sum t u hs,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hZ]
    ring
  have hn : (∑ j : Fin (s₀ + 1), p j.val) = 1 := contactLaw_sum t hR u hs
  change (∑ j : Fin (s₀ + 1), p j.val * (Z u s j - m) ^ 2) = occupationProjectedVariance p H B
  calc
    _ = ∑ j : Fin (s₀ + 1), (p j.val * (Z u s j) ^ 2 -
        2 * m * (p j.val * Z u s j) + m ^ 2 * p j.val) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ j : Fin (s₀ + 1), p j.val * (Z u s j) ^ 2) - m ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hn]
      change (∑ j : Fin (s₀ + 1), p j.val * (Z u s j) ^ 2) - 2 * m * m + m ^ 2 * 1 = _
      ring
    _ = _ := by rw [hsquare, hm, occupationProjectedVariance]; ring

/-- A common pointwise geometric bound on probability weights, expressed
with the square root of the occupation decay ratio. -/
def occupationLawEnvelope (q : ℝ) (p : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, p j ∈ Icc (0 : ℝ) 1 ∧ p j ≤ 2 * (q ^ j) ^ 2

private def occupationMomentTerm (a b j : ℕ) (p : ℝ) : ℝ :=
  (j : ℝ) ^ a * (p * (-Real.log p) ^ b)

private def occupationMomentMajorant (q : ℝ) (a j : ℕ) : ℝ :=
  32 * ((j : ℝ) ^ a * q ^ j)

private theorem occupationMomentMajorant_summable {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : ℕ) : Summable (occupationMomentMajorant q a) := by
  have h : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq]
  exact (summable_pow_mul_geometric_of_norm_lt_one a h).mul_left 32

private theorem occupationMomentTerm_bounds {q : ℝ} (hq : 0 ≤ q) {p : ℕ → ℝ}
    (hp : occupationLawEnvelope q p) {b : ℕ} (hb : b ≤ 2) (a j : ℕ) :
    0 ≤ occupationMomentTerm a b j (p j) ∧
      occupationMomentTerm a b j (p j) ≤ occupationMomentMajorant q a j := by
  have hroot : Real.sqrt (p j) ≤ 2 * q ^ j := by
    rw [← Real.sqrt_sq (show 0 ≤ 2 * q ^ j by positivity)]
    exact Real.sqrt_le_sqrt ((hp j).2.trans (by nlinarith [sq_nonneg (q ^ j)]))
  refine ⟨mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (probability_logPower_nonneg (hp j).1 b), ?_⟩
  calc
    _ ≤ (j : ℝ) ^ a * (16 * Real.sqrt (p j)) :=
      mul_le_mul_of_nonneg_left (probability_logPower_le (hp j).1 hb) (by positivity)
    _ ≤ (j : ℝ) ^ a * (16 * (2 * q ^ j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot (by norm_num)) (by positivity)
    _ = _ := by unfold occupationMomentMajorant; ring

private theorem occupationMomentTerm_summable {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) {p : ℕ → ℝ}
    (hp : occupationLawEnvelope q p) {b : ℕ} (hb : b ≤ 2) (a : ℕ) :
    Summable (fun j : ℕ => occupationMomentTerm a b j (p j)) :=
  (occupationMomentMajorant_summable hq hq₁ a).of_nonneg_of_le
    (fun j => (occupationMomentTerm_bounds hq hp hb a j).1)
    (fun j => (occupationMomentTerm_bounds hq hp hb a j).2)

private theorem occupationMoment_abs_le {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) {p : ℕ → ℝ}
    (hp : occupationLawEnvelope q p) {b : ℕ} (hb : b ≤ 2) (a : ℕ) :
    |occupationLogMoment p a b| ≤ ∑' j : ℕ, occupationMomentMajorant q a j := by
  change |∑' j : ℕ, occupationMomentTerm a b j (p j)| ≤ _
  rw [abs_of_nonneg (tsum_nonneg fun j => (occupationMomentTerm_bounds hq hp hb a j).1)]
  exact (occupationMomentTerm_summable hq hq₁ hp hb a).tsum_le_tsum
    (fun j => (occupationMomentTerm_bounds hq hp hb a j).2)
    (occupationMomentMajorant_summable hq hq₁ a)

private def occupationLawDistance (p q : ℕ → ℝ) : ℝ := ∑' j : ℕ, |p j - q j|

private theorem occupationLawDistance_pointwise {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    {p q : ℕ → ℝ} (hp : occupationLawEnvelope r p) (hq : occupationLawEnvelope r q) (j : ℕ) :
    |p j - q j| ≤ occupationLawDistance p q := by
  have hmajor (k : ℕ) : |p k - q k| ≤ 4 * (r ^ 2) ^ k := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (hp k).1.1, abs_of_nonneg (hq k).1.1, ← pow_mul, mul_comm 2 k, pow_mul]
    linarith only [(hp k).2, (hq k).2]
  have hr2 : r ^ 2 < 1 := by simpa using pow_lt_pow_left₀ hr₁ hr (by decide : (2 : ℕ) ≠ 0)
  have hs := ((summable_geometric_of_lt_one (sq_nonneg r) hr2).mul_left 4).of_nonneg_of_le
    (fun k => abs_nonneg (p k - q k)) hmajor
  simpa only [Finset.sum_singleton, occupationLawDistance] using
    hs.sum_le_tsum {j} (fun k _ => abs_nonneg (p k - q k))

/-- Under a shared exponential envelope, unhalved `ℓ¹` convergence of two
possibly varying laws controls the difference of all raw moments up to
second order in surprisal. No lower bound on individual atoms is needed. -/
theorem occupationLogMoment_tendsto_sub_zero {ι : Type*} {l : Filter ι}
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) {p q : ι → ℕ → ℝ}
    (hp : ∀ i, occupationLawEnvelope r (p i)) (hq : ∀ i, occupationLawEnvelope r (q i))
    (hL : Tendsto (fun i => ∑' j : ℕ, |p i j - q i j|) l (𝓝 0)) {b : ℕ} (hb : b ≤ 2)
    (a : ℕ) :
    Tendsto (fun i => occupationLogMoment (p i) a b - occupationLogMoment (q i) a b) l (𝓝 0) := by
  let f (i : ι) (j : ℕ) := occupationMomentTerm a b j (p i j) - occupationMomentTerm a b j (q i j)
  let M (j : ℕ) := 2 * occupationMomentMajorant r a j
  have hpoint (j : ℕ) : Tendsto (fun i => f i j) l (𝓝 0) := by
    have hc : ContinuousOn (occupationMomentTerm a b j) (Icc 0 1) :=
      continuousOn_const.mul (probability_logPower_continuousOn hb)
    have hu := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hc)
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hmod⟩ := hu ε hε
    filter_upwards [hL.eventually (gt_mem_nhds hδ)] with i hi
    have hi' : dist (p i j) (q i j) < δ := by
      rw [Real.dist_eq]
      exact (occupationLawDistance_pointwise hr hr₁ (hp i) (hq i) j).trans_lt hi
    simpa only [f, Real.dist_eq, sub_zero] using hmod _ (hp i j).1 _ (hq i j).1 hi'
  have hM : Summable M := (occupationMomentMajorant_summable hr hr₁ a).mul_left 2
  have hB (i : ι) (j : ℕ) : ‖f i j‖ ≤ M j := by
    obtain ⟨h₀, h₁⟩ := occupationMomentTerm_bounds hr (hp i) hb a j
    obtain ⟨h₂, h₃⟩ := occupationMomentTerm_bounds hr (hq i) hb a j
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg h₀, abs_of_nonneg h₂]; dsimp only [M]; linarith)
  have ht := tendsto_tsum_of_dominated_convergence hM hpoint (Eventually.of_forall hB)
  rw [tsum_zero] at ht
  refine ht.congr fun i => ?_
  exact (occupationMomentTerm_summable hr hr₁ (hp i) hb a).tsum_sub
    (occupationMomentTerm_summable hr hr₁ (hq i) hb a)


private theorem occupationProjectedVariance_tendsto_sub_zero {ι : Type*} {l : Filter ι}
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) {p q : ι → ℕ → ℝ}
    (hp : ∀ i, occupationLawEnvelope r (p i)) (hq : ∀ i, occupationLawEnvelope r (q i))
    (hL : Tendsto (fun i => occupationLawDistance (p i) (q i)) l (𝓝 0))
    {A B : ι → ℝ} {K L : ℝ} (hA : ∀ i, |A i| ≤ K) (hB : ∀ i, |B i| ≤ L) :
    Tendsto (fun i => occupationProjectedVariance (p i) (A i) (B i) -
      occupationProjectedVariance (q i) (A i) (B i)) l (𝓝 0) := by
  let P (a b : ℕ) (i : ι) := occupationLogMoment (p i) a b
  let Q (a b : ℕ) (i : ι) := occupationLogMoment (q i) a b
  have hM (a b : ℕ) (hb : b ≤ 2) :
      Tendsto (fun i => P a b i - Q a b i) l (𝓝 0) :=
    occupationLogMoment_tendsto_sub_zero hr hr₁ hp hq hL hb a
  have hProd (a b c e : ℕ) (hb : b ≤ 2) (he : e ≤ 2) :
      Tendsto (fun i => P a b i * P c e i - Q a b i * Q c e i) l (𝓝 0) := by
    have h₁ := bdd_le_mul_tendsto_zero' _
      (Eventually.of_forall fun i => occupationMoment_abs_le hr hr₁ (hp i) he c)
      (hM a b hb)
    have h₂ := bdd_le_mul_tendsto_zero' _
      (Eventually.of_forall fun i => occupationMoment_abs_le hr hr₁ (hq i) hb a)
      (hM c e he)
    have h := h₁.add h₂
    rw [add_zero] at h
    refine h.congr fun i => ?_
    change P c e i * (P a b i - Q a b i) + Q a b i * (P c e i - Q c e i) = _
    ring
  let NN (i : ι) := (P 2 0 i - Q 2 0 i) - (P 1 0 i * P 1 0 i - Q 1 0 i * Q 1 0 i)
  let NS (i : ι) := (P 1 1 i - Q 1 1 i) - (P 1 0 i * P 0 1 i - Q 1 0 i * Q 0 1 i)
  let SS (i : ι) := (P 0 2 i - Q 0 2 i) - (P 0 1 i * P 0 1 i - Q 0 1 i * Q 0 1 i)
  have hNN : Tendsto NN l (𝓝 0) := by
    simpa only [sub_zero] using (hM 2 0 (by decide)).sub (hProd 1 0 1 0 (by decide) (by decide))
  have hNS : Tendsto NS l (𝓝 0) := by
    simpa only [sub_zero] using (hM 1 1 (by decide)).sub (hProd 1 0 0 1 (by decide) (by decide))
  have hSS : Tendsto SS l (𝓝 0) := by
    simpa only [sub_zero] using (hM 0 2 (by decide)).sub (hProd 0 1 0 1 (by decide) (by decide))
  have hAA (i : ι) : |A i ^ 2| ≤ K ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hA i) _
  have hBB (i : ι) : |B i ^ 2| ≤ L ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB i) _
  have hAB (i : ι) : |2 * A i * B i| ≤ 2 * K * L := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hA i) (by norm_num)) (hB i)
      (abs_nonneg _) (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hA i)))
  have h := ((bdd_le_mul_tendsto_zero' (K ^ 2) (Eventually.of_forall hAA) hNN).add
      (bdd_le_mul_tendsto_zero' (2 * K * L) (Eventually.of_forall hAB) hNS)).add
      (bdd_le_mul_tendsto_zero' (L ^ 2) (Eventually.of_forall hBB) hSS)
  rw [add_zero, add_zero] at h
  refine h.congr fun i => ?_
  dsimp only [NN, NS, SS, P, Q, occupationProjectedVariance]
  ring

/-- Unhalved L¹ closeness under a fixed geometric envelope controls covariance
uniformly over pairs of laws and over bounded projection coefficients. -/
theorem occupationProjectedVariance_uniform {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (K L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ {p q : ℕ → ℝ}, occupationLawEnvelope r p → occupationLawEnvelope r q →
      ∀ {A B : ℝ}, |A| ≤ K → |B| ≤ L → (∑' j : ℕ, |p j - q j|) < η →
      |occupationProjectedVariance p A B - occupationProjectedVariance q A B| < ε := by
  let I := {z : (ℕ → ℝ) × (ℕ → ℝ) × ℝ × ℝ //
    occupationLawEnvelope r z.1 ∧ occupationLawEnvelope r z.2.1 ∧
      |z.2.2.1| ≤ K ∧ |z.2.2.2| ≤ L}
  let δ (z : I) := occupationLawDistance z.val.1 z.val.2.1
  let V (z : I) := occupationProjectedVariance z.val.1 z.val.2.2.1 z.val.2.2.2 -
    occupationProjectedVariance z.val.2.1 z.val.2.2.1 z.val.2.2.2
  have ht : Tendsto V (comap δ (𝓝 0)) (𝓝 0) :=
    occupationProjectedVariance_tendsto_sub_zero hr hr₁
      (fun z : I => z.property.1) (fun z : I => z.property.2.1) tendsto_comap
      (fun z : I => z.property.2.2.1) (fun z : I => z.property.2.2.2)
  have he : ∀ᶠ z in comap δ (𝓝 0), |V z| < ε :=
    ht.eventually (Metric.eventually_nhds_iff.mpr
      ⟨ε, hε, fun _ h => by simpa only [Real.dist_eq, sub_zero] using h⟩)
  obtain ⟨η, hη, hmod⟩ := Metric.eventually_nhds_iff.mp (eventually_comap.mp he)
  refine ⟨η, hη, ?_⟩
  intro p q hp hq A B hA hB hL
  let z : I := ⟨(p, q, A, B), hp, hq, hA, hB⟩
  have hz₀ : 0 ≤ δ z := tsum_nonneg fun j => abs_nonneg (p j - q j)
  have hz : dist (δ z) 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hz₀]
    exact hL
  exact hmod hz z rfl


private theorem thermalCovariance_envelopes {rMin x₀ k₀ : ℝ}
    (hrMin : 0 < rMin) (hx₀ : 0 < x₀) (hk₀ : 0 < k₀)
    {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)
    (hR : 0 < R) (hRate : rMin ≤ d.rate) (u : t.Port) {s : ℕ} (hs : s ≤ s₀)
    (hsPos : s ≠ 0) (he : ¬ exception t u s)
    (hx : x₀ ≤ massLevel d R s / R) (hk : k₀ ≤ d.δ * (t.freq u : ℝ)) :
    let r := Real.exp (-(rMin * x₀ * k₀) / 2)
    occupationLawEnvelope r (contactLaw t u s) ∧
      occupationLawEnvelope r (contactThermalWeight t u s) := by
  let x := massLevel d R s / R
  let ν := d.δ * (t.freq u : ℝ)
  let c := rMin * x₀ * k₀
  let r := Real.exp (-c / 2)
  have hxPos : 0 < x := hx₀.trans_le hx
  have hνPos : 0 < ν := hk₀.trans_le hk
  have hc : 0 < c := mul_pos (mul_pos hrMin hx₀) hk₀
  have hcx : c ≤ d.rate * x * ν :=
    mul_le_mul (mul_le_mul hRate hx hx₀.le (hrMin.trans_le hRate).le)
      hk hk₀.le (mul_nonneg (hrMin.trans_le hRate).le hxPos.le)
  have hfreq : massLevel d R (t.freq u) = ν / R := by
    dsimp only [massLevel, gap, ν]
    ring
  have hmass (j : ℕ) :
      -d.rate * massLevel d R s * massLevel d R (j * t.freq u) =
        -(d.rate * x * ν * (j : ℝ)) := by
    dsimp only [massLevel, gap, x, ν]
    push_cast
    ring
  have hr₂ (j : ℕ) : (r ^ j) ^ 2 = Real.exp (-c * (j : ℝ)) := by
    dsimp only [r]
    rw [← Real.exp_nat_mul, pow_two, ← Real.exp_add]
    congr 1
    ring
  constructor
  · intro j
    refine ⟨⟨contactLaw_nonneg t hR u s j, ?_⟩, ?_⟩
    · by_cases hj : j ≤ s₀
      · let k : Fin (s₀ + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
        have hb : contactLaw t u s k.val ≤ ∑ k : Fin (s₀ + 1), contactLaw t u s k.val :=
          Finset.single_le_sum (f := fun i : Fin (s₀ + 1) => contactLaw t u s i.val)
            (fun i _ => contactLaw_nonneg t hR u s i.val) (Finset.mem_univ k)
        exact hb.trans_eq (contactLaw_sum t hR u hs)
      · rw [contactLaw_eq_zero_of_alphabet_lt t u hs (lt_of_not_ge hj)]
        norm_num
    · refine (contactLaw_le_survival t hR u hsPos he).trans ?_
      rw [hmass, hr₂]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hcx (Nat.cast_nonneg j))
  · let q := contactThermalParameter t u s
    let T := contactThermalTransmission t u s
    let v := thinnedGeometricParameter q T
    obtain ⟨hv₀, hv₁⟩ := contactThermalOutgoingParameter_bounds t hR u hsPos
    change 0 < v at hv₀
    change v < 1 at hv₁
    have hq : q = Real.exp (-(2 * d.rate * x * ν)) := by
      dsimp only [q, contactThermalParameter]
      rw [hfreq]
      dsimp only [x]
      congr 1
      ring
    have hq₀ : 0 < q := hq ▸ Real.exp_pos _
    have hq_le : q ≤ Real.exp (-c) := by
      rw [hq]
      exact Real.exp_le_exp.mpr (by linarith only [hcx, hc])
    have hq₁ : q < 1 := hq_le.trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
    have hE : 0 < massLevel d R s := by simpa [x, hR.ne'] using mul_pos hxPos hR
    have hT : 0 < T ∧ T ≤ 1 := by
      apply QG.Scalar.Barriers.transmission_bounds F (t.lineAt u).high
      rw [hfreq]
      exact mul_pos hE (div_pos hνPos hR)
    have hd : 0 < 1 - q * (1 - T) := by
      have h := mul_le_of_le_one_right hq₀.le (show 1 - T ≤ 1 by linarith [hT.1])
      linarith
    have hvq : v ≤ q := by
      change q * T / (1 - q * (1 - T)) ≤ q
      apply (div_le_iff₀ hd).mpr
      have h := mul_nonneg hq₀.le (mul_nonneg (sub_nonneg.mpr hq₁.le) (sub_nonneg.mpr hT.2))
      linarith only [h]
    intro j
    have hw₀ : 0 ≤ 1 - v := sub_nonneg.mpr hv₁.le
    have hw₁ : 1 - v ≤ 1 := by linarith
    change (1 - v) * v ^ j ∈ Icc (0 : ℝ) 1 ∧ (1 - v) * v ^ j ≤ 2 * (r ^ j) ^ 2
    refine ⟨⟨mul_nonneg hw₀ (pow_nonneg hv₀.le _),
      (mul_le_of_le_one_left (pow_nonneg hv₀.le _) hw₁).trans (pow_le_one₀ hv₀.le hv₁.le)⟩, ?_⟩
    calc
      _ ≤ v ^ j := mul_le_of_le_one_left (pow_nonneg hv₀.le _) hw₁
      _ ≤ Real.exp (-c) ^ j := pow_le_pow_left₀ hv₀.le (hvq.trans hq_le) j
      _ = (r ^ j) ^ 2 := by rw [← Real.exp_nat_mul, hr₂, mul_comm]
      _ ≤ _ := by nlinarith [sq_nonneg (r ^ j)]

/-- The thermal geometric law gives the exact projected covariance of the
scaled energy debit and surprisal at the current mass and frequency. -/
theorem contactThermalProjectedVariance_eq {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ}
    (t : Schedule F d R s₀) (hR : 0 < R) (A B : ℝ) (u : t.Port) {s : ℕ} (hs : s ≠ 0) :
    let ν := d.δ * (t.freq u : ℝ)
    let n := nThermal d F (massLevel d R s / R) (t.lineAt u) (t.freq u - 1)
    occupationProjectedVariance (contactThermalWeight t u s) (-A * ν) B =
      n * (1 + n) * (-A * ν + B * Real.log (1 + n⁻¹)) ^ 2 := by
  obtain ⟨hv₀, hv₁⟩ := contactThermalOutgoingParameter_bounds t hR u hs
  have h := geometricOccupation_projectedVariance hv₀ hv₁ (-A * (d.δ * (t.freq u : ℝ))) B
  dsimp only at h ⊢
  change occupationProjectedVariance (geometricOccupationWeight
    (thinnedGeometricParameter (contactThermalParameter t u s) (contactThermalTransmission t u s)))
      (-A * (d.δ * (t.freq u : ℝ))) B = _
  rw [h, contactThermalOutgoingParameter_odds_eq_nThermal t hR u hs]


/-- Uniform approximation of the actual finite-contact covariance on positive
normalized mass and scaled frequency bands. The radius threshold depends only
on the fixed mesh spacing, the rate and frequency bands, the lower mass bound,
the projection coefficients, and the target error. -/
theorem contactProjectedVariance_thermal_uniform {δ rMin rMax x₀ k₀ k₁ : ℝ}
    (hδ : 0 < δ) (hrMin : 0 < rMin) (hRates : rMin ≤ rMax)
    (hx₀ : 0 < x₀) (hk₀ : 0 < k₀) (A B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ > 0, ∀ {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ}
      (t : Schedule F d R s₀), R₀ ≤ R → d.δ = δ → rMin ≤ d.rate → d.rate ≤ rMax →
      ∀ (u : t.Port) (s : ℕ), s ≤ s₀ → s ≠ 0 → ¬ exception t u s →
        x₀ ≤ massLevel d R s / R →
        k₀ ≤ d.δ * (t.freq u : ℝ) → d.δ * (t.freq u : ℝ) ≤ k₁ →
        let ν := d.δ * (t.freq u : ℝ)
        let n := nThermal d F (massLevel d R s / R) (t.lineAt u) (t.freq u - 1)
        |contactProjectedVariance t A B u s -
          n * (1 + n) * (-A * ν + B * Real.log (1 + n⁻¹)) ^ 2| < ε := by
  let r := Real.exp (-(rMin * x₀ * k₀) / 2)
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (mul_pos hrMin hx₀) hk₀)) (by norm_num))
  obtain ⟨η, hη, hUnif⟩ :=
    occupationProjectedVariance_uniform (Real.exp_pos _).le hr₁ (|A| * k₁) |B| hε
  obtain ⟨Cν, CR, cν, cR, hCν, _, hcν, hcR, _, hL₁⟩ :=
    contactLaw_thermal_l1_uniform hδ hrMin hRates hx₀
  let err (R : ℝ) := Cν / R ^ 2 * k₁ ^ 2 + CR * Real.exp (-cR * R ^ 2)
  have hpow : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hInv := ((tendsto_inv_atTop_zero.comp hpow).const_mul Cν).mul_const (k₁ ^ 2)
  have hExp := (Real.tendsto_exp_atBot.comp
    (tendsto_neg_const_mul_pow_atTop (n := 2) (by decide) (neg_neg_of_pos hcR))).const_mul CR
  have hErr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, div_eq_mul_inv, mul_zero, zero_mul, add_zero, Function.comp_apply] using hInv.add hExp
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hErr.eventually (gt_mem_nhds hη))
  refine ⟨max 1 R₁, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro d F R s₀ t hR hδ' hr₀ hr₁' u s hs hsPos he hx hkₗ hkᵤ
  have hRPos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR)
  let ν := d.δ * (t.freq u : ℝ)
  have hν : 0 < ν := hk₀.trans_le hkₗ
  have hν₂ : ν ^ 2 * Real.exp (-cν * ν) ≤ k₁ ^ 2 := by
    have hExp₁ : Real.exp (-cν * ν) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [mul_pos hcν hν])
    exact (mul_le_of_le_one_right (sq_nonneg ν) hExp₁).trans (pow_le_pow_left₀ hν.le hkᵤ _)
  have hClose : (∑' j : ℕ, |contactLaw t u s j - contactThermalWeight t u s j|) < η := by
    have h := hL₁ t hRPos hδ' hr₀ hr₁' u s hsPos he hx
    change (∑' j : ℕ, |contactLaw t u s j - contactThermalWeight t u s j|) ≤
      Cν / R ^ 2 * ((δ * (t.freq u : ℝ)) ^ 2 * Real.exp (-cν * (δ * (t.freq u : ℝ)))) +
        CR * Real.exp (-cR * R ^ 2) at h
    rw [← hδ'] at h
    refine (h.trans ?_).trans_lt (hR₁ R ((le_max_right _ _).trans hR))
    exact add_le_add (mul_le_mul_of_nonneg_left hν₂ (div_nonneg hCν (sq_nonneg R))) le_rfl
  obtain ⟨hp, hq⟩ := thermalCovariance_envelopes hrMin hx₀ hk₀ t hRPos hr₀ u hs hsPos he hx hkₗ
  have hA : |-A * ν| ≤ |A| * k₁ := by
    rw [abs_mul, abs_neg, abs_of_nonneg hν.le]
    exact mul_le_mul_of_nonneg_left hkᵤ (abs_nonneg A)
  have h := hUnif hp hq hA (le_refl |B|) hClose
  rw [← contactProjectedVariance_eq_occupation t hRPos A B u hs,
    contactThermalProjectedVariance_eq t hRPos A B u hsPos] at h
  exact h

end QG.Scalar.Records
