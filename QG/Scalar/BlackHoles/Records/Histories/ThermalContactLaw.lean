import QG.Scalar.BlackHoles.Records.Histories.FloorDrift
import QG.Scalar.BlackHoles.Records.Memory.ClassicalEntropy

/-! The finite outgoing contact law and its thermal geometric comparison. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

/-- Binomial thinning with transmission probability `T`. -/
def occupationThinningKernel (T : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * T ^ k * (1 - T) ^ (n - k)

theorem occupationThinningKernel_nonneg {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1) (n k : ℕ) :
    0 ≤ occupationThinningKernel T n k := by
  unfold occupationThinningKernel
  positivity

theorem occupationThinningKernel_sum (T : ℝ) (n : ℕ) :
    ∑' k, occupationThinningKernel T n k = 1 := by
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · calc
      _ = ∑ k ∈ Finset.range (n + 1), T ^ k * (1 - T) ^ (n - k) * (n.choose k : ℝ) :=
        Finset.sum_congr rfl fun k _ => by unfold occupationThinningKernel; ring
      _ = 1 := by rw [← add_pow, add_sub_cancel, one_pow]
  · intro k hk
    have hnk : n < k := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hk
    simp [occupationThinningKernel, Nat.choose_eq_zero_of_lt hnk]

/-- Pushforward of an incoming occupation weight by binomial thinning. -/
def thinnedOccupationWeight (T : ℝ) (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' n, p n * occupationThinningKernel T n k

private theorem occupationThinningKernel_le_one {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1)
    (n k : ℕ) : occupationThinningKernel T n k ≤ 1 := by
  have hs : Summable (occupationThinningKernel T n) := by
    refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun i hi => ?_
    have hni : n < i := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hi
    simp [occupationThinningKernel, Nat.choose_eq_zero_of_lt hni]
  simpa only [Finset.sum_singleton, occupationThinningKernel_sum] using
    hs.sum_le_tsum {k} (fun i _ => occupationThinningKernel_nonneg hT₀ hT₁ n i)

private theorem summable_abs_mul_occupationThinningKernel {T : ℝ}
    (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1) {p : ℕ → ℝ} (hp : Summable p) (k : ℕ) :
    Summable (fun n => |p n * occupationThinningKernel T n k|) := by
  refine hp.abs.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => ?_
  rw [abs_mul, abs_of_nonneg (occupationThinningKernel_nonneg hT₀ hT₁ n k)]
  exact mul_le_of_le_one_right (abs_nonneg _) (occupationThinningKernel_le_one hT₀ hT₁ n k)

/-- Binomial thinning contracts the unhalved `ℓ¹` distance on `ℕ`. -/
theorem thinnedOccupationWeight_l1_contraction {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1)
    {p q : ℕ → ℝ} (hp : Summable p) (hq : Summable q) :
    Summable (fun k => |thinnedOccupationWeight T p k - thinnedOccupationWeight T q k|) ∧
    (∑' k, |thinnedOccupationWeight T p k - thinnedOccupationWeight T q k|) ≤
      ∑' n, |p n - q n| := by
  let f (a : ℕ × ℕ) := |p a.1 - q a.1| * occupationThinningKernel T a.1 a.2
  have hf₀ (a : ℕ × ℕ) : 0 ≤ f a :=
    mul_nonneg (abs_nonneg _) (occupationThinningKernel_nonneg hT₀ hT₁ _ _)
  have hfrow (n : ℕ) : (∑' k, f (n, k)) = |p n - q n| := by
    simp only [f, tsum_mul_left, occupationThinningKernel_sum, mul_one]
  have hf : Summable f := by
    refine (summable_prod_of_nonneg hf₀).mpr ⟨?_, ?_⟩
    · intro n
      refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk => ?_
      have hnk : n < k := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hk
      simp [f, occupationThinningKernel, Nat.choose_eq_zero_of_lt hnk]
    · simpa only [hfrow] using (hp.sub hq).abs
  have hpoint (k : ℕ) : |thinnedOccupationWeight T p k - thinnedOccupationWeight T q k| ≤
      ∑' n, f (n, k) := by
    have hp₁ := (summable_abs_mul_occupationThinningKernel hT₀ hT₁ hp k).of_abs
    have hq₁ := (summable_abs_mul_occupationThinningKernel hT₀ hT₁ hq k).of_abs
    unfold thinnedOccupationWeight
    rw [← hp₁.tsum_sub hq₁]
    have hnorm : Summable (fun n => ‖(p n - q n) * occupationThinningKernel T n k‖) := by
      simpa only [Real.norm_eq_abs] using
        summable_abs_mul_occupationThinningKernel hT₀ hT₁ (hp.sub hq) k
    have hn := norm_tsum_le_tsum_norm hnorm
    simp only [Real.norm_eq_abs, abs_mul] at hn
    simp_rw [abs_of_nonneg (occupationThinningKernel_nonneg hT₀ hT₁ _ k)] at hn
    simpa only [← sub_mul, f] using hn
  have hs : Summable (fun k => ∑' n, f (n, k)) := hf.prod_symm.prod
  have hdiff := hs.of_nonneg_of_le (fun _ => abs_nonneg _) hpoint
  refine ⟨hdiff, (hdiff.tsum_le_tsum hpoint hs).trans_eq ?_⟩
  calc
    (∑' k, ∑' n, f (n, k)) = ∑' a : ℕ × ℕ, f a.swap := hf.prod_symm.tsum_prod.symm
    _ = ∑' a, f a := (Equiv.prodComm ℕ ℕ).tsum_eq f
    _ = ∑' n, ∑' k, f (n, k) := hf.tsum_prod
    _ = ∑' n, |p n - q n| := tsum_congr hfrow

/-- A geometric occupation law with survival parameter `q`. -/
def geometricOccupationWeight (q : ℝ) (n : ℕ) : ℝ := (1 - q) * q ^ n

theorem summable_geometricOccupationWeight {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    Summable (geometricOccupationWeight q) :=
  (summable_geometric_of_lt_one hq₀ hq₁).mul_left (1 - q)

/-- Survival parameter of the outgoing thermal geometric law. -/
def thinnedGeometricParameter (q T : ℝ) : ℝ := q * T / (1 - q * (1 - T))

/-- The independently defined thermal outgoing law agrees with the exact
binomial thinning of the incoming geometric occupation. -/
theorem thinnedOccupationWeight_geometric {q T : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1) (k : ℕ) :
    thinnedOccupationWeight T (geometricOccupationWeight q) k =
      geometricOccupationWeight (thinnedGeometricParameter q T) k := by
  let z := q * (1 - T)
  let a := (1 - q) * (q * T) ^ k
  let w (n : ℕ) := geometricOccupationWeight q n * occupationThinningKernel T n k
  have hz₀ : 0 ≤ z := mul_nonneg hq₀ (sub_nonneg.mpr hT₁)
  have hz₁ : z < 1 := (mul_le_of_le_one_right hq₀ (by linarith)).trans_lt hq₁
  have hzN : ‖z‖ < 1 := by rwa [Real.norm_of_nonneg hz₀]
  have hshift (n : ℕ) : w (n + k) = a * ((n + k).choose k : ℝ) * z ^ n := by
    simp only [w, a, z, geometricOccupationWeight, occupationThinningKernel,
      Nat.add_sub_cancel, pow_add, mul_pow]
    ring
  have hzero : (∑ n ∈ Finset.range k, w n) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    simp [w, occupationThinningKernel, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hn)]
  have hsum : HasSum (fun n => w (n + k)) (a * (1 / (1 - z) ^ (k + 1))) := by
    convert (hasSum_choose_mul_geometric_of_norm_lt_one k hzN).mul_left a using 1
    funext n
    rw [hshift, mul_assoc]
  -- Reindex above the forced zeros of the binomial kernel.
  have hw : Summable w := (summable_nat_add_iff k).mp hsum.summable
  change (∑' n, w n) = _
  rw [← hw.sum_add_tsum_nat_add k, hzero, zero_add, hsum.tsum_eq]
  unfold geometricOccupationWeight thinnedGeometricParameter
  change a * (1 / (1 - z) ^ (k + 1)) =
    (1 - q * T / (1 - z)) * (q * T / (1 - z)) ^ k
  have hden : 1 - z ≠ 0 := (sub_pos.mpr hz₁).ne'
  rw [div_pow, pow_succ]
  dsimp only [a]
  field_simp [hden]
  dsimp only [z]
  ring

/-- The exact incoming survival probability, including its zero extension
past the available mass. -/
def finiteOccupationSurvival (d : Mesh) (R : ℝ) (s j n : ℕ) : ℝ :=
  if n * j ≤ s then (D d R (s - n * j) : ℝ) / D d R s else 0

/-- The incoming occupation law from the rounded dimension multiplicities. -/
def finiteOccupationWeight (d : Mesh) (R : ℝ) (s j n : ℕ) : ℝ :=
  (Driven.multiplicity d R s j n : ℝ) / D d R s

theorem finiteOccupationWeight_eq_survival_sub (d : Mesh) {R : ℝ} (hR : 0 < R) (s j n : ℕ) :
    finiteOccupationWeight d R s j n =
      finiteOccupationSurvival d R s j n - finiteOccupationSurvival d R s j (n + 1) := by
  have hnj : n * j ≤ (n + 1) * j := Nat.mul_le_mul_right _ (Nat.le_succ _)
  by_cases hn : n * j ≤ s
  · by_cases hn' : (n + 1) * j ≤ s
    · have hD := dimension_mono d hR (Nat.sub_le_sub_left hnj s)
      simp only [finiteOccupationWeight, finiteOccupationSurvival, Driven.multiplicity,
        ite_eq_left hn, ite_eq_left hn', Nat.cast_sub hD, sub_div]
    · simp [finiteOccupationWeight, finiteOccupationSurvival, Driven.multiplicity, hn, hn']
  · have hn' : ¬ (n + 1) * j ≤ s := fun h => hn (hnj.trans h)
    simp [finiteOccupationWeight, finiteOccupationSurvival, Driven.multiplicity, hn, hn']

theorem summable_finiteOccupationWeight (d : Mesh) (R : ℝ) (s : ℕ) {j : ℕ} (hj : 0 < j) :
    Summable (finiteOccupationWeight d R s j) := by
  refine summable_of_ne_finset_zero (s := Finset.range (s / j + 1)) fun n hn => ?_
  have hnj : ¬ n * j ≤ s := fun h => hn (Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hj).mpr h)))
  simp [finiteOccupationWeight, Driven.multiplicity, hnj]

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- Transmission probability of the actual port at its incoming level. -/
def contactThermalTransmission (u : t.Port) (s : ℕ) : ℝ :=
  Γ F (t.lineAt u).type (t.lineAt u).degree (massLevel d R s * massLevel d R (t.freq u))

/-- Incoming thermal survival at the same mass and frequency as the actual port. -/
def contactThermalParameter (u : t.Port) (s : ℕ) : ℝ :=
  Real.exp (-(2 * d.rate * massLevel d R s * massLevel d R (t.freq u)))

/-- The thermal outgoing law on the natural occupation alphabet. -/
def contactThermalWeight (u : t.Port) (s k : ℕ) : ℝ :=
  geometricOccupationWeight
    (thinnedGeometricParameter (contactThermalParameter t u s) (contactThermalTransmission t u s)) k

private theorem port_freq_pos (u : t.Port) : 0 < t.freq u :=
  (t.whole.mapsTo (Set.mem_univ (t.index u))).2.1

private theorem contactThermalTransmission_bounds (hR : 0 < R) (u : t.Port) {s : ℕ}
    (hs : s ≠ 0) : 0 < contactThermalTransmission t u s ∧ contactThermalTransmission t u s ≤ 1 := by
  have hg := div_pos d.positive.2.1 hR
  have hE : 0 < massLevel d R s := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)) hg
  have hω : 0 < massLevel d R (t.freq u) := mul_pos (Nat.cast_pos.mpr (port_freq_pos t u)) hg
  exact QG.Scalar.Barriers.transmission_bounds F (t.lineAt u).high (mul_pos hE hω)

private theorem contactThermalParameter_bounds (hR : 0 < R) (u : t.Port) {s : ℕ}
    (hs : s ≠ 0) : 0 < contactThermalParameter t u s ∧ contactThermalParameter t u s < 1 := by
  have hg := div_pos d.positive.2.1 hR
  have hr := d.positive.2.2.2.2.2.1
  have hE : 0 < massLevel d R s := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)) hg
  have hω : 0 < massLevel d R (t.freq u) := mul_pos (Nat.cast_pos.mpr (port_freq_pos t u)) hg
  constructor
  · exact Real.exp_pos _
  · exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))

/-- Exact thinning of the actual contact away from the two deterministic branches,
on all natural outcomes. If `s ≤ s₀`, this law is zero beyond the finite path
alphabet by the contact support bound. -/
theorem contactLaw_eq_thinnedOccupationWeight (u : t.Port) {s : ℕ}
    (hs : s ≠ 0) (he : ¬ exception t u s) (k : ℕ) :
    contactLaw t u s k = thinnedOccupationWeight (contactThermalTransmission t u s)
      (finiteOccupationWeight d R s (t.freq u)) k := by
  unfold thinnedOccupationWeight
  rw [tsum_eq_sum (s := Finset.Icc k (s / t.freq u))]
  · simp only [contactLaw, ite_eq_right hs, ite_eq_right he]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold finiteOccupationWeight occupationThinningKernel contactThermalTransmission
    ring
  · intro n hn
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    rcases hn with hnk | hns
    · simp [occupationThinningKernel, Nat.choose_eq_zero_of_lt hnk]
    · have hmul : ¬ n * t.freq u ≤ s := fun h =>
        hns.not_ge ((Nat.le_div_iff_mul_le (port_freq_pos t u)).mpr h)
      simp [finiteOccupationWeight, Driven.multiplicity, hmul]

/-- The natural-index contact law is the zero extension of its restriction
to the finite path alphabet at each reachable level. -/
theorem contactLaw_eq_zero_of_alphabet_lt (u : t.Port) {s k : ℕ} (hs : s ≤ s₀) (hk : s₀ < k) :
    contactLaw t u s k = 0 := by
  by_contra h
  have hfreq : 1 ≤ t.freq u := Nat.one_le_of_lt (port_freq_pos t u)
  have hks : k ≤ s := (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left k hfreq : k ≤ k * t.freq u).trans
      (contactLaw_support t u h)
  exact hk.not_ge (hks.trans hs)

/-- The explicit unhalved `ℓ¹` error between the actual ordinary contact and the
independently defined thermal outgoing law. The finite sum uses the rounded
survival estimate, and the last term is the omitted incoming geometric tail. -/
theorem contactLaw_thermal_l1_error (hR : 0 < R) (u : t.Port) {s : ℕ}
    (hs : s ≠ 0) (he : ¬ exception t u s) :
    let E := massLevel d R s
    let j := t.freq u
    let q := contactThermalParameter t u s
    Summable (fun k => |contactLaw t u s k - contactThermalWeight t u s k|) ∧
    (∑' k, |contactLaw t u s k - contactThermalWeight t u s k|) ≤
      2 * ((∑ n ∈ Finset.range (s / j),
        let e := massLevel d R ((n + 1) * j)
        4 * Real.exp (-(d.rate * E ^ 2)) + d.rate * e ^ 2 * Real.exp (-(d.rate * E * e))) +
        q ^ (s / j + 1) / (1 - q)) := by
  let j := t.freq u
  let m := s / j
  let q := contactThermalParameter t u s
  let E := massLevel d R s
  let a := finiteOccupationSurvival d R s j
  let p := finiteOccupationWeight d R s j
  let error (n : ℕ) := |a n - q ^ n|
  let bound (n : ℕ) :=
    let e := massLevel d R ((n + 1) * j)
    4 * Real.exp (-(d.rate * E ^ 2)) + d.rate * e ^ 2 * Real.exp (-(d.rate * E * e))
  have hj := port_freq_pos t u
  have hq := contactThermalParameter_bounds t hR u hs
  have hT := contactThermalTransmission_bounds t hR u hs
  have ha₀ : error 0 = 0 := by
    have hD : (D d R s : ℝ) ≠ 0 := by exact_mod_cast (dim_pos d R s).ne'
    simp [error, a, finiteOccupationSurvival, hD]
  have haOut (n : ℕ) (hn : m < n) : a n = 0 := by
    have hn' : ¬ n * j ≤ s := fun h => hn.not_ge ((Nat.le_div_iff_mul_le hj).mpr h)
    simp [a, finiteOccupationSurvival, hn']
  have ha : Summable a := by
    refine summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun n hn => haOut n ?_
    simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn
  have hp := summable_finiteOccupationWeight d R s hj
  have hgeom := summable_geometricOccupationWeight hq.1.le hq.2
  have herror : Summable error := (ha.sub (summable_geometric_of_lt_one hq.1.le hq.2)).abs
  have herrorShift : Summable (fun n => error (n + 1)) := (summable_nat_add_iff 1).mpr herror
  have herrorSame : (∑' n, error (n + 1)) = ∑' n, error n := by
    simpa [ha₀] using herror.sum_add_tsum_nat_add 1
  have hmass : (∑' n, |p n - geometricOccupationWeight q n|) ≤ 2 * ∑' n, error n := by
    calc
      _ ≤ ∑' n, (error n + error (n + 1)) := by
        refine (hp.sub hgeom).abs.tsum_le_tsum (fun n => ?_) (herror.add herrorShift)
        change |p n - geometricOccupationWeight q n| ≤ error n + error (n + 1)
        have hgeomSub : geometricOccupationWeight q n = q ^ n - q ^ (n + 1) := by
          rw [geometricOccupationWeight, pow_succ]
          ring
        rw [show p n = a n - a (n + 1) from finiteOccupationWeight_eq_survival_sub d hR s j n,
          hgeomSub, show a n - a (n + 1) - (q ^ n - q ^ (n + 1)) =
            (a n - q ^ n) - (a (n + 1) - q ^ (n + 1)) by ring]
        exact abs_sub _ _
      _ = _ := by rw [herror.tsum_add herrorShift, herrorSame, two_mul]
  have htail : (∑' n, error (n + (m + 1))) = q ^ (m + 1) / (1 - q) := by
    calc
      _ = ∑' n : ℕ, q ^ n * q ^ (m + 1) := by
        refine tsum_congr fun n => ?_
        have hout := haOut (n + (m + 1)) (by omega)
        change |a (n + (m + 1)) - q ^ (n + (m + 1))| = _
        rw [hout, zero_sub, abs_neg, abs_of_nonneg (pow_nonneg hq.1.le _), pow_add]
      _ = _ := by rw [tsum_mul_right, tsum_geometric_of_lt_one hq.1.le hq.2, div_eq_mul_inv, mul_comm]
  have hsurv : (∑' n, error n) ≤ (∑ n ∈ Finset.range m, bound n) + q ^ (m + 1) / (1 - q) := by
    rw [← herror.sum_add_tsum_nat_add (m + 1), Finset.sum_range_succ', ha₀, add_zero, htail]
    refine add_le_add (Finset.sum_le_sum fun n hn => ?_) le_rfl
    have hn' := Finset.mem_range.mp hn
    have hspent : (n + 1) * j ≤ s := (Nat.le_div_iff_mul_le hj).mp hn'
    have hqpow : q ^ (n + 1) = Real.exp (-(2 * d.rate * E * massLevel d R ((n + 1) * j))) := by
      simp only [q, contactThermalParameter, ← Real.exp_nat_mul, E, j, massLevel, Nat.cast_mul]
      congr 1
      ring
    simpa only [error, a, finiteOccupationSurvival, ite_eq_left hspent, hqpow, bound, E] using
      dimensionRatio_thermal_error (d := d) hR hspent
  have hthin := thinnedOccupationWeight_l1_contraction hT.1.le hT.2 hp hgeom
  have hcontact (k : ℕ) :
      |contactLaw t u s k - contactThermalWeight t u s k| =
      |thinnedOccupationWeight (contactThermalTransmission t u s) p k -
        thinnedOccupationWeight (contactThermalTransmission t u s) (geometricOccupationWeight q) k| := by
    rw [contactLaw_eq_thinnedOccupationWeight t u hs he,
      thinnedOccupationWeight_geometric hq.1.le hq.2 hT.1.le hT.2]
    rfl
  simp_rw [hcontact]
  exact ⟨hthin.1, hthin.2.trans (hmass.trans (mul_le_mul_of_nonneg_left hsurv (by norm_num)))⟩

/-- Volume V `sp:V:ratio` on a positive mass range. The constants are uniform over a
positive rate interval, all scales, schedules, ports and ordinary incoming levels. The
curvature gives the summable frequency term at scale `1 / R²`. Rounding and the omitted
tail give the exponential remainder in `R²`. -/
theorem contactLaw_thermal_l1_uniform {δ rMin rMax x₀ : ℝ}
    (hδ : 0 < δ) (hrMin : 0 < rMin) (hRates : rMin ≤ rMax) (hx₀ : 0 < x₀) :
    ∃ Cν CR cν cR : ℝ, 0 ≤ Cν ∧ 0 ≤ CR ∧ 0 < cν ∧ 0 < cR ∧
      Summable (fun j : ℕ => (δ * (j : ℝ)) ^ 2 * Real.exp (-cν * (δ * (j : ℝ)))) ∧
      ∀ {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀), 0 < R →
        d.δ = δ → rMin ≤ d.rate → d.rate ≤ rMax →
        ∀ (u : t.Port) (s : ℕ), s ≠ 0 → ¬ exception t u s →
          x₀ ≤ massLevel d R s / R →
          let ν := δ * (t.freq u : ℝ)
          (∑' k, |contactLaw t u s k - contactThermalWeight t u s k|) ≤
            Cν / R ^ 2 * (ν ^ 2 * Real.exp (-cν * ν)) + CR * Real.exp (-cR * R ^ 2) := by
  let cν := rMin * x₀ / 2
  let cR := rMin * x₀ ^ 2 / 2
  let g := Real.exp (-cν * δ)
  let M := ∑' n : ℕ, (n : ℝ) ^ 2 * g ^ n
  let Cround := 8 / (rMin * δ * x₀)
  let q₀ := Real.exp (-(2 * rMin * x₀ * δ))
  let Ctail := 1 / (1 - q₀)
  have hrMax := hrMin.trans_le hRates
  have hcν : 0 < cν := by dsimp only [cν]; positivity
  have hcR : 0 < cR := by dsimp only [cR]; positivity
  have hg : 0 < g := Real.exp_pos _
  have hgN : ‖g‖ < 1 := by
    rw [Real.norm_of_nonneg hg.le]
    apply Real.exp_lt_one_iff.mpr
    simpa only [neg_mul] using neg_lt_zero.mpr (mul_pos hcν hδ)
  have hq₀ : q₀ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hM : 0 ≤ M := tsum_nonneg fun _ => by positivity
  have hseries : Summable (fun n : ℕ => (n : ℝ) ^ 2 * g ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hgN
  refine ⟨2 * rMax * M, 2 * (Cround + Ctail), cν, cR, by positivity, ?_, hcν, hcR, ?_, ?_⟩
  · exact mul_nonneg (by norm_num) (add_nonneg (by dsimp only [Cround]; positivity)
      (div_nonneg zero_le_one (sub_pos.mpr hq₀).le))
  · have hterm (j : ℕ) : (δ * (j : ℝ)) ^ 2 * Real.exp (-cν * (δ * (j : ℝ))) =
        δ ^ 2 * ((j : ℝ) ^ 2 * g ^ j) := by
      have hpow : Real.exp (-cν * (δ * (j : ℝ))) = g ^ j := by
        rw [show g = Real.exp (-cν * δ) from rfl, ← Real.exp_nat_mul]
        congr 1
        ring
      rw [hpow]
      ring
    simpa only [hterm] using hseries.mul_left (δ ^ 2)
  intro d F R s₀ t hR hdδ hrLo hrHi u s hs he hx
  dsimp only
  let r := d.rate
  have hr : 0 < r := hrMin.trans_le hrLo
  let E := massLevel d R s
  let j := t.freq u
  let m := s / j
  let ν := δ * (j : ℝ)
  let ω := massLevel d R j
  let q := contactThermalParameter t u s
  have hj := port_freq_pos t u
  have hq := contactThermalParameter_bounds t hR u hs
  have hE : 0 < E := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)) (div_pos d.positive.2.1 hR)
  have hω : 0 < ω := mul_pos (Nat.cast_pos.mpr hj) (div_pos d.positive.2.1 hR)
  have hν : δ ≤ ν := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_of_lt hj
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hj' hδ.le
  have hν₀ : 0 < ν := hδ.trans_le hν
  have hωEq : ω = ν / R := by simp only [ω, ν, massLevel, gap, hdδ]; ring
  have hscale : rMin * x₀ * ν ≤ r * E * ω := by
    calc
      _ ≤ r * x₀ * ν := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrLo hx₀.le) hν₀.le
      _ ≤ _ := by
        rw [hωEq, show r * E * (ν / R) = r * (E / R) * ν by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hr.le) hν₀.le
  have hmass : x₀ * R ≤ E := (le_div_iff₀ hR).mp hx
  have hmassExp : cR * R ^ 2 ≤ rMin * E ^ 2 / 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hx₀.le hR.le) hmass 2
    calc
      _ = (rMin / 2) * (x₀ * R) ^ 2 := by dsimp only [cR]; ring
      _ ≤ (rMin / 2) * E ^ 2 := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hround : (m : ℝ) * (4 * Real.exp (-(r * E ^ 2))) ≤ Cround * Real.exp (-cR * R ^ 2) := by
    have hlevel : (s : ℝ) = E * R / δ := by
      simp only [E, massLevel, gap, hdδ]
      field_simp [hδ.ne']
    have hindex : (m : ℝ) ≤ E ^ 2 / (δ * x₀) := by
      refine (Nat.cast_le.mpr (Nat.div_le_self s j)).trans ?_
      rw [hlevel, div_le_div_iff₀ hδ (mul_pos hδ hx₀)]
      nlinarith [mul_le_mul_of_nonneg_left hmass (show 0 ≤ E * δ by positivity)]
    have hpoly : rMin * E ^ 2 / 2 ≤ Real.exp (rMin * E ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (rMin * E ^ 2 / 2)]
    have hrate := mul_le_mul_of_nonneg_right hrLo (sq_nonneg E)
    calc
      _ ≤ (m : ℝ) * (4 * Real.exp (-(rMin * E ^ 2))) := by
        gcongr
      _ ≤ (E ^ 2 / (δ * x₀)) * (4 * Real.exp (-(rMin * E ^ 2))) :=
        mul_le_mul_of_nonneg_right hindex (by positivity)
      _ = Cround * ((rMin * E ^ 2 / 2) * Real.exp (-(rMin * E ^ 2))) := by
        dsimp only [Cround]
        field_simp
        ring
      _ ≤ Cround * (Real.exp (rMin * E ^ 2 / 2) * Real.exp (-(rMin * E ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le)
          (by dsimp only [Cround]; positivity)
      _ = Cround * Real.exp (-(rMin * E ^ 2 / 2)) := by
        rw [← Real.exp_add, show rMin * E ^ 2 / 2 + -(rMin * E ^ 2) = -(rMin * E ^ 2 / 2) by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
        (by dsimp only [Cround]; positivity)
  have htail : q ^ (m + 1) / (1 - q) ≤ Ctail * Real.exp (-cR * R ^ 2) := by
    have hqle : q ≤ q₀ := by
      have h := (mul_le_mul_of_nonneg_left hν (mul_nonneg hrMin.le hx₀.le)).trans hscale
      exact Real.exp_le_exp.mpr (by change -(2 * r * E * ω) ≤ -(2 * rMin * x₀ * δ); linarith)
    have hcap : E ≤ ((m + 1 : ℕ) : ℝ) * ω := by
      have h := (Nat.div_lt_iff_lt_mul hj).mp (Nat.lt_succ_self m)
      have h' : (s : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (j : ℝ) := by exact_mod_cast h.le
      simpa only [E, ω, massLevel, gap, hdδ, mul_assoc] using
        mul_le_mul_of_nonneg_right h' (div_pos hδ hR).le
    have hnum : q ^ (m + 1) ≤ Real.exp (-cR * R ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hcap (show 0 ≤ 2 * r * E by positivity)
      have hh : cR * R ^ 2 ≤ 2 * r * E ^ 2 :=
        hmassExp.trans (by
          linarith [mul_nonneg hr.le (sq_nonneg E), mul_le_mul_of_nonneg_right hrLo (sq_nonneg E)])
      rw [show q = Real.exp (-(2 * r * E * ω)) from rfl, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc
      _ ≤ Real.exp (-cR * R ^ 2) / (1 - q) :=
        div_le_div_of_nonneg_right hnum (sub_pos.mpr hq.2).le
      _ ≤ Real.exp (-cR * R ^ 2) / (1 - q₀) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (sub_pos.mpr hq₀) (sub_le_sub_left hqle _)
      _ = _ := by dsimp only [Ctail]; ring
  have hcurv : (∑ n ∈ Finset.range m, r * massLevel d R ((n + 1) * j) ^ 2 *
        Real.exp (-(r * E * massLevel d R ((n + 1) * j)))) ≤
      (rMax * M / R ^ 2) * (ν ^ 2 * Real.exp (-cν * ν)) := by
    let z := Real.exp (-cν * ν)
    have hpoint (n : ℕ) : r * massLevel d R ((n + 1) * j) ^ 2 *
        Real.exp (-(r * E * massLevel d R ((n + 1) * j))) ≤
          (rMax * ω ^ 2 * z) * (((n + 1 : ℕ) : ℝ) ^ 2 * g ^ (n + 1)) := by
      let l : ℝ := ((n + 1 : ℕ) : ℝ)
      have hl : 1 ≤ l := by dsimp only [l]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have hsplit : cν * ν + l * (cν * δ) ≤ l * (r * E * ω) := by
        calc
          _ ≤ l * (cν * ν) + l * (cν * ν) := add_le_add
            (le_mul_of_one_le_left (by positivity) hl)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hν hcν.le) (zero_le_one.trans hl))
          _ = l * (rMin * x₀ * ν) := by dsimp only [cν]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hscale (zero_le_one.trans hl)
      have hexp : Real.exp (-(r * E * (l * ω))) ≤ z * g ^ (n + 1) := by
        dsimp only [z, g]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by change -(r * E * (l * ω)) ≤ -cν * ν + l * (-cν * δ); nlinarith)
      rw [show massLevel d R ((n + 1) * j) = l * ω by
        simp only [l, ω, massLevel, Nat.cast_mul, mul_assoc]]
      calc
        _ ≤ r * (l * ω) ^ 2 * (z * g ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ rMax * (l * ω) ^ 2 * (z * g ^ (n + 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrHi (sq_nonneg _)) (by positivity)
        _ = (rMax * ω ^ 2 * z) * (l ^ 2 * g ^ (n + 1)) := by ring
    have hshift : (∑ n ∈ Finset.range m, ((n + 1 : ℕ) : ℝ) ^ 2 * g ^ (n + 1)) ≤ M := by
      have h := hseries.sum_le_tsum (Finset.range (m + 1)) (fun n _ => by positivity)
      rw [Finset.sum_range_succ'] at h
      simpa only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] using h
    calc
      _ ≤ ∑ n ∈ Finset.range m, (rMax * ω ^ 2 * z) * (((n + 1 : ℕ) : ℝ) ^ 2 * g ^ (n + 1)) :=
        Finset.sum_le_sum fun n _ => hpoint n
      _ ≤ (rMax * ω ^ 2 * z) * M := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hshift (by positivity)
      _ = _ := by rw [hωEq]; dsimp only [z]; ring
  let distance := ∑' k, |contactLaw t u s k - contactThermalWeight t u s k|
  have hraw := (contactLaw_thermal_l1_error t hR u hs he).2
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hraw
  change distance ≤ 2 * (((m : ℝ) * (4 * Real.exp (-(r * E ^ 2))) +
    ∑ n ∈ Finset.range m, r * massLevel d R ((n + 1) * j) ^ 2 *
      Real.exp (-(r * E * massLevel d R ((n + 1) * j)))) + q ^ (m + 1) / (1 - q)) at hraw
  change distance ≤ (2 * rMax * M) / R ^ 2 * (ν ^ 2 * Real.exp (-cν * ν)) +
    2 * (Cround + Ctail) * Real.exp (-cR * R ^ 2)
  exact hraw.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hround hcurv) htail) (by norm_num)).trans_eq (by ring))

/-- The compact comparison specialized to one fixed mesh. -/
theorem contactLaw_thermal_l1_compact {d : Mesh} {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ Cν CR cν cR : ℝ, 0 ≤ Cν ∧ 0 ≤ CR ∧ 0 < cν ∧ 0 < cR ∧
      Summable (fun j : ℕ => (d.δ * (j : ℝ)) ^ 2 * Real.exp (-cν * (d.δ * (j : ℝ)))) ∧
      ∀ {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀), 0 < R →
        ∀ (u : t.Port) (s : ℕ), s ≠ 0 → ¬ exception t u s →
          x₀ ≤ massLevel d R s / R →
          let ν := d.δ * (t.freq u : ℝ)
          (∑' k, |contactLaw t u s k - contactThermalWeight t u s k|) ≤
            Cν / R ^ 2 * (ν ^ 2 * Real.exp (-cν * ν)) + CR * Real.exp (-cR * R ^ 2) := by
  obtain ⟨Cν, CR, cν, cR, hCν, hCR, hcν, hcR, hsum, h⟩ :=
    contactLaw_thermal_l1_uniform d.positive.2.1 d.positive.2.2.2.2.2.1
      (le_rfl : d.rate ≤ d.rate) hx₀
  exact ⟨Cν, CR, cν, cR, hCν, hCR, hcν, hcR, hsum, fun t hR => h t hR rfl le_rfl le_rfl⟩

/-- The thinned geometric parameter is positive and below one at an ordinary
positive-mass contact. -/
theorem contactThermalOutgoingParameter_bounds (hR : 0 < R) (u : t.Port) {s : ℕ} (hs : s ≠ 0) :
    let v := thinnedGeometricParameter (contactThermalParameter t u s) (contactThermalTransmission t u s)
    0 < v ∧ v < 1 := by
  obtain ⟨hq₀, hq₁⟩ := contactThermalParameter_bounds t hR u hs
  obtain ⟨hT₀, hT₁⟩ := contactThermalTransmission_bounds t hR u hs
  let q := contactThermalParameter t u s
  let T := contactThermalTransmission t u s
  have hqT : q * (1 - T) ≤ q := mul_le_of_le_one_right hq₀.le (by linarith)
  have hd : 0 < 1 - q * (1 - T) := sub_pos.mpr (hqT.trans_lt hq₁)
  change 0 < q * T / (1 - q * (1 - T)) ∧ q * T / (1 - q * (1 - T)) < 1
  exact ⟨div_pos (mul_pos hq₀ hT₀) hd, (div_lt_one hd).mpr (by linarith only [hq₁])⟩

/-- Shannon entropy of a geometric occupation law with survival parameter `v`. -/
def geometricOccupationEntropy (v : ℝ) : ℝ :=
  -Real.log (1 - v) - (v / (1 - v)) * Real.log v

theorem hasSum_geometricOccupationWeight {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v < 1) :
    HasSum (geometricOccupationWeight v) 1 := by
  have hden := (sub_pos.mpr hv₁).ne'
  change HasSum (fun n : ℕ => (1 - v) * v ^ n) 1
  simpa only [mul_inv_cancel₀ hden] using (hasSum_geometric_of_lt_one hv₀ hv₁).mul_left (1 - v)

theorem hasSum_entropyWeight_geometricOccupationWeight {v : ℝ} (hv₀ : 0 < v) (hv₁ : v < 1) :
    HasSum (fun n => entropyWeight (geometricOccupationWeight v n)) (geometricOccupationEntropy v) := by
  have hvN : ‖v‖ < 1 := by rwa [Real.norm_of_nonneg hv₀.le]
  have hden : 0 < 1 - v := sub_pos.mpr hv₁
  have hsum := ((hasSum_geometric_of_lt_one hv₀.le hv₁).mul_left (-(1 - v) * Real.log (1 - v))).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hvN).mul_left (-(1 - v) * Real.log v))
  convert hsum using 1
  · funext n
    simp only [entropyWeight, geometricOccupationWeight, Real.log_mul hden.ne' (pow_ne_zero _ hv₀.ne'),
      Real.log_pow]
    ring
  · unfold geometricOccupationEntropy
    field_simp
    ring

/-- Geometric excess in the entropy sum beyond the outcomes below `cap`. -/
theorem hasSum_entropyWeight_geometricOccupationWeight_tail {v : ℝ}
    (hv₀ : 0 < v) (hv₁ : v < 1) (cap : ℕ) :
    HasSum (fun n => entropyWeight (geometricOccupationWeight v (n + cap)))
      (v ^ cap * (geometricOccupationEntropy v - (cap : ℝ) * Real.log v)) := by
  have hent := hasSum_entropyWeight_geometricOccupationWeight hv₀ hv₁
  have hnorm := (hasSum_geometricOccupationWeight hv₀.le hv₁).mul_right ((cap : ℝ) * Real.log v)
  have h := (hent.sub hnorm).mul_left (v ^ cap)
  have hden : 0 < 1 - v := sub_pos.mpr hv₁
  convert h using 1
  · funext n
    have hgeo : 0 < geometricOccupationWeight v n := mul_pos hden (pow_pos hv₀ _)
    rw [show geometricOccupationWeight v (n + cap) = v ^ cap * geometricOccupationWeight v n by
      simp only [geometricOccupationWeight, pow_add]; ring]
    simp only [entropyWeight, Real.log_mul (pow_ne_zero _ hv₀.ne') hgeo.ne', Real.log_pow]
    ring
  · ring

private theorem geometricOccupationWeight_mem_Icc {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) (k : ℕ) :
    geometricOccupationWeight v k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (sub_nonneg.mpr hv₁) (pow_nonneg hv₀ _),
    (mul_le_of_le_one_right (sub_nonneg.mpr hv₁) (pow_le_one₀ hv₀ hv₁)).trans (sub_le_self _ hv₀)⟩

/-- Finite conditional Shannon entropy at the actual parent versus full
thermal entropy. The continuity cost uses the unhalved `ℓ¹` error. The second
cost is the exact geometric entropy beyond the finite alphabet. -/
theorem contactLaw_entropy_thermal_error (hR : 0 < R) (u : t.Port) {s : ℕ}
    (hs : s ≤ s₀) (hs₀ : s ≠ 0) (he : ¬ exception t u s) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hε : (∑' k, |contactLaw t u s k - contactThermalWeight t u s k|) ≤ ε) :
    let v := thinnedGeometricParameter (contactThermalParameter t u s) (contactThermalTransmission t u s)
    |(∑ k : Fin (s₀ + 1), entropyWeight (contactLaw t u s k.val)) - geometricOccupationEntropy v| ≤
      ε * (2 + Real.log (s₀ + 1 : ℝ) - Real.log ε) +
        v ^ (s₀ + 1) * (geometricOccupationEntropy v - (s₀ + 1 : ℝ) * Real.log v) := by
  let v := thinnedGeometricParameter (contactThermalParameter t u s) (contactThermalTransmission t u s)
  let p (k : Fin (s₀ + 1)) := contactLaw t u s k.val
  let q (k : Fin (s₀ + 1)) := geometricOccupationWeight v k.val
  obtain ⟨hv₀, hv₁⟩ := contactThermalOutgoingParameter_bounds t hR u hs₀
  have hp (k : Fin (s₀ + 1)) : p k ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨contactLaw_nonneg t hR u s k.val, ?_⟩
    have hk := Finset.single_le_sum (f := p) (fun i _ => contactLaw_nonneg t hR u s i.val)
      (Finset.mem_univ k)
    exact hk.trans_eq (contactLaw_sum t hR u hs)
  have hq (k : Fin (s₀ + 1)) : q k ∈ Set.Icc (0 : ℝ) 1 :=
    geometricOccupationWeight_mem_Icc hv₀.le hv₁.le k.val
  have hfinite : ∑ k, |p k - q k| ≤ ε := by
    have hsum := (contactLaw_thermal_l1_error t hR u hs₀ he).1
    change (∑ k : Fin (s₀ + 1), |contactLaw t u s k.val - contactThermalWeight t u s k.val|) ≤ ε
    rw [Fin.sum_univ_eq_sum_range (fun k => |contactLaw t u s k - contactThermalWeight t u s k|)]
    exact (hsum.sum_le_tsum (Finset.range (s₀ + 1)) (fun _ _ => abs_nonneg _)).trans hε
  have hcontinuity := classicalEntropyContinuity p q hp hq hε₀ hε₁ hfinite
  have hgeom := hasSum_entropyWeight_geometricOccupationWeight hv₀ hv₁
  have htail := hasSum_entropyWeight_geometricOccupationWeight_tail hv₀ hv₁ (s₀ + 1)
  let excess := v ^ (s₀ + 1) * (geometricOccupationEntropy v - (s₀ + 1 : ℝ) * Real.log v)
  have htail' : (∑' n, entropyWeight (geometricOccupationWeight v (n + (s₀ + 1)))) = excess := by
    simpa only [Nat.cast_add, Nat.cast_one, excess] using htail.tsum_eq
  have hsplit : (∑ k, entropyWeight (q k)) + excess = geometricOccupationEntropy v := by
    change (∑ k : Fin (s₀ + 1), entropyWeight (geometricOccupationWeight v k.val)) + excess = _
    rw [Fin.sum_univ_eq_sum_range (fun k => entropyWeight (geometricOccupationWeight v k)),
      ← htail']
    exact (hgeom.summable.sum_add_tsum_nat_add (s₀ + 1)).trans hgeom.tsum_eq
  have hexcess : 0 ≤ excess := by
    rw [← htail']
    refine tsum_nonneg fun n => ?_
    have h := geometricOccupationWeight_mem_Icc hv₀.le hv₁.le (n + (s₀ + 1))
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h.1) (Real.log_nonpos h.1 h.2)
  change |(∑ k, entropyWeight (p k)) - geometricOccupationEntropy v| ≤
    ε * (2 + Real.log (s₀ + 1 : ℝ) - Real.log ε) + excess
  rw [← hsplit, sub_add_eq_sub_sub]
  refine (abs_sub _ _).trans (add_le_add ?_ (le_of_eq (abs_of_nonneg hexcess)))
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hcontinuity

private theorem entropyWeight_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) :
    entropyWeight x ≤ 2 * Real.sqrt x := by
  rcases hx.eq_or_lt with hzero | hpos
  · simp [← hzero, entropyWeight]
  let z := Real.sqrt x
  have hz : 0 < z := Real.sqrt_pos.2 hpos
  have hzsq : z ^ 2 = x := Real.sq_sqrt hx
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv, show Real.log z = Real.log x / 2 from Real.log_sqrt hx] at hlog
  have hle : -Real.log x ≤ 2 * z⁻¹ := by linarith
  calc
    _ = x * -Real.log x := by unfold entropyWeight; ring
    _ ≤ x * (2 * z⁻¹) := mul_le_mul_of_nonneg_left hle hx
    _ = 2 * z := by rw [← hzsq]; field_simp

private theorem geometricOccupationEntropy_excess_le {v b : ℝ} (hv₀ : 0 < v) (hv₁ : v < 1)
    (hb₀ : 0 ≤ b) (hb₁ : b < 1) (hvb : v ≤ b ^ 2) (cap : ℕ) :
    v ^ cap * (geometricOccupationEntropy v - (cap : ℝ) * Real.log v) ≤
      2 * b ^ cap / (1 - b) := by
  have hpoint (n : ℕ) : entropyWeight (geometricOccupationWeight v n) ≤ 2 * b ^ n := by
    have hn := geometricOccupationWeight_mem_Icc hv₀.le hv₁.le n
    have hpow : geometricOccupationWeight v n ≤ (b ^ n) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
      exact (mul_le_of_le_one_left (pow_nonneg hv₀.le _) (sub_le_self _ hv₀.le)).trans
        (pow_le_pow_left₀ hv₀.le hvb n)
    exact (entropyWeight_le_two_sqrt hn.1).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨pow_nonneg hb₀ _, hpow⟩) (by norm_num))
  have hs := ((summable_nat_add_iff cap).mpr (summable_geometric_of_lt_one hb₀ hb₁)).mul_left 2
  have htail := hasSum_entropyWeight_geometricOccupationWeight_tail hv₀ hv₁ cap
  calc
    _ = ∑' n, entropyWeight (geometricOccupationWeight v (n + cap)) := htail.tsum_eq.symm
    _ ≤ ∑' n : ℕ, 2 * b ^ (n + cap) :=
      htail.summable.tsum_le_tsum (fun n => hpoint (n + cap)) hs
    _ = (2 * b ^ cap) * (∑' n : ℕ, b ^ n) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n => by rw [pow_add]; ring
    _ = _ := by rw [tsum_geometric_of_lt_one hb₀ hb₁, div_eq_mul_inv]

/-- On a compact positive mass range the exact entropy beyond the finite path
alphabet is exponentially small in `R²`, uniformly down to zero transmission.
The design rate only enters this bound through its positive lower bound. -/
theorem contactThermalEntropy_excess_le (hR : 0 < R) (u : t.Port) {s : ℕ}
    (hs : s ≤ s₀) (hs₀ : s ≠ 0) {rMin x₀ : ℝ}
    (hrMin : 0 < rMin) (hrate : rMin ≤ d.rate) (hx₀ : 0 < x₀)
    (hx : x₀ ≤ massLevel d R s / R) :
    let v := thinnedGeometricParameter (contactThermalParameter t u s) (contactThermalTransmission t u s)
    v ^ (s₀ + 1) * (geometricOccupationEntropy v - (s₀ + 1 : ℝ) * Real.log v) ≤
      2 / (1 - Real.exp (-(rMin * x₀ * d.δ))) * Real.exp (-(rMin * x₀ ^ 2 * R ^ 2)) := by
  let v := thinnedGeometricParameter (contactThermalParameter t u s) (contactThermalTransmission t u s)
  let q := contactThermalParameter t u s
  let T := contactThermalTransmission t u s
  let r := d.rate
  let E := massLevel d R s
  let j := t.freq u
  let ω := massLevel d R j
  let m := s / j
  let b := Real.exp (-(r * E * ω))
  let b₀ := Real.exp (-(rMin * x₀ * d.δ))
  obtain ⟨hv₀, hv₁⟩ := contactThermalOutgoingParameter_bounds t hR u hs₀
  obtain ⟨hq₀, hq₁⟩ := contactThermalParameter_bounds t hR u hs₀
  obtain ⟨hT₀, hT₁⟩ := contactThermalTransmission_bounds t hR u hs₀
  have hj := port_freq_pos t u
  have hδ := d.positive.2.1
  have hr : 0 < r := hrMin.trans_le hrate
  have hE : 0 < E := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs₀)) (div_pos hδ hR)
  have hω : 0 < ω := mul_pos (Nat.cast_pos.mpr hj) (div_pos hδ hR)
  have hvq : v ≤ q := by
    have hd : 0 < 1 - q * (1 - T) :=
      sub_pos.mpr ((mul_le_of_le_one_right hq₀.le (by linarith)).trans_lt hq₁)
    change q * T / (1 - q * (1 - T)) ≤ q
    apply (div_le_iff₀ hd).mpr
    have hmul : 0 ≤ (1 - q) * (1 - T) := mul_nonneg (sub_pos.mpr hq₁).le (sub_nonneg.mpr hT₁)
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hmul]) hq₀.le
  have hbq : b ^ 2 = q := by
    dsimp only [b, q, contactThermalParameter, r, E, ω, j]
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have hb₀ : 0 < b := Real.exp_pos _
  have hb₁ : b < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hbase : b ≤ b₀ := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_of_lt hj
    have hω' : d.δ ≤ (j : ℝ) * d.δ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hj' hδ.le
    have hscale : rMin * x₀ * d.δ ≤ r * E * ω := by
      calc
        _ ≤ rMin * x₀ * ((j : ℝ) * d.δ) :=
          mul_le_mul_of_nonneg_left hω' (by positivity)
        _ ≤ r * (E / R) * ((j : ℝ) * d.δ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hrate hx hx₀.le hr.le) (by positivity)
        _ = _ := by simp only [ω, massLevel, gap]; ring
    exact Real.exp_le_exp.mpr (neg_le_neg hscale)
  have hb₀₁ : b₀ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hcap : E ≤ ((m + 1 : ℕ) : ℝ) * ω := by
    have h := (Nat.div_lt_iff_lt_mul hj).mp (Nat.lt_succ_self m)
    have h' : (s : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (j : ℝ) := by exact_mod_cast h.le
    simpa only [E, ω, massLevel, gap, mul_assoc] using
      mul_le_mul_of_nonneg_right h' (div_pos hδ hR).le
  have hpower : b ^ (s₀ + 1) ≤ Real.exp (-(rMin * x₀ ^ 2 * R ^ 2)) := by
    have hindex := Nat.succ_le_succ ((Nat.div_le_self s j).trans hs)
    refine (pow_le_pow_of_le_one hb₀.le hb₁.le hindex).trans ?_
    have hmass : x₀ * R ≤ E := (le_div_iff₀ hR).mp hx
    have hsq := pow_le_pow_left₀ (mul_nonneg hx₀.le hR.le) hmass 2
    have hcompare := mul_le_mul hrate hsq (sq_nonneg _) hr.le
    have hprod := mul_le_mul_of_nonneg_left hcap (show 0 ≤ r * E by positivity)
    rw [show b = Real.exp (-(r * E * ω)) from rfl, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hexcess := geometricOccupationEntropy_excess_le hv₀ hv₁ hb₀.le hb₁ (hbq.symm ▸ hvq) (s₀ + 1)
  change v ^ (s₀ + 1) * (geometricOccupationEntropy v - (s₀ + 1 : ℝ) * Real.log v) ≤
    2 / (1 - b₀) * Real.exp (-(rMin * x₀ ^ 2 * R ^ 2))
  calc
    _ ≤ 2 * b ^ (s₀ + 1) / (1 - b) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hexcess
    _ ≤ 2 * Real.exp (-(rMin * x₀ ^ 2 * R ^ 2)) / (1 - b) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpower (by norm_num)) (sub_pos.mpr hb₁).le
    _ ≤ 2 * Real.exp (-(rMin * x₀ ^ 2 * R ^ 2)) / (1 - b₀) :=
      div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hb₀₁) (sub_le_sub_left hbase _)
    _ = _ := by ring

/-- The mean of the independent outgoing geometric law is the thermal mean
at the actual parent fraction and port frequency. -/
theorem contactThermalOutgoingParameter_odds_eq_nThermal (hR : 0 < R) (u : t.Port) {s : ℕ}
    (hs : s ≠ 0) :
    let v := thinnedGeometricParameter (contactThermalParameter t u s) (contactThermalTransmission t u s)
    v / (1 - v) = nThermal d F (massLevel d R s / R) (t.lineAt u) (t.freq u - 1) := by
  let E := massLevel d R s
  let j := t.freq u
  let ω := massLevel d R j
  let x := 2 * d.rate * E * ω
  let q := contactThermalParameter t u s
  let T := contactThermalTransmission t u s
  let v := thinnedGeometricParameter q T
  let den := 1 - q * (1 - T)
  obtain ⟨hq₀, hq₁⟩ := contactThermalParameter_bounds t hR u hs
  obtain ⟨hT₀, _⟩ := contactThermalTransmission_bounds t hR u hs
  obtain ⟨_, hv₁⟩ := contactThermalOutgoingParameter_bounds t hR u hs
  have hden : 0 < den := sub_pos.mpr ((mul_le_of_le_one_right hq₀.le
    (show 1 - T ≤ 1 by linarith)).trans_lt hq₁)
  have hgap : 1 - v = (1 - q) / den := by
    apply (eq_div_iff hden.ne').mpr
    rw [sub_mul, show v = q * T / den from rfl, div_mul_cancel₀ _ hden.ne']
    dsimp only [den]
    ring
  have hmean : v / (1 - v) = T * (q / (1 - q)) := by
    rw [hgap, show v = q * T / den from rfl]
    field_simp [hden.ne', (sub_pos.mpr hq₁).ne']
  have hj : 0 < j := port_freq_pos t u
  have hindex : (((j - 1 : ℕ) : ℝ) + 1) = (j : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (Nat.one_le_of_lt hj)
  have hslot : E / R * ((((j - 1 : ℕ) : ℝ) + 1) * d.δ) = E * ω := by
    rw [hindex]
    simp only [ω, massLevel, gap]
    ring
  have hthermal : nThermal d F (E / R) (t.lineAt u) (j - 1) = T / (Real.exp x - 1) := by
    dsimp only [nThermal]
    rw [hslot, show 2 * d.rate * (E / R) * ((((j - 1 : ℕ) : ℝ) + 1) * d.δ) = x by
      rw [mul_assoc, hslot]
      dsimp only [x]
      ring]
    rfl
  have hqexp : q * Real.exp x = 1 := by
    rw [show q = Real.exp (-x) from rfl, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hxden : Real.exp x - 1 ≠ 0 := by
    intro hz
    have h : Real.exp x = 1 := sub_eq_zero.mp hz
    change q < 1 at hq₁
    rw [h, mul_one] at hqexp
    exact hq₁.ne hqexp
  change v / (1 - v) = nThermal d F (E / R) (t.lineAt u) (j - 1)
  rw [hmean, hthermal]
  have hqden : 1 - q ≠ 0 := (sub_pos.mpr hq₁).ne'
  have hproduct : q * (Real.exp x - 1) = 1 - q := by rw [mul_sub, hqexp, mul_one]
  apply (eq_div_iff hxden).mpr
  rw [mul_assoc, div_mul_eq_mul_div, hproduct, div_self hqden, mul_one]

theorem contactThermalWeight_mean_eq_nThermal (hR : 0 < R) (u : t.Port) {s : ℕ} (hs : s ≠ 0) :
    (∑' k : ℕ, (k : ℝ) * contactThermalWeight t u s k) =
      nThermal d F (massLevel d R s / R) (t.lineAt u) (t.freq u - 1) := by
  let v := thinnedGeometricParameter (contactThermalParameter t u s) (contactThermalTransmission t u s)
  obtain ⟨hv₀, hv₁⟩ := contactThermalOutgoingParameter_bounds t hR u hs
  have hvN : ‖v‖ < 1 := by rwa [Real.norm_of_nonneg hv₀.le]
  have hterm (k : ℕ) : (k : ℝ) * contactThermalWeight t u s k =
      (1 - v) * ((k : ℝ) * v ^ k) := by
    change (k : ℝ) * ((1 - v) * v ^ k) = _
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hvN,
    ← contactThermalOutgoingParameter_odds_eq_nThermal t hR u hs]
  change (1 - v) * (v / (1 - v) ^ 2) = v / (1 - v)
  field_simp [(sub_pos.mpr hv₁).ne']

/-- Identifies the thermal Shannon target with the geometric entropy function evaluated at
the actual thermal mean. -/
theorem contactThermalEntropy_eq_nThermal (hR : 0 < R) (u : t.Port) {s : ℕ} (hs : s ≠ 0) :
    let v := thinnedGeometricParameter (contactThermalParameter t u s) (contactThermalTransmission t u s)
    let μ := nThermal d F (massLevel d R s / R) (t.lineAt u) (t.freq u - 1)
    geometricOccupationEntropy v = (1 + μ) * Real.log (1 + μ) - μ * Real.log μ := by
  let v := thinnedGeometricParameter (contactThermalParameter t u s) (contactThermalTransmission t u s)
  let μ := v / (1 - v)
  obtain ⟨hv₀, hv₁⟩ := contactThermalOutgoingParameter_bounds t hR u hs
  have hden : 1 - v ≠ 0 := (sub_pos.mpr hv₁).ne'
  have h1μ : 1 + μ = (1 - v)⁻¹ := by dsimp only [μ]; field_simp [hden]; ring
  have hlogOne : Real.log (1 + μ) = -Real.log (1 - v) := by rw [h1μ, Real.log_inv]
  have hlog : Real.log μ = Real.log v - Real.log (1 - v) := Real.log_div hv₀.ne' hden
  dsimp only
  rw [← contactThermalOutgoingParameter_odds_eq_nThermal t hR u hs]
  change geometricOccupationEntropy v = (1 + μ) * Real.log (1 + μ) - μ * Real.log μ
  unfold geometricOccupationEntropy
  rw [hlogOne, hlog]
  dsimp only [μ]
  ring

end QG.Scalar.Records
