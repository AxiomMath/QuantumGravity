import QG.Scalar.BlackHoles.Records.Histories.Drift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Compact frequency bands of the thermal Riemann sums. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

/-- Indices of right endpoints on the frequency band `(a,b]`. -/
def frequencyBandIndices (δ a b : ℝ) : Finset ℕ :=
  Finset.Ico ⌊a / δ⌋₊ ⌊b / δ⌋₊

theorem mem_frequencyBandIndices {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (j : ℕ) :
    j ∈ frequencyBandIndices δ a b ↔ a < ((j : ℝ) + 1) * δ ∧ ((j : ℝ) + 1) * δ ≤ b := by
  rw [frequencyBandIndices, Finset.mem_Ico, ← Nat.lt_succ_iff, Nat.floor_lt (div_nonneg ha hδ.le),
    ← Nat.succ_le_iff, Nat.le_floor_iff (div_nonneg hb hδ.le), Nat.cast_succ,
    div_lt_iff₀ hδ, le_div_iff₀ hδ]

/-- The full compact band lies in the actual frozen-round frequency menu once
its top is below the soft cutoff. -/
theorem frequencyBandIndices_subset_range_jMax (d : Mesh) {a b R : ℝ}
    (hb : b ≤ Real.log R ^ 2) :
    frequencyBandIndices d.δ a b ⊆ Finset.range (jMax d R) := by
  intro j hj
  have hj' := (Finset.mem_Ico.mp hj).2
  exact Finset.mem_range.mpr (hj'.trans_le
    (Nat.floor_mono (div_le_div_of_nonneg_right hb d.positive.2.1.le)))

/-- The right-endpoint error on `(a,b]` is a cellwise continuity error and two
boundary cells. The sampled function may differ from the integrated function,
so the same estimate accommodates a varying rate parameter. -/
theorem frequencyBand_riemann_error {f g : ℝ → ℝ} {δ a b c M η : ℝ}
    (hδ : 0 < δ) (ha : 0 ≤ a) (hab : a ≤ b) (hc : c ≤ a - δ)
    (hg : ContinuousOn g (Icc c b)) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hbound : ∀ k ∈ Icc c b, |g k| ≤ M)
    (hclose : ∀ k ∈ Icc c b, ∀ z ∈ Icc c b, |k - z| ≤ δ → |f k - g z| ≤ η) :
    |δ * (∑ j ∈ frequencyBandIndices δ a b, f (((j : ℝ) + 1) * δ)) -
      ∫ z in a..b, g z| ≤ η * (b - a + δ) + 2 * M * δ := by
  let m := ⌊a / δ⌋₊
  let n := ⌊b / δ⌋₊
  let edge (j : ℕ) := (j : ℝ) * δ
  have hmn : m ≤ n := Nat.floor_mono (div_le_div_of_nonneg_right hab hδ.le)
  have hmono : Monotone edge := fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hδ.le
  have hm : edge m ≤ a := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg ha hδ.le))
  have hn : edge n ≤ b := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (ha.trans hab) hδ.le))
  have ham : a < edge m + δ := by
    rw [show edge m + δ = ((m : ℝ) + 1) * δ by dsimp only [edge]; ring]
    exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  have hbn : b < edge n + δ := by
    rw [show edge n + δ = ((n : ℝ) + 1) * δ by dsimp only [edge]; ring]
    exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  have hcm : c ≤ edge m := hc.trans (by linarith only [ham])
  have hwidth (j : ℕ) : edge (j + 1) - edge j = δ := by
    simp only [edge, Nat.cast_add, Nat.cast_one]
    ring
  have hInt {u v : ℝ} (hcu : c ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
      IntervalIntegrable g volume u v :=
    (hg.mono fun _ hz => ⟨hcu.trans hz.1, hz.2.trans hvb⟩).intervalIntegrable_of_Icc huv
  have hcellInt (j : ℕ) (hj : j ∈ Ico m n) : IntervalIntegrable g volume (edge j) (edge (j + 1)) :=
    hInt (hcm.trans (hmono hj.1)) (hmono (Nat.le_succ _)) ((hmono (Nat.succ_le_of_lt hj.2)).trans hn)
  have hsum : (∑ j ∈ Finset.Ico m n, ∫ z in edge j..edge (j + 1), g z) =
      ∫ z in edge m..edge n, g z :=
    intervalIntegral.sum_integral_adjacent_intervals_Ico hmn hcellInt
  have hpoint (j : ℕ) (hj : j ∈ Finset.Ico m n) :
      |δ * f (edge (j + 1)) - ∫ z in edge j..edge (j + 1), g z| ≤ η * δ := by
    have hj' := Finset.mem_Ico.mp hj
    have hcj := hcm.trans (hmono hj'.1)
    have hjb := (hmono (Nat.succ_le_of_lt hj'.2)).trans hn
    have hjstep := hmono (Nat.le_succ j)
    have hsub := intervalIntegral.integral_sub
      (f := fun _ => f (edge (j + 1))) intervalIntegrable_const (hcellInt j hj')
    rw [intervalIntegral.integral_const, smul_eq_mul, hwidth] at hsub
    rw [← hsub]
    have hi : ∀ z ∈ uIoc (edge j) (edge (j + 1)), ‖f (edge (j + 1)) - g z‖ ≤ η := by
      intro z hz
      rw [uIoc_of_le hjstep] at hz
      rw [Real.norm_eq_abs]
      refine hclose _ ⟨hcj.trans hjstep, hjb⟩ z ⟨hcj.trans hz.1.le, hz.2.trans hjb⟩ ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hz.2), ← hwidth j]
      exact sub_le_sub_left hz.1.le _
    simpa only [Real.norm_eq_abs, hwidth, abs_of_pos hδ] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := fun z => f (edge (j + 1)) - g z) hi
  have hcells :
      |δ * (∑ j ∈ frequencyBandIndices δ a b, f (((j : ℝ) + 1) * δ)) -
        ∫ z in edge m..edge n, g z| ≤ η * (b - a + δ) := by
    have hlength : ((n - m : ℕ) : ℝ) * δ ≤ b - a + δ := by
      rw [Nat.cast_sub hmn, sub_mul]
      change edge n - edge m ≤ _
      linarith only [hn, ham]
    have hedge (j : ℕ) : ((j : ℝ) + 1) * δ = edge (j + 1) := by
      simp only [edge, Nat.cast_add, Nat.cast_one]
    simp only [hedge, frequencyBandIndices]
    change |δ * (∑ j ∈ Finset.Ico m n, f (edge (j + 1))) -
      ∫ z in edge m..edge n, g z| ≤ _
    rw [Finset.mul_sum, ← hsum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.Ico m n, |δ * f (edge (j + 1)) - ∫ z in edge j..edge (j + 1), g z| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Ico m n, η * δ := Finset.sum_le_sum hpoint
      _ = η * (((n - m : ℕ) : ℝ) * δ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlength hη
  have hend {u v : ℝ} (hcu : c ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hvδ : v - u ≤ δ) :
      |∫ z in u..v, g z| ≤ M * δ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := u) (b := v)
      (C := M) (fun z hz => by
        rw [uIoc_of_le huv] at hz
        simpa only [Real.norm_eq_abs] using hbound z ⟨hcu.trans hz.1.le, hz.2.trans hvb⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] at h
    exact h.trans (mul_le_mul_of_nonneg_left hvδ hM)
  have hdecomp : (∫ z in edge m..edge n, g z) - (∫ z in a..b, g z) =
      (∫ z in edge m..a, g z) - (∫ z in edge n..b, g z) := by
    have h₁ := intervalIntegral.integral_add_adjacent_intervals
      (hInt hcm (hmono hmn) hn) (hInt (hcm.trans (hmono hmn)) hn le_rfl)
    have h₂ := intervalIntegral.integral_add_adjacent_intervals
      (hInt hcm hm hab) (hInt (hcm.trans hm) hab le_rfl)
    linarith only [h₁, h₂]
  have hendpoints : |(∫ z in edge m..edge n, g z) - ∫ z in a..b, g z| ≤ 2 * M * δ := by
    rw [hdecomp]
    refine (abs_sub _ _).trans ?_
    have hleft := hend hcm hm hab (by linarith only [ham])
    have hright := hend (hcm.trans (hmono hmn)) hn le_rfl (by linarith only [hbn])
    linarith only [hleft, hright]
  exact (abs_sub_le _ (∫ z in edge m..edge n, g z) _).trans (add_le_add hcells hendpoints)

/-- The exact physical frequency measure of one period. -/
theorem frequencyBand_sum_div_period (d : Mesh) (S : ℝ) :
    S / τ₀ d = d.v * (d.δ * S) / (2 * Real.pi) := by
  rw [τ₀, div_div_eq_mul_div]
  ring

/-- The period-normalized right-endpoint sums converge uniformly in the mass
parameter on a compact rectangle. The mesh spacing, rate and speed may refine
independently along the filter. -/
theorem frequencyBand_tendstoUniformlyOn
    {ι : Type*} {l : Filter ι} (d : ι → Mesh) {r₀ x₀ x₁ a b : ℝ}
    (hr₀ : 0 < r₀) (ha : 0 < a) (hab : a ≤ b)
    (hδ : Tendsto (fun n => (d n).δ) l (𝓝 0))
    (hrate : Tendsto (fun n => (d n).rate) l (𝓝 r₀))
    (hspeed : Tendsto (fun n => (d n).v) l (𝓝 1))
    {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (r₀ / 2) (2 * r₀) ×ˢ (Icc x₀ x₁ ×ˢ Icc (a / 2) b))) :
    TendstoUniformlyOn
      (fun n x => (∑ j ∈ frequencyBandIndices (d n).δ a b,
        f ((d n).rate, x, ((j : ℝ) + 1) * (d n).δ)) / τ₀ (d n))
      (fun x => (∫ k in a..b, f (r₀, x, k)) / (2 * Real.pi))
      l (Icc x₀ x₁) := by
  let S := Icc (r₀ / 2) (2 * r₀) ×ˢ (Icc x₀ x₁ ×ˢ Icc (a / 2) b)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hf
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hR₀ : r₀ ∈ Icc (r₀ / 2) (2 * r₀) := ⟨by linarith, by linarith⟩
  have hRnear : ∀ᶠ n in l, (d n).rate ∈ Icc (r₀ / 2) (2 * r₀) :=
    hrate.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hUC := Metric.uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous hf)
  have hπ : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  let H := b - a + 1 + 2 * M + M * (b - a)
  have hH : 0 < H := by
    dsimp only [H]
    linarith [mul_nonneg hM (sub_nonneg.mpr hab)]
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let η := ε * (2 * Real.pi) / (2 * H)
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨ρ, hρ, hclose⟩ := hUC η hη
  let Δ := min ρ (min (a / 2) (min 1 η))
  have hΔ : 0 < Δ := lt_min hρ (lt_min (half_pos ha) (lt_min zero_lt_one hη))
  have hδnear : ∀ᶠ n in l, (d n).δ < Δ := hδ.eventually (gt_mem_nhds hΔ)
  have hrateNear := (Metric.tendsto_nhds.mp hrate) ρ hρ
  have hspeedNear := (Metric.tendsto_nhds.mp hspeed) η hη
  filter_upwards [hδnear, hRnear, hrateNear, hspeedNear] with n hΔn hrn hrateₙ hspeedₙ x hx
  let δ := (d n).δ
  let v := (d n).v
  let g (k : ℝ) := f (r₀, x, k)
  let gₙ (k : ℝ) := f ((d n).rate, x, k)
  have hδ₀ : 0 < δ := (d n).positive.2.1
  have hδρ : δ < ρ := hΔn.trans_le (min_le_left _ _)
  have hδa : δ ≤ a / 2 := hΔn.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₁ : δ ≤ 1 := hΔn.le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδη : δ ≤ η := hΔn.le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hparam (k : ℝ) (hk : k ∈ Icc (a / 2) b) : (r₀, x, k) ∈ S := ⟨hR₀, hx, hk⟩
  have hg : ContinuousOn g (Icc (a / 2) b) :=
    hf.comp (by fun_prop : ContinuousOn (fun k : ℝ => (r₀, x, k)) (Icc (a / 2) b)) hparam
  have hbound (k : ℝ) (hk : k ∈ Icc (a / 2) b) : |g k| ≤ M :=
    (Real.norm_eq_abs _ ▸ hM₀ _ (hparam k hk)).trans (le_max_left _ _)
  have hlocal (k : ℝ) (hk : k ∈ Icc (a / 2) b) (z : ℝ) (hz : z ∈ Icc (a / 2) b)
      (h : |k - z| ≤ δ) : |gₙ k - g z| ≤ η := by
    have hp : ((d n).rate, x, k) ∈ S := ⟨hrn, hx, hk⟩
    have hpq : dist ((d n).rate, x, k) (r₀, x, z) < ρ := by
      simp only [Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨hrateₙ, hρ, by rw [Real.dist_eq]; exact h.trans_lt hδρ⟩
    exact (Real.dist_eq _ _ ▸ hclose _ hp _ (hparam z hz) hpq).le
  let I := ∫ k in a..b, g k
  let A := δ * ∑ j ∈ frequencyBandIndices δ a b, gₙ (((j : ℝ) + 1) * δ)
  have hI : |I| ≤ M * (b - a) := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := a) (b := b)
      (C := M) (fun z hz => by
        rw [uIoc_of_le hab] at hz
        simpa only [Real.norm_eq_abs] using
          hbound z ⟨(by linarith only [ha] : a / 2 ≤ a).trans hz.1.le, hz.2⟩)
    simpa only [I, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hi
  have hA : |A - I| ≤ η * (b - a + 1) + 2 * M * η := by
    have h := frequencyBand_riemann_error hδ₀ ha.le hab
      (by linarith only [hδa] : a / 2 ≤ a - δ) hg hM hη.le hbound hlocal
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hδ₁) hη.le)
      (mul_le_mul_of_nonneg_left hδη (by positivity)))
  have hv : 0 < v := (by norm_num : (0 : ℝ) < 3 / 4).trans (d n).positive.2.2.2.2.1.1
  have hv₁ : v ≤ 1 := (d n).positive.2.2.2.2.1.2.le
  have hvnear : |v - 1| ≤ η := (Real.dist_eq _ _ ▸ hspeedₙ).le
  rw [dist_comm, Real.dist_eq, frequencyBand_sum_div_period]
  change |v * A / (2 * Real.pi) - I / (2 * Real.pi)| < ε
  rw [← sub_div, abs_div, abs_of_pos hπ]
  apply (div_lt_iff₀ hπ).mpr
  calc
    _ = |v * (A - I) + (v - 1) * I| := by congr 1; ring
    _ ≤ v * |A - I| + |v - 1| * |I| := by
      simpa only [abs_mul, abs_of_pos hv] using abs_add_le (v * (A - I)) ((v - 1) * I)
    _ ≤ (η * (b - a + 1) + 2 * M * η) + η * (M * (b - a)) := add_le_add
      ((mul_le_of_le_one_left (abs_nonneg _) hv₁).trans hA)
      (mul_le_mul hvnear hI (abs_nonneg _) hη.le)
    _ = η * H := by dsimp only [H]; ring
    _ = ε * (2 * Real.pi) / 2 := by
      dsimp only [η]
      field_simp [hH.ne']
    _ < _ := by linarith [mul_pos hε hπ]

/-- Thermal occupation at a continuous dimensionless frequency and rate. -/
def thermalOccupationDensity (F : Barrier) (i : ModeIndex) (rate z : ℝ) : ℝ :=
  Γ F i.type i.degree z / (Real.exp (2 * rate * z) - 1)

theorem nThermal_eq_thermalOccupationDensity (d : Mesh) (F : Barrier) (x : ℝ)
    (i : ModeIndex) (j : ℕ) :
    nThermal d F x i j =
      thermalOccupationDensity F i d.rate (x * (((j : ℝ) + 1) * d.δ)) := by
  simp only [nThermal, thermalOccupationDensity, mul_assoc]

theorem thermalOccupationDensity_matched (F : Barrier) (i : ModeIndex) (z : ℝ) :
    thermalOccupationDensity F i (4 * Real.pi) z = occupation F i z := by
  unfold thermalOccupationDensity occupation thermal
  rw [show 2 * (4 * Real.pi) * z = 8 * Real.pi * z by ring, div_eq_mul_inv]

private theorem thermalOccupationDensity_pos (F : Barrier) (i : ModeIndex) {rate z : ℝ}
    (hrate : 0 < rate) (hz : 0 < z) : 0 < thermalOccupationDensity F i rate z :=
  div_pos (QG.Scalar.Barriers.transmission_bounds F i.high hz).1
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))

private theorem thermalOccupationDensity_joint_continuousOn (F : Barrier) (i : ModeIndex)
    {r₀ x₀ x₁ a b : ℝ} (hr₀ : 0 < r₀) (hx₀ : 0 < x₀) (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => thermalOccupationDensity F i p.1 (p.2.1 * p.2.2))
      (Icc (r₀ / 2) (2 * r₀) ×ˢ (Icc x₀ x₁ ×ˢ Icc (a / 2) b)) := by
  let S := Icc (r₀ / 2) (2 * r₀) ×ˢ (Icc x₀ x₁ ×ˢ Icc (a / 2) b)
  have hz (p : ℝ × ℝ × ℝ) (hp : p ∈ S) : 0 < p.2.1 * p.2.2 :=
    mul_pos (hx₀.trans_le hp.2.1.1) ((half_pos ha).trans_le hp.2.2.1)
  have hnum : ContinuousOn (fun p : ℝ × ℝ × ℝ => Γ F i.type i.degree (p.2.1 * p.2.2)) S :=
    (QG.Scalar.Barriers.gamma_smooth F i.high 0).continuousOn.comp (by fun_prop) hz
  unfold thermalOccupationDensity
  refine hnum.div (by fun_prop) fun p hp => ?_
  have hr : 0 < p.1 := (half_pos hr₀).trans_le hp.1.1
  exact (sub_pos.mpr (Real.one_lt_exp_iff.mpr
    (show 0 < 2 * p.1 * (p.2.1 * p.2.2) by positivity [hz p hp]))).ne'

/-- A period-normalized finite line list on the actual frequency grid. -/
def thermalFrequencyBand (d : Mesh) (F : Barrier) (L : Finset ModeIndex)
    (a b : ℝ) (weight : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ i ∈ L, ∑ j ∈ frequencyBandIndices d.δ a b,
    weight (((j : ℝ) + 1) * d.δ) (nThermal d F x i j)) / τ₀ d

/-- Uniform compact-band convergence for a continuous function of frequency and
occupation, summed over any fixed finite multiplet list. -/
theorem thermalFrequencyBand_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    (d : ι → Mesh) (F : Barrier) (L : Finset ModeIndex) (weight : ℝ → ℝ → ℝ) {x₀ x₁ a b : ℝ}
    (hx₀ : 0 < x₀) (ha : 0 < a) (hab : a ≤ b)
    (hδ : Tendsto (fun n => (d n).δ) l (𝓝 0))
    (hrate : Tendsto (fun n => (d n).rate) l (𝓝 (4 * Real.pi)))
    (hspeed : Tendsto (fun n => (d n).v) l (𝓝 1))
    (hweight : ContinuousOn (fun p : ℝ × ℝ => weight p.1 p.2) (Ioi 0 ×ˢ Ioi 0)) :
    TendstoUniformlyOn (fun n x => thermalFrequencyBand (d n) F L a b weight x)
      (fun x => (∫ k in a..b, ∑ i ∈ L, weight k (occupation F i (x * k))) / (2 * Real.pi))
      l (Icc x₀ x₁) := by
  let r₀ := 4 * Real.pi
  let S := Icc (r₀ / 2) (2 * r₀) ×ˢ (Icc x₀ x₁ ×ˢ Icc (a / 2) b)
  let q (p : ℝ × ℝ × ℝ) := ∑ i ∈ L,
    weight p.2.2 (thermalOccupationDensity F i p.1 (p.2.1 * p.2.2))
  have hr₀ : 0 < r₀ := mul_pos (by norm_num) Real.pi_pos
  have hq : ContinuousOn q S := by
    refine continuousOn_finsetSum L fun i _ => ?_
    have hdens : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
        thermalOccupationDensity F i p.1 (p.2.1 * p.2.2)) S :=
      thermalOccupationDensity_joint_continuousOn F i hr₀ hx₀ ha
    refine hweight.comp ((by fun_prop : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.2) S).prodMk hdens)
      fun p hp => ?_
    have hposK : 0 < p.2.2 := (half_pos ha).trans_le hp.2.2.1
    exact ⟨hposK, thermalOccupationDensity_pos F i ((half_pos hr₀).trans_le hp.1.1)
      (mul_pos (hx₀.trans_le hp.2.1.1) hposK)⟩
  have h := frequencyBand_tendstoUniformlyOn d hr₀ ha hab hδ hrate hspeed hq
  refine (h.congr (Eventually.of_forall ?_)).congr_right ?_
  · intro n x _
    simp only [thermalFrequencyBand, q, nThermal_eq_thermalOccupationDensity]
    rw [Finset.sum_comm]
  · intro x _
    simp only [q, r₀, thermalOccupationDensity_matched]

/-- The contribution of a compact frequency band to the numerical drift
converges to the corresponding finite continuum contribution. -/
theorem thermalDriftBand_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    (d : ι → Mesh) (F : Barrier) (L : Finset ModeIndex) {x₀ x₁ a b : ℝ}
    (hx₀ : 0 < x₀) (ha : 0 < a) (hab : a ≤ b)
    (hδ : Tendsto (fun n => (d n).δ) l (𝓝 0))
    (hrate : Tendsto (fun n => (d n).rate) l (𝓝 (4 * Real.pi)))
    (hspeed : Tendsto (fun n => (d n).v) l (𝓝 1)) :
    TendstoUniformlyOn (fun n x => thermalFrequencyBand (d n) F L a b (· * ·) x)
      (fun x => (∫ k in a..b, ∑ i ∈ L, k * occupation F i (x * k)) / (2 * Real.pi))
      l (Icc x₀ x₁) :=
  thermalFrequencyBand_tendstoUniformlyOn d F L (· * ·) hx₀ ha hab hδ hrate hspeed (by fun_prop)

private theorem boson_continuousOn_positive : ContinuousOn boson (Ioi (0 : ℝ)) := by
  have h := (continuous_const.add continuous_id : Continuous (fun x : ℝ => 1 + x)).continuousOn
    (s := Ioi (0 : ℝ))
  have hp := h.log (fun x hx => (add_pos zero_lt_one (show 0 < x from hx)).ne')
  have hh := continuousOn_id.log (s := Ioi (0 : ℝ)) (fun x hx => (show 0 < x from hx).ne')
  exact (h.mul hp).sub (continuousOn_id.mul hh)

/-- The contribution of a compact frequency band to the numerical entropy
production converges uniformly to the finite continuum contribution. -/
theorem thermalEntropyBand_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    (d : ι → Mesh) (F : Barrier) (L : Finset ModeIndex) {x₀ x₁ a b : ℝ}
    (hx₀ : 0 < x₀) (ha : 0 < a) (hab : a ≤ b)
    (hδ : Tendsto (fun n => (d n).δ) l (𝓝 0))
    (hrate : Tendsto (fun n => (d n).rate) l (𝓝 (4 * Real.pi)))
    (hspeed : Tendsto (fun n => (d n).v) l (𝓝 1)) :
    TendstoUniformlyOn (fun n x => thermalFrequencyBand (d n) F L a b (fun _ => boson) x)
      (fun x => (∫ k in a..b, ∑ i ∈ L, boson (occupation F i (x * k))) / (2 * Real.pi))
      l (Icc x₀ x₁) :=
  thermalFrequencyBand_tendstoUniformlyOn d F L (fun _ => boson) hx₀ ha hab hδ hrate hspeed
    (boson_continuousOn_positive.comp continuous_snd.continuousOn fun _ h => h.2)

/-- For a fixed finite multiplet list the drift band has the exact
`x⁻²` Jacobian after the change `z = x*k`. -/
theorem thermalDriftBand_change_variables (F : Barrier) (L : Finset ModeIndex) {x a b : ℝ}
    (hx : 0 < x) :
    (∫ k in a..b, ∑ i ∈ L, k * occupation F i (x * k)) / (2 * Real.pi) =
      (∫ z in x * a..x * b, ∑ i ∈ L, z * occupation F i z) / (2 * Real.pi * x ^ 2) := by
  let g (z : ℝ) := ∑ i ∈ L, z * occupation F i z
  have h (k : ℝ) : (∑ i ∈ L, k * occupation F i (x * k)) = x⁻¹ * g (x * k) := by
    simp only [g, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left g hx.ne', smul_eq_mul]
  simp only [g, div_eq_mul_inv, pow_two, mul_inv_rev]
  ring

/-- The corresponding entropy band has the exact `x⁻¹` Jacobian. -/
theorem thermalEntropyBand_change_variables (F : Barrier) (L : Finset ModeIndex) {x a b : ℝ}
    (hx : 0 < x) :
    (∫ k in a..b, ∑ i ∈ L, boson (occupation F i (x * k))) / (2 * Real.pi) =
      (∫ z in x * a..x * b, ∑ i ∈ L, boson (occupation F i z)) / (2 * Real.pi * x) := by
  let g (z : ℝ) := ∑ i ∈ L, boson (occupation F i z)
  change (∫ k in a..b, g (x * k)) / (2 * Real.pi) = (∫ z in x * a..x * b, g z) / _
  rw [intervalIntegral.integral_comp_mul_left g hx.ne', smul_eq_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end QG.Scalar.Records
