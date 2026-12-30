import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateBoseIntegral
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateGroupedBinomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Fixed positive-frequency bins for Volume V, Lemma `sp:V:body`. The continuous energy
and entropy integrals supply the two strict margins before any choice of scale-dependent
Fock populations. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace QG.Scalar.Laboratory

private def grid (a b : ℝ) (N i : ℕ) : ℝ :=
  a + (b - a) / N * i

private theorem grid_monotone {a b : ℝ} (h : a ≤ b) (N : ℕ) :
    Monotone (grid a b N) := by
  intro i j hij
  have hi : (i : ℝ) ≤ j := by exact_mod_cast hij
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left hi
      (div_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg N))) _

private theorem grid_width (a b : ℝ) (N i : ℕ) :
    grid a b N (i + 1) - grid a b N i = (b - a) / N := by
  unfold grid
  push_cast
  ring

private theorem grid_mem {a b : ℝ} {N i : ℕ} (hab : a ≤ b) (hN : 0 < N) (hi : i ≤ N) :
    grid a b N i ∈ Icc a b := by
  have h0 : grid a b N 0 = a := by simp [grid]
  have hlast : grid a b N N = b := by
    unfold grid
    rw [div_mul_cancel₀ _ (by exact_mod_cast hN.ne')]
    ring
  exact ⟨h0.ge.trans (grid_monotone hab N (Nat.zero_le i)),
    (grid_monotone hab N hi).trans hlast.le⟩

private theorem dist_le_width {a b x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : dist x y ≤ b - a := by
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private theorem weighted_grid_tendsto {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hw₀ : ∀ x ∈ Icc a b, 0 ≤ w x)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc a b))
    (t₁ t₂ : ∀ N : ℕ, Fin N → ℝ)
    (ht₁ : ∀ N (i : Fin N), t₁ N i ∈ Icc (grid a b N i) (grid a b N ((i : ℕ) + 1)))
    (ht₂ : ∀ N (i : Fin N), t₂ N i ∈ Icc (grid a b N i) (grid a b N ((i : ℕ) + 1))) :
    Tendsto (fun N => ∑ i : Fin N,
      (∫ x in grid a b N i..grid a b N (i + 1), w x) * F (t₁ N i, t₂ N i))
      atTop (𝓝 (∫ x in a..b, w x * F (x, x))) := by
  let W := ∫ x in a..b, w x
  let G : ℝ → ℝ := fun x => w x * F (x, x)
  have hG : ContinuousOn G (Icc a b) :=
    hw.mul (hF.comp (continuous_id.continuousOn.prodMk continuous_id.continuousOn)
      (fun _ hx => ⟨hx, hx⟩))
  have hW : 0 ≤ W := intervalIntegral.integral_nonneg hab.le hw₀
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  let η := ε / (2 * (W + 1))
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hsmall⟩ :=
    Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF) η hη
  have ht : Tendsto (fun N : ℕ => (b - a) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_lt_const hδ, eventually_ge_atTop (1 : ℕ)] with N hδN hN
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  let A (i : ℕ) := grid a b N i
  have hstep i : A i ≤ A (i + 1) := grid_monotone hab.le N (Nat.le_succ i)
  have hsubset (i : Fin N) : Icc (A i) (A (i + 1)) ⊆ Icc a b :=
    Icc_subset_Icc (grid_mem hab.le hNpos i.isLt.le).1 (grid_mem hab.le hNpos i.isLt).2
  have hsum (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) :
      (∑ i : Fin N, ∫ x in A i..A (i + 1), f x) = ∫ x in a..b, f x := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ∫ x in A i..A (i + 1), f x),
      intervalIntegral.sum_integral_adjacent_intervals]
    · have h0 : A 0 = a := by simp [A, grid]
      have hlast : A N = b := by
        dsimp [A, grid]
        rw [div_mul_cancel₀ _ (by exact_mod_cast hNpos.ne')]
        ring
      rw [h0, hlast]
    · intro k hk
      exact (hf.mono (by rw [uIcc_of_le (hstep k)]; exact hsubset ⟨k, hk⟩)).intervalIntegrable
  let sample (i : Fin N) := F (t₁ N i, t₂ N i)
  let mass (i : Fin N) := ∫ x in A i..A (i + 1), w x
  have hbin (i : Fin N) :
      (sample i - η) * mass i ≤ (∫ x in A i..A (i + 1), G x) ∧
      (∫ x in A i..A (i + 1), G x) ≤ (sample i + η) * mass i := by
    have hsub : uIcc (A i) (A (i + 1)) ⊆ Icc a b := by
      rw [uIcc_of_le (hstep i)]
      exact hsubset i
    have hwI := (hw.mono hsub).intervalIntegrable (μ := volume)
    have hGI := (hG.mono hsub).intervalIntegrable (μ := volume)
    have hlocal x (hx : x ∈ Icc (A i) (A (i + 1))) :
        |sample i - F (x, x)| < η := by
      have h₁ := dist_le_width (ht₁ N i) hx
      have h₂ := dist_le_width (ht₂ N i) hx
      have hdist : dist (t₁ N i, t₂ N i) (x, x) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        change dist (t₁ N i) x < δ ∧ dist (t₂ N i) x < δ
        rw [show A (i + 1) - A i = (b - a) / N from grid_width a b N i] at h₁ h₂
        exact ⟨h₁.trans_lt hδN, h₂.trans_lt hδN⟩
      exact (Real.dist_eq _ _) ▸ hsmall _ ⟨hsubset i (ht₁ N i), hsubset i (ht₂ N i)⟩
        _ ⟨hsubset i hx, hsubset i hx⟩ hdist
    constructor
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (hstep i) (hwI.const_mul _) hGI ?_
      intro x hx
      have hh := (abs_lt.mp (hlocal x hx)).2
      exact (mul_le_mul_of_nonneg_right (by linarith) (hw₀ x (hsubset i hx))).trans_eq (mul_comm _ _)
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (hstep i) hGI (hwI.const_mul _) ?_
      intro x hx
      have hh := (abs_lt.mp (hlocal x hx)).1
      rw [show G x = F (x, x) * w x from mul_comm _ _]
      exact mul_le_mul_of_nonneg_right (by linarith) (hw₀ x (hsubset i hx))
  have hlo := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hbin i).1)
  have hhi := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hbin i).2)
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hlo hhi
  rw [hsum G hG, show ∑ i, mass i = W from hsum w hw] at hlo hhi
  have hηW : η * W < ε := by
    dsimp [η]
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (show 0 < 2 * (W + 1) by linarith)).mpr (by nlinarith)
  rw [Real.dist_eq, abs_lt]
  change -ε < (∑ i, mass i * sample i) - (∫ x in a..b, G x) ∧
    (∑ i, mass i * sample i) - (∫ x in a..b, G x) < ε
  simp only [mul_comm (mass _) (sample _)]
  exact ⟨by linarith, by linarith⟩

private def positiveWindow (n : ℕ) : Set ℝ :=
  Ioc (1 / (n + 1 : ℝ)) (n + 1 : ℝ)

private theorem positiveWindow_mono : Monotone positiveWindow := by
  intro n m hnm x hx
  have hc : (n + 1 : ℝ) ≤ m + 1 := by exact_mod_cast Nat.succ_le_succ hnm
  exact ⟨(one_div_le_one_div_of_le (by positivity) hc).trans_lt hx.1, hx.2.trans hc⟩

private theorem positiveWindow_iUnion : (⋃ n, positiveWindow n) = Ioi 0 := by
  ext x
  constructor
  · intro hx
    rcases mem_iUnion.mp hx with ⟨n, hn⟩
    exact (by positivity : 0 < (1 / (n + 1 : ℝ))).trans hn.1
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_gt (max x x⁻¹)
    have hx₀ : 0 < x := hx
    have h₁ : x < (n + 1 : ℝ) := by linarith [le_max_left x x⁻¹]
    have h₂ : x⁻¹ < (n + 1 : ℝ) := by linarith [le_max_right x x⁻¹]
    refine mem_iUnion.mpr ⟨n, ?_, h₁.le⟩
    exact (div_lt_iff₀ (by positivity : 0 < (n + 1 : ℝ))).2 (by
      have hh := (div_lt_iff₀ hx₀).mp (show 1 / x < (n + 1 : ℝ) by simpa [one_div] using h₂)
      simpa only [mul_comm] using hh)

private theorem positiveWindow_tendsto {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun n : ℕ => ∫ x in (1 / (n + 1 : ℝ))..(n + 1 : ℝ), f x)
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), f x)) := by
  have h := tendsto_setIntegral_of_monotone (s := positiveWindow)
    (fun _ => measurableSet_Ioc) positiveWindow_mono (positiveWindow_iUnion.symm ▸ hf)
  rw [positiveWindow_iUnion] at h
  apply h.congr
  intro n
  have hle : 1 / (n + 1 : ℝ) ≤ n + 1 := by
    rw [div_le_iff₀ (by positivity : 0 < (n + 1 : ℝ))]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [intervalIntegral.integral_of_le hle]
  rfl

/-- The phase-volume density in one sign on a radial bin, with radial
weight (C x^2) and volume measured in units of (K^3). -/
def oneDateBinDensity (C lo hi : ℝ) : ℝ :=
  C * (hi ^ 3 - lo ^ 3) / 3

private theorem twoBinDensity_eq_integral (C lo hi : ℝ) :
    (∫ x in lo..hi, 2 * C * x ^ 2) = 2 * oneDateBinDensity C lo hi := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num [oneDateBinDensity]
  ring

/-- The fixed disjoint bins, an internal sample in each bin, and their three
strict budgets. The physical mode count in each sign uses one density. -/
structure OneDateFillingBinDesign
    (C : ℝ) (z g : ℝ → ℝ) (lower upper entropy : ℝ) where
  size : ℕ
  size_pos : 0 < size
  lo : Fin size → ℝ
  hi : Fin size → ℝ
  tag : Fin size → ℝ
  lo_pos : ∀ i, 0 < lo i
  tag_inside : ∀ i, lo i < tag i ∧ tag i < hi i
  ordered : ∀ i j, i < j → hi i ≤ lo j
  lower_energy : lower < ∑ i, 2 * oneDateBinDensity C (lo i) (hi i) * lo i * z (tag i)
  upper_energy : (∑ i, 2 * oneDateBinDensity C (lo i) (hi i) * hi i * z (tag i)) < upper
  lower_entropy : entropy < ∑ i, 2 * oneDateBinDensity C (lo i) (hi i) * g (z (tag i))

/-- The radial integrals at a fixed temperature with strict energy and
entropy margins admit a common finite partition of positive frequencies.
The bin width is fixed before the large phase-space scale is taken. -/
theorem oneDate_fillingBins_of_integral_margins {C lower upper entropy : ℝ} {z g : ℝ → ℝ}
    (hC : 0 ≤ C) (hz : ContinuousOn z (Ioi 0)) (hg : Continuous g)
    (hE : IntegrableOn (fun x => (2 * C * x ^ 2) * (x * z x)) (Ioi 0))
    (hH : IntegrableOn (fun x => (2 * C * x ^ 2) * g (z x)) (Ioi 0))
    (hlo : lower < ∫ x in Ioi (0 : ℝ), (2 * C * x ^ 2) * (x * z x))
    (hhi : (∫ x in Ioi (0 : ℝ), (2 * C * x ^ 2) * (x * z x)) < upper)
    (hh : entropy < ∫ x in Ioi (0 : ℝ), (2 * C * x ^ 2) * g (z x)) :
    Nonempty (OneDateFillingBinDesign C z g lower upper entropy) := by
  classical
  obtain ⟨n, hn, hEl, hEh, hHl⟩ := (eventually_ge_atTop (1 : ℕ)).and
    (((positiveWindow_tendsto hE).eventually_const_lt hlo).and
      (((positiveWindow_tendsto hE).eventually_lt_const hhi).and
        ((positiveWindow_tendsto hH).eventually_const_lt hh))) |>.exists
  let a : ℝ := 1 / (n + 1 : ℝ)
  let b : ℝ := n + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hb₀ : (2 : ℝ) ≤ b := by
    dsimp [b]
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hab : a < b := by
    dsimp [a]
    exact (div_lt_iff₀ (show 0 < (n + 1 : ℝ) by positivity)).mpr
      (by change 1 < b * b; nlinarith)
  let w (x : ℝ) := 2 * C * x ^ 2
  have hw : ContinuousOn w (Icc a b) := by fun_prop
  have hw₀ (x : ℝ) (_ : x ∈ Icc a b) : 0 ≤ w x := by dsimp [w]; positivity
  let F (p : ℝ × ℝ) := p.1 * z p.2
  let H (p : ℝ × ℝ) := g (z p.2)
  have hproj : MapsTo Prod.snd (Icc a b ×ˢ Icc a b) (Ioi 0) := fun _ hp => ha.trans_le hp.2.1
  have hz' : ContinuousOn (fun p : ℝ × ℝ => z p.2) (Icc a b ×ˢ Icc a b) :=
    hz.comp continuousOn_snd hproj
  have hF : ContinuousOn F (Icc a b ×ˢ Icc a b) := continuousOn_fst.mul hz'
  have hH' : ContinuousOn H (Icc a b ×ˢ Icc a b) :=
    hg.continuousOn.comp' hz' (fun _ _ => mem_univ _)
  let left (N : ℕ) (i : Fin N) := grid a b N i
  let right (N : ℕ) (i : Fin N) := grid a b N ((i : ℕ) + 1)
  let mid (N : ℕ) (i : Fin N) := (left N i + right N i) / 2
  have horder N i : left N i ≤ right N i := grid_monotone hab.le N (Nat.le_succ i.val)
  have hleft N i : left N i ∈ Icc (left N i) (right N i) := ⟨le_rfl, horder N i⟩
  have hright N i : right N i ∈ Icc (left N i) (right N i) := ⟨horder N i, le_rfl⟩
  have hmid N i : mid N i ∈ Icc (left N i) (right N i) := by
    dsimp [mid]
    constructor <;> linarith [horder N i]
  have hleftLim := weighted_grid_tendsto hab hw hw₀ hF left mid hleft hmid
  have hrightLim := weighted_grid_tendsto hab hw hw₀ hF right mid hright hmid
  have hentropyLim := weighted_grid_tendsto hab hw hw₀ hH' mid mid hmid hmid
  obtain ⟨N, hN, hL, hU, hHbin⟩ := (eventually_ge_atTop (1 : ℕ)).and
    (((hleftLim.eventually_const_lt hEl).and
      ((hrightLim.eventually_lt_const hEh).and (hentropyLim.eventually_const_lt hHl)))) |>.exists
  have hN' : 0 < N := zero_lt_one.trans_le hN
  refine ⟨⟨N, hN', left N, right N, mid N, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    exact ha.trans_le (grid_mem hab.le hN' i.isLt.le).1
  · intro i
    have hwidth := grid_width a b N i.val
    have hp : 0 < (b - a) / N := div_pos (sub_pos.mpr hab) (by exact_mod_cast hN')
    change left N i < mid N i ∧ mid N i < right N i
    have hstrict : left N i < right N i := by
      change grid a b N i.val < grid a b N (i.val + 1)
      linarith
    dsimp [mid]
    constructor <;> linarith
  · intro i j hij
    exact grid_monotone hab.le N (Nat.succ_le_of_lt hij)
  · simp only [F, w, twoBinDensity_eq_integral] at hL
    simpa only [mul_assoc] using hL
  · simp only [F, w, twoBinDensity_eq_integral] at hU
    simpa only [mul_assoc] using hU
  · simpa only [H, w, twoBinDensity_eq_integral] using hHbin

/-- The Bose mean at a fixed positive inverse temperature. -/
def oneDateBosePopulation (β x : ℝ) : ℝ := 1 / (Real.exp (β * x) - 1)

private theorem oneDateBosePopulation_continuousOn {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (oneDateBosePopulation β) (Ioi 0) := by
  refine continuousOn_const.div (by fun_prop) ?_
  intro x hx
  exact (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ hx))).ne'

/-- The grouped-count entropy is homogeneous in the retained mode density. -/
theorem oneDate_binEntropy_density {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) :
    oneDateBinEntropy a (a * z) = a * oneDateBinEntropy 1 z := by
  rcases hz.eq_or_lt with hz | hz
  · simp [← hz, oneDateBinEntropy]
  unfold oneDateBinEntropy
  rw [show a + a * z = a * (1 + z) by ring,
    Real.log_mul ha.ne' (by linarith), Real.log_mul ha.ne' hz.ne']
  simp only [Real.log_one, mul_zero, sub_zero]
  ring

private theorem bose_entropy_formula {t : ℝ} (ht : 0 < t) :
    oneDateBinEntropy 1 (oneDateBosePopulation 1 t) =
      t * oneDateBosePopulation 1 t - Real.log (1 - Real.exp (-t)) := by
  let e := Real.exp t
  have he : 1 < e := Real.one_lt_exp_iff.mpr ht
  have hpos : 0 < e - 1 := sub_pos.mpr he
  have hzero : e ≠ 0 := (Real.exp_pos t).ne'
  have het : Real.log e = t := Real.log_exp t
  have hsum : 1 + 1 / (e - 1) = e / (e - 1) := by field_simp; ring
  have hsub : 1 - e⁻¹ = (e - 1) / e := by field_simp
  have hLogSum : Real.log (1 + 1 / (e - 1)) = t - Real.log (e - 1) := by
    rw [hsum, Real.log_div hzero hpos.ne', het]
  have hLogInv : Real.log (1 / (e - 1)) = -Real.log (e - 1) := by
    rw [Real.log_div one_ne_zero hpos.ne', Real.log_one, zero_sub]
  have hLogSub : Real.log (1 - e⁻¹) = Real.log (e - 1) - t := by
    rw [hsub, Real.log_div hpos.ne' hzero, het]
  unfold oneDateBinEntropy oneDateBosePopulation
  rw [one_mul, Real.log_one, mul_zero, sub_zero, Real.exp_neg]
  change (1 + 1 / (e - 1)) * Real.log (1 + 1 / (e - 1)) -
      1 / (e - 1) * Real.log (1 / (e - 1)) =
    t * (1 / (e - 1)) - Real.log (1 - e⁻¹)
  rw [hLogSum, hLogInv, hLogSub]
  ring

private theorem bose_energy_integrable {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ => x ^ 3 / (Real.exp (β * x) - 1)) (Ioi 0) := by
  by_contra h
  have hzero := integral_undef h
  rw [oneDate_boseEnergyIntegral_scaled hβ] at hzero
  have hp : 0 < β⁻¹ ^ 4 * (Real.pi ^ 4 / 15) := by positivity
  exact hp.ne' hzero

private theorem bose_pressure_integrable {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ => x ^ 2 * -Real.log (1 - Real.exp (-(β * x)))) (Ioi 0) := by
  by_contra h
  have hzero := integral_undef h
  rw [oneDate_boseIntegral_scaled hβ] at hzero
  have hp : 0 < β⁻¹ ^ 3 * (Real.pi ^ 4 / 45) := by positivity
  exact hp.ne' hzero

private def boseEnergy (C β : ℝ) := (2 * C) * (β⁻¹ ^ 4 * (Real.pi ^ 4 / 15))
private def boseEntropy (C β : ℝ) := (2 * C) * (β⁻¹ ^ 3 * (Real.pi ^ 4 / 45)) * 4

private theorem bose_energy_normalized {β C : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ => (2 * C * x ^ 2) * (x * oneDateBosePopulation β x)) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), (2 * C * x ^ 2) * (x * oneDateBosePopulation β x)) =
        boseEnergy C β := by
  have heq (x : ℝ) :
      (2 * C * x ^ 2) * (x * oneDateBosePopulation β x) =
        (2 * C) * (x ^ 3 / (Real.exp (β * x) - 1)) := by
    rw [oneDateBosePopulation, div_eq_mul_inv, one_mul, div_eq_mul_inv]
    ring
  simp_rw [heq]
  exact ⟨(bose_energy_integrable hβ).const_mul _, by
    rw [integral_const_mul, oneDate_boseEnergyIntegral_scaled hβ]; rfl⟩

private theorem bose_entropy_normalized {β C : ℝ} (hβ : 0 < β) :
    IntegrableOn
        (fun x : ℝ => (2 * C * x ^ 2) * oneDateBinEntropy 1 (oneDateBosePopulation β x)) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), (2 * C * x ^ 2) * oneDateBinEntropy 1 (oneDateBosePopulation β x)) =
        boseEntropy C β := by
  let e (x : ℝ) := x ^ 3 / (Real.exp (β * x) - 1)
  let p (x : ℝ) := x ^ 2 * -Real.log (1 - Real.exp (-(β * x)))
  have heq x (hx : x ∈ Ioi 0) :
      (2 * C * x ^ 2) * oneDateBinEntropy 1 (oneDateBosePopulation β x) =
        (2 * C * β) * e x + (2 * C) * p x := by
    have h := bose_entropy_formula (mul_pos hβ hx)
    rw [show oneDateBosePopulation 1 (β * x) = oneDateBosePopulation β x by
      simp only [oneDateBosePopulation, one_mul]] at h
    rw [h]
    dsimp [e, p, oneDateBosePopulation]
    simp only [div_eq_mul_inv, one_mul]
    ring
  have hE : IntegrableOn (fun x => (2 * C * β) * e x) (Ioi 0) :=
    (bose_energy_integrable hβ).const_mul _
  have hP : IntegrableOn (fun x => (2 * C) * p x) (Ioi 0) :=
    (bose_pressure_integrable hβ).const_mul _
  refine ⟨(hE.add hP).congr_fun (fun x hx => (heq x hx).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_add hE hP,
    integral_const_mul, integral_const_mul]
  dsimp [e, p, boseEntropy]
  rw [oneDate_boseEnergyIntegral_scaled hβ, oneDate_boseIntegral_scaled hβ]
  have hs : β * β⁻¹ ^ 4 = β⁻¹ ^ 3 := by field_simp
  linear_combination (2 * C * (Real.pi ^ 4 / 15)) * hs

private theorem boseEntropy_eq_energy {β : ℝ} (C : ℝ) (hβ : 0 < β) :
    boseEntropy C β = (4 * β / 3) * boseEnergy C β := by
  unfold boseEntropy boseEnergy
  rw [show β⁻¹ ^ 3 = β * β⁻¹ ^ 4 by field_simp]
  ring

/-- The finite filling bins can be chosen at a fixed inverse temperature
strictly above the energy-normalizing inverse temperature and within any
positive specified distance of it. Both sign families use these same bins. -/
theorem oneDate_fillingBins_colder {C β₀ lower entropy ε : ℝ}
    (hC : 0 < C) (hβ₀ : 0 < β₀) (hε : 0 < ε)
    (hnorm : 2 * C * (β₀⁻¹ ^ 4 * (Real.pi ^ 4 / 15)) = 1)
    (hlo : lower < 1) (hh : entropy < 4 * β₀ / 3) :
    ∃ β, β₀ < β ∧ β < β₀ + ε ∧
      Nonempty (OneDateFillingBinDesign C (oneDateBosePopulation β) (oneDateBinEntropy 1)
        lower 1 entropy) := by
  have hEnergy₀ : boseEnergy C β₀ = 1 := hnorm
  have hEntropy₀ : boseEntropy C β₀ = 4 * β₀ / 3 := by
    rw [boseEntropy_eq_energy C hβ₀, hEnergy₀, mul_one]
  have hCE : ContinuousAt (boseEnergy C) β₀ := by
    unfold boseEnergy
    fun_prop (disch := exact hβ₀.ne')
  have hCH : ContinuousAt (boseEntropy C) β₀ := by
    unfold boseEntropy
    fun_prop (disch := exact hβ₀.ne')
  have hL := hCE.tendsto.eventually_const_lt (hEnergy₀.symm ▸ hlo)
  have hH := hCH.tendsto.eventually_const_lt (hEntropy₀.symm ▸ hh)
  have hnear := eventually_lt_nhds (show β₀ < β₀ + ε by linarith)
  let f := nhdsWithin β₀ (Ioi β₀)
  have hmem : ∀ᶠ x in f, x ∈ Ioi β₀ := self_mem_nhdsWithin
  have hne : NeBot f := by
    dsimp [f]
    exact nhdsWithin_Ioi_neBot (le_refl β₀)
  let := hne
  obtain ⟨β, hlt, hnearβ, hlower, hentropy⟩ :=
    (hmem.and ((hnear.and (hL.and hH)).filter_mono nhdsWithin_le_nhds)).exists
  have hβ : 0 < β := hβ₀.trans hlt
  have hupper : boseEnergy C β < 1 := by
    rw [← hEnergy₀]
    have hinv : β⁻¹ < β₀⁻¹ := (inv_lt_inv₀ hβ hβ₀).mpr hlt
    exact mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hinv (inv_nonneg.mpr hβ.le) (by norm_num))
        (by positivity)) (by positivity)
  refine ⟨β, hlt, hnearβ, oneDate_fillingBins_of_integral_margins hC.le
    (oneDateBosePopulation_continuousOn hβ) ?_
    (bose_energy_normalized hβ).1 (bose_entropy_normalized hβ).1 ?_ ?_ ?_⟩
  · unfold oneDateBinEntropy
    exact (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).sub
      continuous_const |>.sub Real.continuous_mul_log
  · rwa [(bose_energy_normalized hβ).2]
  · rwa [(bose_energy_normalized hβ).2]
  · rwa [(bose_entropy_normalized hβ).2]

end QG.Scalar.Laboratory
