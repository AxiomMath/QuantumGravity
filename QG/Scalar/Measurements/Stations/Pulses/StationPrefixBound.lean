import QG.Scalar.Measurements.Stations.Pulses.StationPrefixBoundAlgebra

/-! Uniform bounds for a chronological prefix of station covariance updates. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Boson QG.Canonical.StationFlags

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {Row ι : Type} {I : Row → Finset ι}
private abbrev PrefixCoord (I : Row → Finset ι) := (i : Row) → AxisIndex ↥(I i) → ℝ

private theorem prefixAbs_dot_le (s : Finset Row) (a b : PrefixCoord I) :
    |∑ i ∈ s, ∑ j, a i j * b i j| ≤
      stationPrefixCoordinateNorm s a * stationPrefixCoordinateNorm s b := by
  unfold stationPrefixCoordinateNorm
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply Real.abs_le_sqrt
  simp_rw [Finset.sum_sigma']
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem prefixAbsSum_sq (s : Finset Row) (a : PrefixCoord I) :
    (∑ i ∈ s, ∑ j, |a i j|)^2 ≤
      (stationPrefixAxisCount I s : ℝ) * (∑ i ∈ s, ∑ j, (a i j)^2) := by
  let t := s.sigma (fun i => (Finset.univ : Finset (AxisIndex ↥(I i))))
  have h := Finset.sum_mul_sq_le_sq_mul_sq t (fun _ => (1:ℝ)) (fun q => |a q.1 q.2|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
  simpa only [t, Finset.card_sigma, Finset.card_univ, Nat.cast_sum,
    Finset.sum_sigma, stationPrefixAxisCount] using h

theorem StationPrefixSynthesisBound.mono {g : (i : Row) → AxisIndex ↥(I i) → Amp}
    {s t : Finset Row} {R : ℝ} (h : StationPrefixSynthesisBound g t R) (hst : s ⊆ t) :
    StationPrefixSynthesisBound g s R := by
  intro a
  let u : PrefixCoord I := fun i j => if i ∈ s then a i j else 0
  have hs : stationPrefixSynthesis g s a = stationPrefixSynthesis g t u := by
    unfold stationPrefixSynthesis
    refine (Finset.sum_congr rfl fun i hi => ?_).trans
      (Finset.sum_subset hst fun i _ hi => ?_)
    · simp [u, hi]
    · simp [u, hi]
  have hn : stationPrefixCoordinateNorm s a = stationPrefixCoordinateNorm t u := by
    unfold stationPrefixCoordinateNorm
    congr 1
    refine (Finset.sum_congr rfl fun i hi => ?_).trans
      (Finset.sum_subset hst fun i _ hi => ?_)
    · simp [u, hi]
    · simp [u, hi]
  rw [hs, hn]
  exact h u

theorem stationPrefixAxisCount_mono {s t : Finset Row} (h : s ⊆ t) :
    stationPrefixAxisCount I s ≤ stationPrefixAxisCount I t :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _

private theorem prefixNorm_of_small_defect (s : Finset Row) (a b : PrefixCoord I) {δ : ℝ}
    (hδ : 0 ≤ δ) (hsmall : δ * stationPrefixAxisCount I s ≤ 1/2)
    (hd : ∀ i ∈ s, ∀ j, |b i j - a i j| ≤ δ * ∑ q ∈ s, ∑ k, |b q k|) :
    stationPrefixCoordinateNorm s b ≤ 2 * stationPrefixCoordinateNorm s a := by
  let l₁ := ∑ i ∈ s, ∑ j, |b i j|
  let B := ∑ i ∈ s, ∑ j, (b i j)^2
  let A := stationPrefixCoordinateNorm s a
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have ht : (∑ i ∈ s, ∑ j, b i j * (b i j - a i j)) ≤ δ * l₁^2 := by
    calc
      _ ≤ ∑ i ∈ s, ∑ j, |b i j| * (δ * l₁) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j _ => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hd i hi j) (abs_nonneg _)
      _ = _ := by simp only [← Finset.sum_mul, l₁]; ring
  have hBt : B ≤ Real.sqrt B * A + δ * (stationPrefixAxisCount I s : ℝ) * B := by
    have hCS := (le_abs_self _).trans (prefixAbs_dot_le s b a)
    change (∑ i ∈ s, ∑ j, b i j * a i j) ≤ Real.sqrt B * A at hCS
    have h₁ := mul_le_mul_of_nonneg_left (prefixAbsSum_sq s b) hδ
    change δ * l₁^2 ≤ δ * ((stationPrefixAxisCount I s : ℝ) * B) at h₁
    have hsplit : B =
        (∑ i ∈ s, ∑ j, b i j * a i j) + (∑ i ∈ s, ∑ j, b i j * (b i j - a i j)) := by
      unfold B
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith only [hCS, ht, h₁, hsplit]
  change Real.sqrt B ≤ 2 * A
  obtain hz | hp := hB.eq_or_lt
  · rw [← hz, Real.sqrt_zero]
    positivity
  · apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hp)
    rw [Real.mul_self_sqrt hB]
    have he := mul_le_mul_of_nonneg_right hsmall hB
    linarith only [hBt, he]

variable [DecidableEq Row] in
theorem stationPrefixBackward_bound {g : (i : Row) → AxisIndex ↥(I i) → Amp}
    (hg : ∀ i j, Amplitude (g i j)) (l : List Row) (hl : l.Nodup)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hS : StationPrefixSynthesisBound g l.toFinset R)
    (hOff : ∀ i ∈ l, ∀ q ∈ l, i ≠ q → ∀ p j, |stationSkew (g i) (g q) p j| ≤ δ)
    (hsmall : δ * stationPrefixAxisCount I l.toFinset ≤ 1/2)
    {f : Amp} (hf : Amplitude f) :
    stationPrefixCoordinateNorm l.toFinset (stationPrefixBackward g l f) ≤ 4 * R * normAmp f :=
  ((prefixNorm_of_small_defect l.toFinset (fun i => stationReturnedCoeff (g i) f)
    (stationPrefixBackward g l f) hδ hsmall
    (fun i hi => stationPrefixBackward_defect hg l hl hδ hOff hf i (List.mem_toFinset.mp hi))).trans
    (mul_le_mul_of_nonneg_left (stationPrefixDirect_bound hg hR hS hf) (by norm_num))).trans_eq
    (by ring)

def stationPrefixBoundConstant (R K d : ℝ) : ℝ :=
  K * (1 + 4 * R^2)^2 + |d| * (4 * R)^2

variable [DecidableEq Row] in
theorem stationPrefixCovariance_fold_bound
    {g : (i : Row) → AxisIndex ↥(I i) → Amp}
    (hg : ∀ i j, Amplitude (g i j)) (l : List Row) (hl : l.Nodup)
    {R K δ d : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hS : StationPrefixSynthesisBound g l.toFinset R)
    (hOff : ∀ i ∈ l, ∀ q ∈ l, i ≠ q → ∀ p j, |stationSkew (g i) (g q) p j| ≤ δ)
    (hsmall : δ * stationPrefixAxisCount I l.toFinset ≤ 1/2)
    {C : Amp → Amp → ℝ} (hC : ∀ f h, Amplitude f → Amplitude h →
      |C f h| ≤ K * normAmp f * normAmp h)
    {f h : Amp} (hf : Amplitude f) (hh : Amplitude h) :
    |(l.foldl (fun D i => stationPrefixCovariance d (g i) D) C) f h| ≤
      stationPrefixBoundConstant R K d * normAmp f * normAmp h := by
  let b (u : Amp) := stationPrefixBackward g l u
  let r (u : Amp) := stationPrefixResidual g l u
  have hb (u : Amp) (hu : Amplitude u) : stationPrefixCoordinateNorm l.toFinset (b u) ≤
      4 * R * normAmp u := stationPrefixBackward_bound hg l hl hR hδ hS hOff hsmall hu
  have hr (u : Amp) (hu : Amplitude u) :
      Amplitude (r u) ∧ normAmp (r u) ≤ (1 + 4 * R^2) * normAmp u := by
    let v := stationPrefixSynthesis g l.toFinset (b u)
    have hv := stationPrefixSynthesis_valid hg l.toFinset (b u)
    have hsub := amplitude_sub hu hv
    change Amplitude (stationPrefixResidual g l u) ∧
      normAmp (stationPrefixResidual g l u) ≤ _
    rw [stationPrefixResidual_eq g l hl]
    change Amplitude (u - v) ∧ normAmp (u - v) ≤ _
    refine ⟨hsub, ?_⟩
    refine (show normAmp (u - v) ≤ normAmp u + normAmp v by
      rw [← ampLp_norm hsub, ampLp_sub hu hv, ← ampLp_norm hu, ← ampLp_norm hv]
      exact norm_sub_le _ _).trans ?_
    have hV := (hS (b u)).trans (mul_le_mul_of_nonneg_left (hb u hu) hR)
    change normAmp v ≤ R * (4 * R * normAmp u) at hV
    linarith only [hV]
  have hf₀ := Real.sqrt_nonneg (pairAmp f f).re
  have hh₀ := Real.sqrt_nonneg (pairAmp h h).re
  change 0 ≤ normAmp f at hf₀
  change 0 ≤ normAmp h at hh₀
  have hc := (hC _ _ (hr f hf).1 (hr h hh).1).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hr f hf).2 hK) (hr h hh).2
    (Real.sqrt_nonneg _) (by positivity))
  have hd := (prefixAbs_dot_le l.toFinset (b f) (b h)).trans
    (mul_le_mul (hb f hf) (hb h hh) (Real.sqrt_nonneg _) (by positivity))
  rw [stationPrefixCovariance_fold_eq d g l hl C f h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add hc (mul_le_mul_of_nonneg_left hd (abs_nonneg d))).trans_eq ?_
  unfold stationPrefixBoundConstant
  ring

end QG.Scalar.Measurements.Stations
