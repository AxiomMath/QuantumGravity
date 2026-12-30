import QG.Scalar.Measurements.Stations.Pulses.StationPrefixBound
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

/-! Joined synthesis and skew bounds from finite columnwise errors. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Boson QG.Canonical.StationFlags
open QG.Scalar.Fields (line_valid)
open private stationPairSum from QG.Scalar.Measurements.Stations.Pulses.StationQuadratureProjection
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private prefixAbsSum_sq from QG.Scalar.Measurements.Stations.Pulses.StationPrefixBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {Row ι : Type} {I : Row → Finset ι}

def stationPrefixPerturbedNorm (I : Row → Finset ι) (s : Finset Row) (R ε : ℝ) : ℝ :=
  R + ε * Real.sqrt (stationPrefixAxisCount I s)

def stationPrefixPerturbedSkew (R ε : ℝ) : ℝ :=
  2 * ε * (2 * R + ε)

theorem StationPrefixSynthesisBound.group {g : (i : Row) → AxisIndex ↥(I i) → Amp}
    {s : Finset Row} {R : ℝ} (h : StationPrefixSynthesisBound g s R)
    {i : Row} (hi : i ∈ s) : stationSynthesisBound (g i) R := by
  intro a
  have hs := h.mono (Finset.singleton_subset_iff.mpr hi)
  let u (r : Row) : AxisIndex ↥(I r) → ℝ := Function.update (β := fun r => AxisIndex ↥(I r) → ℝ) (fun _ _ => 0) i a r
  simpa [stationPrefixSynthesis, stationPrefixCoordinateNorm, u] using hs u

private theorem prefixNorm_add {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) :
    normAmp (a + b) ≤ normAmp a + normAmp b := by
  rw [← ampLp_norm (amplitude_add ha hb), ampLp_add ha hb, ← ampLp_norm ha, ← ampLp_norm hb]
  exact norm_add_le _ _

private theorem prefixNorm_sum {α : Type} (s : Finset α) (f : α → Amp)
    (hf : ∀ i ∈ s, Amplitude (f i)) : normAmp (∑ i ∈ s, f i) ≤ ∑ i ∈ s, normAmp (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self ..)
    have hfs : ∀ j ∈ s, Amplitude (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hv : Amplitude (∑ j ∈ s, f j) :=
      (stationPairSum s f hfs zero_amplitude).1
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (prefixNorm_add hfi hv).trans (add_le_add_right (ih hfs) _)

theorem StationPrefixSynthesisBound.perturb
    {g g₀ : (i : Row) → AxisIndex ↥(I i) → Amp} {s : Finset Row} {R ε : ℝ}
    (h₀ : StationPrefixSynthesisBound g₀ s R)
    (hg : ∀ i j, Amplitude (g i j)) (hg₀ : ∀ i j, Amplitude (g₀ i j))
    (hε : 0 ≤ ε) (herr : ∀ i ∈ s, ∀ j, normAmp (g i j - g₀ i j) ≤ ε) :
    StationPrefixSynthesisBound g s (stationPrefixPerturbedNorm I s R ε) := by
  intro a
  let d (i : Row) (j : AxisIndex ↥(I i)) := g i j - g₀ i j
  have hd (i : Row) (j : AxisIndex ↥(I i)) : Amplitude (d i j) :=
    amplitude_sub (hg i j) (hg₀ i j)
  have he : stationPrefixSynthesis g s a =
      stationPrefixSynthesis g₀ s a + stationPrefixSynthesis d s a := by
    unfold stationPrefixSynthesis
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [d]
    rw [← smul_add]
    congr 1
    abel
  have hcount : (∑ i ∈ s, ∑ j, |a i j|) ≤
      Real.sqrt (stationPrefixAxisCount I s) * stationPrefixCoordinateNorm s a := by
    unfold stationPrefixCoordinateNorm
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (prefixAbsSum_sq s a))
  have hdBound : normAmp (stationPrefixSynthesis d s a) ≤
      ε * (∑ i ∈ s, ∑ j, |a i j|) := by
    unfold stationPrefixSynthesis
    refine (prefixNorm_sum s _ (fun i _ => (stationAxis_sum _ (hd i) (a i)).1)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    refine (prefixNorm_sum Finset.univ _ (fun j _ => line_valid (hd i j) _)).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [normAmp_real_smul _ (hd i j), mul_comm ε]
    exact mul_le_mul_of_nonneg_left (herr i hi j) (abs_nonneg _)
  rw [he]
  exact ((prefixNorm_add (stationPrefixSynthesis_valid hg₀ s a)
    (stationPrefixSynthesis_valid hd s a)).trans
    (add_le_add (h₀ a) (hdBound.trans (mul_le_mul_of_nonneg_left hcount hε)))).trans_eq
    (by unfold stationPrefixPerturbedNorm; ring)

theorem stationSkew_le_of_column_errors {u v u₀ v₀ : Amp} {R ε : ℝ}
    (hu : Amplitude u) (hv : Amplitude v) (hu₀ : Amplitude u₀) (hv₀ : Amplitude v₀)
    (hR : 0 ≤ R) (hε : 0 ≤ ε) (hU : normAmp u₀ ≤ R) (hV : normAmp v₀ ≤ R)
    (heU : normAmp (u - u₀) ≤ ε) (heV : normAmp (v - v₀) ≤ ε)
    (hskew : (pairAmp u₀ v₀).im = 0) :
    |2 * (pairAmp u v).im| ≤ stationPrefixPerturbedSkew R ε := by
  have huu := amplitude_sub hu hu₀
  have hvv := amplitude_sub hv hv₀
  have hV' : normAmp v ≤ R + ε := by
    simpa only [sub_add_cancel, add_comm R] using
      ((prefixNorm_add hvv hv₀).trans (add_le_add heV hV))
  have hSplit : pairAmp u v = pairAmp (u - u₀) v + pairAmp u₀ (v - v₀) + pairAmp u₀ v₀ := by
    rw [add_assoc, ← pair_add_right hvv hv₀ hu₀, sub_add_cancel,
      ← pair_add_left huu hu₀ hv, sub_add_cancel]
  have hA : |(pairAmp (u-u₀) v).im| ≤ ε * (R + ε) :=
    ((Complex.abs_im_le_norm _).trans (pair_bound huu hv)).trans
      (mul_le_mul heU hV' (Real.sqrt_nonneg _) hε)
  have hB : |(pairAmp u₀ (v-v₀)).im| ≤ R * ε :=
    ((Complex.abs_im_le_norm _).trans (pair_bound hu₀ hvv)).trans
      (mul_le_mul hU heV (Real.sqrt_nonneg _) hR)
  rw [hSplit, Complex.add_im, Complex.add_im, hskew, add_zero, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hA hB))
    (by norm_num)).trans_eq (by unfold stationPrefixPerturbedSkew; ring)

end QG.Scalar.Measurements.Stations
