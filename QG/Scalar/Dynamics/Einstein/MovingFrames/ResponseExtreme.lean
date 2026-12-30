import QG.Canonical.RadialDelay
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleClockLoss
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadExtreme

/-! Summation beyond the extreme dyadic radius of the response window. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering QG.Spectral Radiation
open Scattering.RadialRegistration (base)
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem response_extreme_tail (W : Canonical.RadialDelay.Windows) {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, 1 ≤ W.stage (L n) ∧ ∀ (d : ℕ) (I : Finset ℕ),
      (∀ i ∈ I, L n ^ (W.stage (L n)) < r (d+i)) →
        (∑ i ∈ I, L n^7 * r (d+i)^(-3/8 : ℝ)) ≤ L n^(-p-1 : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((p+5)/4)
  have hk₀ : 0 < k := by exact_mod_cast (show 0 < (k : ℝ) by linarith)
  have hPow := (tendsto_pow_atTop (Nat.ne_of_gt hk₀) :
    Tendsto (fun l : ℝ => l^k) atTop atTop).comp hL
  filter_upwards [hL.eventually_ge_atTop 1, (W.unbounded.comp hL).eventually_ge_atTop (32*k),
    hPow.eventually broad_low_tail] with n hn hStage hTail
  refine ⟨(show 1 ≤ 32*k by omega).trans hStage, fun d I hI => ?_⟩
  have hCut (i : ℕ) (hi : i ∈ I) : (L n ^ k)^32 < r (d+i) := by
    rw [← pow_mul, mul_comm k 32]
    exact (pow_le_pow_right₀ hn hStage).trans_lt (hI i hi)
  calc
    _ ≤ ∑ i ∈ I, (L n ^ k)^7 * r (d+i)^(-3/8 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (zero_le_one.trans hn) (le_self_pow₀ hn hk₀.ne') 7)
        (by unfold r; positivity)
    _ ≤ (L n ^ k)^(-4 : ℝ) := hTail d I hCut
    _ = L n ^ ((k : ℝ) * (-4)) := by
      rw [← Real.rpow_natCast (L n) k, ← Real.rpow_mul (zero_le_one.trans hn)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by linarith)

/-- The contribution from dyadic radii beyond the stage-dependent threshold
decays faster than every fixed inverse power of the large scale. -/
theorem response_extreme {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) (W : Canonical.RadialDelay.Windows)
    {s : ResponseScale} {y : ℕ → Amp}
    {v : ℕ → movingEnergyCore (completedSectors.fock c.hbar).energy}
    (hy : BroadLabels c s.L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (s.L n) (toAmp c (y n)))
    (h : ScaleColumn (base c).F.energy s 1 (fun n => (v n).1)) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ (hl : 1 ≤ s.L n) (hf : Amplitude (toAmp c (y n)))
        (keep : ℕ → Prop) [DecidablePred keep],
      (∀ i, keep i → s.L n ^ (W.stage (s.L n)) < r (w.d+i)) →
      ∀ T : ℕ → Module.End ℂ (movingEnergyCore (completedSectors.fock c.hbar).energy),
        (∀ i, keep i → BroadLowRow C w i hl hf (T i)) →
          ‖∑' i, if keep i then (T i (v n)).1 else 0‖ ≤ s.L n ^ (-p) := by
  have hHalf : (0 : ℝ) < 1/2 := by norm_num
  have hGrow := ((tendsto_rpow_atTop hHalf).comp s.large).eventually_ge_atTop (24 : ℝ)
  filter_upwards [s.large.eventually (broad_low_graph C w 0), response_extreme_tail W s.large hp,
    h.unit_bound 3 hHalf, hGrow, hy.smooth, hw, s.range]
    with n graph tail scaled grow smooth infrared hR
  intro hl hf keep _inst hKeep T hT
  have hl₀ := zero_lt_one.trans_le hl
  let g := ‖movingCorePower (completedSectors.fock c.hbar).energy 3
    (broadCoreScale c hR.1 (v n))‖
  have hMoment : (completedSectors.fock c.hbar).energy.graphBound 3 (v n).1
      (2 * s.L n ^ (1/2 : ℝ) * (s.R n)^3) := by
    apply bound_enlarge scaled.2
    have hPos : 0 ≤ s.L n ^ (1/2 : ℝ) * (s.R n)^3 :=
      mul_nonneg (Real.rpow_nonneg hl₀.le _) (pow_nonneg (zero_le_one.trans hR.1) _)
    rw [mul_assoc]
    exact le_mul_of_one_le_left hPos (by norm_num)
  have hg : g ≤ s.L n := calc
    _ ≤ 24 * s.L n ^ (1/2 : ℝ) := by
      simpa only [show (3 * 2^3 : ℝ) = 24 by norm_num] using
        broad_core_scale c 3 hR.1 le_rfl (v n) scaled.1 hMoment
    _ ≤ s.L n ^ (1/2 : ℝ) * s.L n ^ (1/2 : ℝ) :=
      mul_le_mul_of_nonneg_right grow (Real.rpow_nonneg hl₀.le _)
    _ = _ := by rw [← Real.rpow_add hl₀, add_halves, Real.rpow_one]
  have hLStage : s.L n ≤ s.L n ^ (W.stage (s.L n)) :=
    le_self_pow₀ hl (Nat.ne_of_gt tail.1)
  let q (i : ℕ) := s.L n^7 * r (w.d+i)^(-3/8 : ℝ)
  have hTerm (i : ℕ) (hi : keep i) : ‖(T i (v n)).1‖ ≤ q i*g :=
    broad_graph_norm hR.1 (graph hl hR.1 hR.2 i (hLStage.trans (hKeep i hi).le)
      smooth.1 hf infrared (hT i hi)) (v n)
  let f (i : ℕ) : completedHilbert.E := if keep i then (T i (v n)).1 else 0
  have hDom (i : ℕ) : ‖f i‖ ≤ q i*g := by
    by_cases hi : keep i
    · simpa only [f, ite_eq_left hi] using hTerm i hi
    · simp only [f, ite_eq_right hi, norm_zero]
      exact mul_nonneg (mul_nonneg (pow_nonneg hl₀.le _) (Real.rpow_nonneg (by unfold r; positivity) _))
        (norm_nonneg _)
  have hMajor : Summable (fun i => q i*g) :=
    ((broad_extreme_total w.d).mul_left (s.L n^7)).mul_right g
  have hSum : Summable f := Summable.of_norm_bounded hMajor hDom
  change ‖∑' i, f i‖ ≤ _
  refine le_of_tendsto' hSum.hasSum.norm fun I => ?_
  have hFiltered : ∑ i ∈ I, f i = ∑ i ∈ I.filter keep, (T i (v n)).1 := by
    rw [Finset.sum_filter]
  change ‖∑ i ∈ I, f i‖ ≤ _
  rw [hFiltered]
  calc
    _ ≤ ∑ i ∈ I.filter keep, q i*g :=
      norm_sum_le_of_le _ (fun i hi => hTerm i (Finset.mem_filter.mp hi).2)
    _ = (∑ i ∈ I.filter keep, q i)*g := (Finset.sum_mul ..).symm
    _ ≤ s.L n^(-p-1 : ℝ)*g := mul_le_mul_of_nonneg_right
      (tail.2 w.d (I.filter keep) (fun i hi => hKeep i (Finset.mem_filter.mp hi).2)) (norm_nonneg _)
    _ ≤ s.L n^(-p-1 : ℝ)*s.L n :=
      mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hl₀.le _)
    _ = _ := by rw [← Real.rpow_add_one hl₀.ne', sub_add_cancel]

end QG.Scalar.Dynamics.Einstein
