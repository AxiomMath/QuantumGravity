import QG.Scalar.Measurements.Survey.Estimation.PilotChordMomentGaussian
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Smooth extension and derivative bounds for the bump-weighted displaced
vacuum. -/

noncomputable section

open scoped Classical ContDiff Topology
open Filter Set

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson

set_option autoImplicit false

private theorem pilot_sqrt_extension {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ s : ℝ → ℝ, (∀ j : ℕ, ContDiff ℝ j s) ∧
      ∀ t ∈ Icc ε 1, s t = Real.sqrt t := by
  let B : ContDiffBump (1 : ℝ) :=
    ⟨1 - ε / 2, 1 - ε / 4, by linarith, by linarith⟩
  refine ⟨fun t => B t * Real.sqrt t, fun j => contDiff_iff_contDiffAt.mpr (fun t => ?_), ?_⟩
  · by_cases ht : t = 0
    · subst t
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)] with u hu
      change u < ε / 4 at hu
      have hB : B u = 0 := by
        apply B.zero_of_le_dist
        change 1 - ε / 4 ≤ dist u 1
        rw [Real.dist_eq, abs_of_nonpos (by linarith : u - 1 ≤ 0)]
        linarith
      rw [hB, zero_mul]
    · exact B.contDiffAt.mul (Real.contDiffAt_sqrt ht)
  · intro t ht
    have hB : B t = 1 := by
      apply B.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      change -(t - 1) ≤ 1 - ε / 2
      linarith [ht.1]
    change B t * Real.sqrt t = Real.sqrt t
    rw [hB, one_mul]

private theorem pilot_smooth_jet_bound (f : ℝ → ℝ) (j : ℕ) (hf : ContDiff ℝ j f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ j, ∀ t ∈ Icc (0 : ℝ) 2, ‖iteratedFDeriv ℝ i f t‖ ≤ C := by
  have h (i : Fin (j + 1)) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc (0 : ℝ) 2, ‖iteratedFDeriv ℝ i.val f t‖ ≤ C := by
    have hcont := (hf.continuous_iteratedFDeriv
      (show (i.val : ℕ∞ω) ≤ j by exact_mod_cast Nat.le_of_lt_succ i.isLt)).norm
    obtain ⟨t, _, ht⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2)) hcont.continuousOn
    exact ⟨_, norm_nonneg _, fun u hu => ht hu⟩
  choose C hC hC' using h
  refine ⟨1 + ∑ i, C i, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hC i), ?_⟩
  intro i hi t ht
  let k : Fin (j + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  exact (hC' k t ht).trans ((Finset.single_le_sum (fun i _ => hC i)
    (Finset.mem_univ k)).trans (le_add_of_nonneg_left zero_le_one))

variable {H : Hilbert}

/-- A fixed smooth bump supplies the uniform derivative constant for all
ordinary displaced vacuum profiles, all amplitudes and all grid sizes. -/
theorem pilot_displaced_profile (f : ℝ → ℝ) (hf : ∀ j : ℕ, ContDiff ℝ j f)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hleft : ∀ t ≤ ε, f t = 0) (hright : ∀ t ≥ 1, f t = 0) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (S : Sectors H) {d : Amp}, Amplitude d →
      ∀ {A : Spectrum H}, Stone A (fun t => S.displacement (t • d)) →
      ∀ P : ℕ, ContDiff ℝ j
        (fun t => f t • S.displacement (Real.sqrt ((P : ℝ) * t) • d) S.vac) ∧
      ∀ t ∈ Icc (0 : ℝ) 2,
        ‖iteratedDeriv j (fun t => f t • S.displacement (Real.sqrt ((P : ℝ) * t) • d) S.vac) t‖
          ≤ M * (1 + Real.sqrt P * normAmp d) ^ j := by
  obtain ⟨s, hs, hseq⟩ := pilot_sqrt_extension hε hε₁
  obtain ⟨D, hD, hDs⟩ := pilot_smooth_jet_bound s j (hs j)
  obtain ⟨C, hC, hCf⟩ := pilot_smooth_jet_bound f j (hf j)
  let K : ℝ := ∑ i : Fin (j + 1), pilotGaussianJet i.val
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  let G : ℝ := (j.factorial : ℝ) * K * D ^ j
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  let M : ℝ := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C * G
  refine ⟨M, Finset.sum_nonneg (fun _ _ => by positivity), ?_⟩
  intro S d hd A hstone P
  obtain ⟨hU, hUnorm⟩ := pilot_ordinary_vacuum_jet S hd hstone
  let r : ℝ := Real.sqrt P
  let q : ℝ := r * normAmp d
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hd₀ : 0 ≤ normAmp d := Real.sqrt_nonneg _
  have hq : 0 ≤ q := mul_nonneg hr hd₀
  let U : ℝ → H.E := fun t => S.displacement (t • d) S.vac
  let V : ℝ → H.E := fun t => U (r * t)
  have hV (i : ℕ) : ContDiff ℝ i V := (hU i).comp (contDiff_const.mul contDiff_id)
  have hW : ContDiff ℝ j (V ∘ s) := (hV j).comp (hs j)
  have hEq : (fun t => f t • S.displacement (Real.sqrt ((P : ℝ) * t) • d) S.vac) =
      fun t => f t • (V ∘ s) t := by
    funext t
    by_cases ht : t ∈ Icc ε 1
    · simp only [V, U, Function.comp_apply, hseq t ht, Real.sqrt_mul (Nat.cast_nonneg P), r]
    · have hz : f t = 0 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        exact ht.elim (fun h => hleft t h.le) (fun h => hright t h.le)
      simp only [hz, zero_smul]
  rw [hEq]
  refine ⟨(hf j).smul hW, fun t ht => ?_⟩
  have hOuter (i : ℕ) (hi : i ≤ j) (u : ℝ) :
      ‖iteratedFDeriv ℝ i V u‖ ≤ K * (1 + q) ^ j := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    change ‖iteratedDeriv i (fun t => U (r * t)) u‖ ≤ _
    rw [iteratedDeriv_comp_const_smul (hU i), norm_smul, norm_pow, Real.norm_of_nonneg hr,
      hUnorm i (r * u)]
    have hk : pilotGaussianJet i ≤ K :=
      Finset.single_le_sum (f := fun i : Fin (j + 1) => pilotGaussianJet i.val)
        (fun i _ => Real.sqrt_nonneg _) (Finset.mem_univ ⟨i, Nat.lt_succ_of_le hi⟩)
    calc
      _ = pilotGaussianJet i * q ^ i := by dsimp only [q]; rw [mul_pow]; ring
      _ ≤ K * (1 + q) ^ j :=
        mul_le_mul hk ((pow_le_pow_left₀ hq (le_add_of_nonneg_left zero_le_one) _).trans
          (pow_le_pow_right₀ (le_add_of_nonneg_right hq) hi)) (pow_nonneg hq _) hK
  have hComp (i : ℕ) (hi : i ≤ j) :
      ‖iteratedFDeriv ℝ i (V ∘ s) t‖ ≤ G * (1 + q) ^ j := by
    have hh := norm_iteratedFDeriv_comp_le (hV j) (hs j)
      (show (i : ℕ∞ω) ≤ j by exact_mod_cast hi) t
      (fun n hn => hOuter n (hn.trans hi) (s t))
      (fun n hn hn' => (hDs n (hn'.trans hi) t ht).trans (by
        simpa only [pow_one] using pow_le_pow_right₀ hD hn))
    have hcoeff : (i.factorial : ℝ) * K * D ^ i ≤ G := by
      dsimp only [G]
      exact mul_le_mul (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.factorial_le hi) hK)
        (pow_le_pow_right₀ hD hi) (pow_nonneg (zero_le_one.trans hD) _)
        (mul_nonneg (Nat.cast_nonneg _) hK)
    refine hh.trans ?_
    rw [show (i.factorial : ℝ) * (K * (1 + q) ^ j) * D ^ i =
      ((i.factorial : ℝ) * K * D ^ i) * (1 + q) ^ j by ring]
    exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (by positivity) _)
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (norm_iteratedFDeriv_smul_le (hf j) hW t (show (j : ℕ∞ω) ≤ j from le_rfl)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (mul_le_mul (hCf i hi' t ht) (hComp (j - i) (Nat.sub_le _ _)) (norm_nonneg _)
      (zero_le_one.trans hC)) (Nat.cast_nonneg (j.choose i))

end QG.Scalar.Measurements.Stations
