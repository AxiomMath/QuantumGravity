import QG.Scalar.Laboratory.Dials.LabCircle
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Parseval for the actual pulse and its centered finite clock bands. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology
namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {t : List (ℝ × ℝ)}

private theorem clockPulse_zero (C : Canonical.Timing.Circle D S ε y g t) {u : ℝ}
    (hu : u ∉ Ioc (-8 : ℝ) 8) : C.ψ u = 0 := by
  by_contra hn
  have h := C.pulse.2.1 (subset_closure hn)
  exact hu ⟨by linarith [h.1, C.narrow.2.1], by linarith [h.2, C.narrow.2.1]⟩

private theorem clockPulse_integral (C : Canonical.Timing.Circle D S ε y g t) :
    (∫ u in (-8 : ℝ)..8, ‖C.ψ u‖ ^ 2) = 1 := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-8 : ℝ) ≤ 8),
    setIntegral_eq_integral_of_forall_compl_eq_zero, C.pulse.2.2]
  intro u hu
  rw [clockPulse_zero C hu, norm_zero, zero_pow (by decide : 2 ≠ 0)]

private def clockFrequencyIndex {r : ℕ} (k : Frequency r) : ℤ := (k.val : ℤ) - (r : ℤ)

private def clockPulseCoeff (C : Canonical.Timing.Circle D S ε y g t) (n : ℤ) :=
  (4 : ℂ) * fourierCoeffOn (show (-8 : ℝ) < 8 by norm_num) C.ψ n

private theorem clockPulse_initial (C : Canonical.Timing.Circle D S ε y g t) {r : ℕ}
    (k : Frequency r) : C.initial k = clockPulseCoeff C (clockFrequencyIndex k) := by
  have he (u : ℝ) : fourier (-(clockFrequencyIndex k)) (u : AddCircle ((8 : ℝ) - (-8))) =
      cis (-ω k * u) := by
    rw [fourier_coe_apply, cis, ω]
    congr 1
    simp only [clockFrequencyIndex, Int.cast_neg, Int.cast_sub, Int.cast_natCast]
    push_cast
    ring
  rw [clockPulseCoeff, fourierCoeffOn_eq_integral, Canonical.Timing.Circle.initial]
  simp_rw [he, smul_eq_mul]
  norm_num [Algebra.smul_def]
  ring

private theorem clockPulse_hasSum (C : Canonical.Timing.Circle D S ε y g t) :
    HasSum (fun n => ‖clockPulseCoeff C n‖ ^ 2) 1 := by
  have hψ : Continuous C.ψ := (C.pulse.1 0).continuous
  have hc : HasCompactSupport C.ψ := by
    apply HasCompactSupport.intro' (isCompact_Icc (a := (-8 : ℝ)) (b := 8)) isClosed_Icc
    exact fun u hu => clockPulse_zero C (fun h => hu (Ioc_subset_Icc_self h))
  have hm : MemLp C.ψ 2 (volume.restrict (Ioc (-8 : ℝ) 8)) :=
    hψ.memLp_of_hasCompactSupport hc
  have h := hasSum_sq_fourierCoeffOn (by norm_num : (-8 : ℝ) < 8) hm
  have h' := h.mul_left 16
  norm_num [clockPulseCoeff, norm_mul, mul_pow, clockPulse_integral C] at h' ⊢
  exact h'

private theorem clockFrequency_sum {r : ℕ} (f : ℤ → ℝ) :
    (∑ k : Frequency r, f (clockFrequencyIndex k)) = ∑ n ∈ Finset.Icc (- (r : ℤ)) (r : ℤ), f n := by
  apply Finset.sum_bij (fun k _ => clockFrequencyIndex k)
  · intro k _
    have hk := k.isLt
    simp only [Finset.mem_Icc, clockFrequencyIndex]
    omega
  · intro k _ l _ h
    apply Fin.ext
    unfold clockFrequencyIndex at h
    omega
  · intro n hn
    have h := Finset.mem_Icc.mp hn
    have ha : 0 ≤ n + (r : ℤ) := by omega
    have hk : (n + (r : ℤ)).toNat < 2*r+1 := by omega
    refine ⟨⟨(n + (r : ℤ)).toNat, hk⟩, Finset.mem_univ _, ?_⟩
    unfold clockFrequencyIndex
    simp only [Int.toNat_of_nonneg ha]
    omega
  · intro k _
    rfl

/-- The actual cut pulse norm tends to one along the same frequency
cutoffs used in the addressed dial bank. -/
theorem labCircle_weight_tendsto (C : Canonical.Timing.Circle D S ε y g t) :
    Tendsto C.weight atTop (𝓝 1) := by
  have hs := (clockPulse_hasSum C).comp (Finset.tendsto_Icc_neg (R := ℤ))
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  have heq : C.weight = fun r : ℕ => Real.sqrt
      (∑ n ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), ‖clockPulseCoeff C n‖ ^ 2) := by
    funext r
    rw [Canonical.Timing.Circle.weight]
    congr 1
    simp only [clockPulse_initial]
    exact clockFrequency_sum (fun n => ‖clockPulseCoeff C n‖ ^ 2)
  rw [heq]
  simpa only [Function.comp_def, Real.sqrt_one] using ht

theorem labCircle_eventually_weight (C : Canonical.Timing.Circle D S ε y g t) (hε : 0 < ε) :
    ∀ᶠ r in atTop, 1 - ε ≤ C.weight r ∧ 0 < C.weight r := by
  filter_upwards [(labCircle_weight_tendsto C).eventually_const_lt (show 1 - ε < 1 by linarith),
    (labCircle_weight_tendsto C).eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with r hr hp
  exact ⟨hr.le, hp⟩

end QG.Scalar.Laboratory
