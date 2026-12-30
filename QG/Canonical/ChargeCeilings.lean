import QG.Witness.SpectralStock
import QG.Recognition.Truncation

/-! Exhaust a bounded charge reading on the actual reached event, with its probability
still in the bill. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Canonical.ChargeCeilings
open QG.ScalarModel QG.Witness QG.Recognition

inductive Kind
  | signed
  | positive

def Kind.value : Kind → ℝ → ℝ
  | .signed, e => e
  | .positive, e => max 0 e

/-- The signed ceiling saturates at both ends. The positive ceiling
is the spectral cost cutoff used for nonnegative means. -/
def Kind.cap : Kind → ℝ → ℝ → ℝ
  | .signed, L, e => clip (max 0 L) e - clip (max 0 L) (-e)
  | .positive, L, e => clip (max 0 L) e

theorem Kind.cap_eq (k : Kind) {L e : ℝ} (h : |e| ≤ L) :
    k.cap L e = k.value e := by
  have he : e ≤ max 0 L := (le_abs_self e).trans (h.trans (le_max_right _ _))
  have hn : -e ≤ max 0 L := (neg_le_abs e).trans (h.trans (le_max_right _ _))
  cases k
  · simp only [Kind.cap, Kind.value, clip, min_eq_left he, min_eq_left hn]
    rcases le_total 0 e with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]
  · simp only [Kind.cap, Kind.value, clip, min_eq_left he]

theorem Kind.cap_continuous (k : Kind) (L : ℝ) : Continuous (k.cap L) := by
  cases k <;> unfold Kind.cap clip <;> fun_prop

theorem Kind.cap_bound (k : Kind) (L e : ℝ) : |k.cap L e| ≤ max 0 L := by
  cases k
  · change |clip (max 0 L) e - clip (max 0 L) (-e)| ≤ max 0 L
    exact abs_le.mpr ⟨by linarith [clipNonneg (max 0 L) e, clipLe (le_max_left 0 L) (-e)],
      by linarith [clipNonneg (max 0 L) (-e), clipLe (le_max_left 0 L) e]⟩
  · exact (abs_of_nonneg (clipNonneg (max 0 L) e)).trans_le (clipLe (le_max_left 0 L) e)

theorem Kind.cap_borel (k : Kind) (L : ℝ) :
    IsBoundedBorel (fun e => (k.cap L e : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp (k.cap_continuous L).measurable,
    max 0 L, fun e => ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs] using k.cap_bound L e

theorem Kind.cap_domination (k : Kind) (L e : ℝ) : ‖k.cap L e‖ ≤ |e| := by
  have hb (z : ℝ) : clip (max 0 L) z ≤ |z| :=
    max_le (abs_nonneg _) ((min_le_left _ _).trans (le_abs_self _))
  rw [Real.norm_eq_abs]
  cases k
  · have hn : clip (max 0 L) (-e) ≤ |e| := by simpa only [abs_neg] using hb (-e)
    change |clip (max 0 L) e - clip (max 0 L) (-e)| ≤ |e|
    exact abs_le.mpr ⟨by linarith [clipNonneg (max 0 L) e],
      by linarith [clipNonneg (max 0 L) (-e), hb e]⟩
  · exact (abs_of_nonneg (clipNonneg (max 0 L) e)).trans_le (hb e)

theorem Kind.integral_tendsto (k : Kind) {μ : Measure ℝ}
    (h : Integrable (fun e : ℝ => e) μ) :
    Tendsto (fun L : ℝ => ∫ e, k.cap L e ∂μ) atTop (𝓝 (∫ e, k.value e ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun e : ℝ => |e|)
  · exact Eventually.of_forall fun L => (k.cap_continuous L).aestronglyMeasurable
  · exact Eventually.of_forall fun L => ae_of_all _ (k.cap_domination L)
  · simpa only [Real.norm_eq_abs] using h.norm
  · refine ae_of_all _ fun e => tendsto_const_nhds.congr' ?_
    exact (eventually_ge_atTop |e|).mono fun _ he => (k.cap_eq he).symm

variable {H K : Hilbert} (M : Operation H K) (ρ : State H) (A : Spectrum K)

/-- The event operation supplies the subnormalized output reading even
when the event has zero mass. -/
def reachedReading (k : Kind) (L : ℝ) : ℝ :=
  (ρ.read (M.pull (A.bounded (fun e => (k.cap L e : ℂ))))).re

theorem reachedReading_eq {τ : State K} (h : M.conditionalState ρ τ) (k : Kind) (L : ℝ) :
    reachedReading M ρ A k L = M.probability ρ * ∫ e, k.cap L e ∂stateLaw τ A := by
  rw [reachedReading, h.2, readSpectral τ A (k.cap_borel L), integral_complex_ofReal]
  simp [Complex.real_smul]

theorem reachedReading_tendsto {τ : State K} (h : M.conditionalState ρ τ)
    (hm : Integrable (fun e : ℝ => e) (stateLaw τ A)) (k : Kind) :
    Tendsto (reachedReading M ρ A k) atTop
      (𝓝 (M.probability ρ * ∫ e, k.value e ∂stateLaw τ A)) := by
  apply ((k.integral_tendsto hm).const_mul (M.probability ρ)).congr
  intro L
  exact (reachedReading_eq M ρ A h k L).symm

theorem reachedReading_zero (h : M.probability ρ = 0) (k : Kind) (L : ℝ) :
    reachedReading M ρ A k L = 0 := by
  rw [reachedReading, zeroProbability M ρ h]
  rfl

theorem reachedReading_zero_tendsto (h : M.probability ρ = 0) (k : Kind) :
    Tendsto (reachedReading M ρ A k) atTop (𝓝 0) :=
  tendsto_const_nhds.congr fun L => (reachedReading_zero M ρ A h k L).symm

end QG.Canonical.ChargeCeilings
