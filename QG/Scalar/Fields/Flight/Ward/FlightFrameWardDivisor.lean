import QG.Scalar.Fields.Flight.Time.FlightFrameTimeDivisor

/-! A nonzero real phase derivative can have either sign. -/

noncomputable section

open Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

set_option autoImplicit false

theorem flight_frame_ward_divisor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) {b : ℝ}
    {f : E × ℝ → ℂ} (hf : ∀ p ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ f p)
    (hs : ∀ q ∈ K, tsupport (fun s => f (q,s)) ⊆ Ioo 0 b)
    {H : E × ℝ → ℝ} (hH : ∀ p ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ H p)
    (hne : ∀ p ∈ K ×ˢ Icc 0 b, H p ≠ 0) :
    ∃ a : E × ℝ → ℂ,
    let d := fun p : E × ℝ => deriv (fun s => a (p.1,s)) p.2
    (∀ p ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ a p) ∧
    (∀ q ∈ K, tsupport (fun s => a (q,s)) ⊆ Ioo 0 b) ∧
    (∀ p ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ d p) ∧
    (∀ q ∈ K, tsupport (fun s => d (q,s)) ⊆ Ioo 0 b) ∧
    ∃ B ≥ (0:ℝ), ∀ q ∈ K, ∀ s ∈ Icc 0 b,
      ‖a (q,s)‖ ≤ B ∧ a (q,s) * (Complex.I * (H (q,s) : ℂ)) = f (q,s) := by
  let F (p : E × ℝ) := f p * (H p : ℂ)
  let J (p : E × ℝ) := (H p)^2
  let a (p : E × ℝ) := F p / (Complex.I * (J p : ℂ))
  have hF (p : E × ℝ) (hp : p ∈ K ×ˢ Icc 0 b) : ContDiffAt ℝ ∞ F p :=
    (hf p hp).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p (hH p hp))
  have hSupport (q : E) (hq : q ∈ K) : tsupport (fun s => F (q,s)) ⊆ Ioo 0 b :=
    tsupport_mul_subset_left.trans (hs q hq)
  have hJ (p : E × ℝ) (hp : p ∈ K ×ˢ Icc 0 b) : ContDiffAt ℝ ∞ J p :=
    (hH p hp).pow 2
  have hPos (p : E × ℝ) (hp : p ∈ K ×ˢ Icc 0 b) : 0 < J p := sq_pos_of_ne_zero (hne p hp)
  obtain ⟨ha, haSupp, hd, hdSupp, B, hB, bound⟩ := flight_frame_time_divisor hK hF hSupport hJ hPos
  refine ⟨a, ha, haSupp, hd, hdSupp, B, hB, fun q hq s hs' => ?_⟩
  obtain ⟨hNorm, hRead⟩ := bound q hq s hs'
  refine ⟨hNorm, mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (hne (q,s) ⟨hq, hs'⟩)) ?_⟩
  calc
    a (q,s) * (Complex.I * (H (q,s) : ℂ)) * (H (q,s) : ℂ) =
      a (q,s) * (Complex.I * (J (q,s) : ℂ)) := by
        simp only [J, pow_two, Complex.ofReal_mul, mul_assoc]
    _ = f (q,s) * (H (q,s) : ℂ) := hRead

end QG.Scalar.Fields
