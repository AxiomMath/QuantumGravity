import QG.Scalar.Fields.Flight.Ward.FlightFrameWardUniform
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardBanach

/-! Uniform tests for the original metric jet. A common temporal
support and uniform bounds on each test derivative suffice. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology BoundedContinuousFunction

namespace QG.Scalar.Fields

set_option autoImplicit false

def FlightFrameWardFamily {Α : Type*} (T : ℝ) (f : Α → ℝ → ℂ) : Prop :=
  (∀ x, ContDiff ℝ ∞ (f x)) ∧
    (∃ S : Set ℝ, IsClosed S ∧ S ⊆ Ioo 0 T ∧ ∀ x t, t ∉ S → f x t = 0) ∧
    ∀ n : ℕ, ∃ A ≥ (0:ℝ), ∀ x t, ‖iteratedDeriv n (f x) t‖ ≤ A

theorem FlightFrameTimeRate.family {E Ξ Α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {q : Ξ → E} {l : Ξ → ℝ} {T : ℝ} {n : ℕ} {u : Ξ → ℝ → ℂ}
    (h : FlightFrameTimeRate K q l T n u) (hT : 0 < T) (hl : ∀ x, 0 < l x)
    {f : Α → ℝ → ℂ} (hf : FlightFrameWardFamily T f) :
    ∃ C ≥ (0:ℝ), ∀ x y, ‖∫ t in (0:ℝ)..T, f y t * u x t‖ ≤ C * ((l x)⁻¹)^n := by
  let _ : TopologicalSpace Α := ⊥
  let _ : DiscreteTopology Α := ⟨rfl⟩
  obtain ⟨smooth,⟨S,hS,hT₀,hs⟩,bounds⟩ := hf
  obtain ⟨F,hF,hf⟩ := flight_frame_ward_uniform f smooth bounds
  have supp : tsupport F ⊆ Ioo 0 T := by
    refine (closure_minimal ?_ hS).trans hT₀
    intro t ht
    by_contra ht'
    apply ht
    apply BoundedContinuousFunction.ext
    intro y
    exact (hf t y).trans (hs y t ht')
  obtain ⟨C,hC,control⟩ := h.vector hT hl hF supp
  refine ⟨C,hC,fun x y => ?_⟩
  let L : (Α →ᵇ ℂ) →L[ℂ] ℂ := BoundedContinuousFunction.evalCLM ℂ y
  have hi : IntervalIntegrable (fun t => u x t • F t) volume 0 T :=
    ((h.1 x).smul hF.continuous.continuousOn).intervalIntegrable_of_Icc hT.le
  have eq : (∫ t in (0:ℝ)..T, f y t * u x t) = L (∫ t in (0:ℝ)..T, u x t • F t) := by
    rw [← L.intervalIntegral_comp_comm hi]
    have he (t) : L (F t) = f y t := hf t y
    simp only [map_smul,he,smul_eq_mul,mul_comm]
  rw [eq]
  exact (BoundedContinuousFunction.norm_coe_le_norm _ y).trans (control x)

end QG.Scalar.Fields
