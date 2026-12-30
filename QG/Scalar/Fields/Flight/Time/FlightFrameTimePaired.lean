import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSumRate

/-! Stability of time-integral rates under uniform errors, a parameter split,
and the real parts of paired complex readings. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff Topology ComplexConjugate

namespace QG.Scalar.Fields

set_option autoImplicit false

variable {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {q : Ξ → E} {l : Ξ → ℝ} {b : ℝ} {n : ℕ}
  {u v : Ξ → ℝ → ℂ}

theorem FlightFrameTimeRate.close (h : FlightFrameTimeRate K q l b n u)
    (hK : IsCompact K) (hq : ∀ x, q x ∈ K) (hb : 0 < b)
    (hv : ∀ x, ContinuousOn (v x) (Icc 0 b)) {C : ℝ} (hC : 0 ≤ C)
    (herr : ∀ x, ∀ s ∈ Icc 0 b, ‖v x s - u x s‖ ≤ C * ((l x)⁻¹)^n) :
    FlightFrameTimeRate K q l b n v := by
  have hDifference : FlightFrameTimeRate K q l b n (fun x s => v x s - u x s) :=
    of_bound hK hq hb (fun x => (hv x).sub (h.1 x)) hC herr
  have hSum : (fun x s => u x s + (v x s - u x s)) = v := by
    funext x s
    abel
  rw [← hSum]
  exact h.add hDifference hq hb

theorem FlightFrameTimeRate.of_split (hK : IsCompact K) (hq : ∀ x, q x ∈ K)
    (hb : 0 < b) (hl : ∀ x, 1 ≤ l x) (P : Ξ → Prop)
    (hu : ∀ x, ContinuousOn (u x) (Icc 0 b))
    (hnear : ∀ f : E × ℝ → ℂ, (∀ p ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ f p) →
      (∀ y ∈ K, tsupport (fun s => f (y,s)) ⊆ Ioo 0 b) →
        ∃ C ≥ (0:ℝ), ∀ x, P x →
          ‖∫ s in (0:ℝ)..b, f (q x,s) * u x s‖ ≤ C * ((l x)⁻¹)^n)
    {C : ℝ} (hC : 0 ≤ C)
    (hfar : ∀ x, ¬ P x → ∀ s ∈ Icc 0 b, ‖u x s‖ ≤ C * ((l x)⁻¹)^n) :
    FlightFrameTimeRate K q l b n u := by
  classical
  let w (x : Ξ) (s : ℝ) : ℂ := if P x then 0 else u x s
  have hScale (x : Ξ) : 0 ≤ ((l x)⁻¹)^n :=
    pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (hl x))) n
  have hW : FlightFrameTimeRate K q l b n w := by
    refine of_bound hK hq hb (fun x => ?_) hC (fun x s hs => ?_)
    · by_cases hx : P x
      · simpa only [w,ite_eq_left hx] using
          (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℂ)) (Icc 0 b))
      · simpa only [w,ite_eq_right hx] using hu x
    · by_cases hx : P x
      · simpa only [w,ite_eq_left hx,norm_zero] using mul_nonneg hC (hScale x)
      · simpa only [w,ite_eq_right hx] using hfar x hx s hs
  refine ⟨hu,fun f hf hSupport => ?_⟩
  obtain ⟨M,hM,hNear⟩ := hnear f hf hSupport
  obtain ⟨D,hD,hFar⟩ := hW.2 f hf hSupport
  refine ⟨M+D,add_nonneg hM hD,fun x => ?_⟩
  by_cases hx : P x
  · exact (hNear x hx).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (hScale x))
  · have hBound : ‖∫ s in (0:ℝ)..b, f (q x,s) * u x s‖ ≤ D * ((l x)⁻¹)^n := by
      simpa only [w,ite_eq_right hx] using hFar x
    exact hBound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM) (hScale x))

theorem FlightFrameTimeRate.paired (hK : IsCompact K) (hq : ∀ x, q x ∈ K)
    (hb : 0 < b) (hl : ∀ x, 1 ≤ l x)
    (hu : ∀ x, ContinuousOn (u x) (Icc 0 b))
    (hv : ∀ x, ContinuousOn (v x) (Icc 0 b))
    {φ : Ξ → ℝ → ℂ} (hφ : ∀ x, ContinuousOn (φ x) (Icc 0 b))
    (hφ₁ : ∀ x s, ‖φ x s‖ = 1)
    (h : FlightFrameTimeRate K q l b n
      (fun x s => φ x s * (u x s + Complex.I * v x s)))
    {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ x, ∀ s ∈ Icc 0 b, ‖u x s - Complex.I * v x s‖ ≤ C * ((l x)⁻¹)^n)
    (z : ℂ) :
    FlightFrameTimeRate K q l b n (fun x s => φ x s *
      (((z * u x s).re : ℂ) + Complex.I * ((z * v x s).re : ℂ))) := by
  let w (x : Ξ) (s : ℝ) := φ x s * conj (u x s - Complex.I * v x s)
  have hW : FlightFrameTimeRate K q l b n w := by
    refine of_bound hK hq hb (fun x => ?_) hC (fun x s hs => ?_)
    · exact (hφ x).mul
        (Complex.continuous_conj.comp_continuousOn ((hu x).sub (continuousOn_const.mul (hv x))))
    · simpa only [w,norm_mul,hφ₁,one_mul,Complex.norm_conj] using he x s hs
  have hFirst := h.bounded_mul hl (a := fun _ => z/2) (norm_nonneg (z/2)) (fun _ => le_rfl)
  have hSecond := hW.bounded_mul hl (a := fun _ => conj z/2) (norm_nonneg (conj z/2))
    (fun _ => le_rfl)
  have hCombine : (fun x s => z/2 * (φ x s * (u x s + Complex.I * v x s)) +
      conj z/2 * w x s) = (fun x s => φ x s *
        (((z * u x s).re : ℂ) + Complex.I * ((z * v x s).re : ℂ))) := by
    funext x s
    simp only [w,Complex.re_eq_add_conj,map_mul,map_sub,Complex.conj_I]
    ring
  rw [← hCombine]
  exact hFirst.add hSecond hq hb

end QG.Scalar.Fields
