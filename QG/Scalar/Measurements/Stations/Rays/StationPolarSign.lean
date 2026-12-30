import QG.Scalar.Measurements.Stations.Rays.StationPolarPlane
import QG.Scalar.Measurements.Stations.QuantumFields.StationSpectralBand
import QG.Scalar.Measurements.Stations.QuantumFields.StationSpectralSign

/-! Positive bands and their real reflected images suffice away from the centre. -/

noncomputable section

open QG.ScalarModel QG.Recognition
open scoped ClosedSubmodule InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Symmetry and anticommutation turn a nonpositive first moment of
the reflected vector into a nonnegative cubic defect of the original
vector. Thus vectors orthogonal to the two projected bands and both
endpoints can only live at the zero spectral value. -/
theorem stationPolarSign {H : Hilbert} {X : Type} [MeasurableSpace X]
    (K : ClosedSubmodule ℝ H.E) (E : Spectral H X) {f : X → ℂ} (hf : IsBoundedBorel f)
    (ht : ∀ t, ((f t).re : ℂ) = f t ∧ |(f t).re| ≤ 1)
    (hS : IsSelfAdjoint (E.bounded f))
    (hs : ∀ x, E.bounded f x =
      K.toSubmodule.starProjection x - K.symplComp.toSubmodule.starProjection x)
    (D : Submodule ℝ H.E)
    (hD : ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ u,
      E.P {t | c ≤ (f t).re ∧ (f t).re ≤ 1 - c} u = u →
      K.toSubmodule.starProjection u ∈ D ∧ K.symplComp.toSubmodule.starProjection u ∈ D)
    (hEnds : ∀ y, E.bounded f y = y ∨ E.bounded f y = -y → y ∈ D)
    (x : H.E) (hx : ∀ y ∈ D, ⟪y,x⟫_ℂ = 0) : E.bounded f x = 0 := by
  let P := K.toSubmodule.starProjection
  let Q := K.symplComp.toSubmodule.starProjection
  let R := P + Q - 1
  let S := E.bounded f
  obtain ⟨A,hA,-,-,-,-,hRI,hSR,hRR,hR⟩ := stationPolarDifference K
  have hAS : A = S := ContinuousLinearMap.ext fun y => (hA y).trans (hs y).symm
  subst A
  change ∀ y, R (Complex.I • y) = -Complex.I • R y at hRI
  change ∀ y, S (R y) = -R (S y) at hSR
  change ∀ y, R (R y) = y - S (S y) at hRR
  change ∀ y z, ⟪R y,z⟫_ℝ = ⟪y,R z⟫_ℝ at hR
  let T (c : ℝ) := {t | c ≤ (f t).re ∧ (f t).re ≤ 1 - c}
  have hBand (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) (u : H.E) (hu : E.P (T c) u = u) :
      u ∈ D ∧ R u ∈ D := by
    obtain ⟨v,hv,he⟩ := (stationSpectralBand E hf (fun t => (ht t).1) hS hc hc').2.2.2.2 u hu
    obtain ⟨hv₁,hv₂⟩ := hD c hc hc' v hv
    have h : u ∈ D := by
      rw [← he, hs]
      exact D.sub_mem hv₁ hv₂
    obtain ⟨hu₁,hu₂⟩ := hD c hc hc' u hu
    exact ⟨h,D.sub_mem (D.add_mem hu₁ hu₂) h⟩
  have hReflect (y : H.E) (hy : ⟪R y,x⟫_ℂ = 0) : (⟪y,R x⟫_ℂ).re = 0 := by
    change ⟪y,R x⟫_ℝ = 0
    rw [← hR, ClosedSubmodule.inner_real_eq_re_inner, hy, Complex.zero_re]
  have hZero (y : H.E) (hy : R y ∈ D) : ⟪y,R x⟫_ℂ = 0 := by
    have h' := hReflect (Complex.I • y) (by
      rw [hRI, inner_smul_left, hx _ hy, mul_zero])
    rw [inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at h'
    exact Complex.ext (hReflect _ (hx _ hy)) h'
  have hPlus (y : H.E) (hy : S y = y) : ⟪y,R x⟫_ℂ = 0 := by
    obtain ⟨hp,hq⟩ := (stationPolarEndpoint K S hs y).1 hy
    apply hZero
    change P y + Q y - y ∈ D
    have hp' : P y = y := hp
    have hq' : Q y = 0 := hq
    rw [hp', hq', add_zero, sub_self]
    exact D.zero_mem
  have hNonpos : (⟪R x,S (R x)⟫_ℂ).re ≤ 0 :=
    (stationSpectralSign E hf ht (R x)
      (fun c hc hc' y hy => hZero y (hBand c hc hc' y hy).2) hPlus).1
  have hId : ⟪R x,S (R x)⟫_ℝ = -⟪x,S x - S (S (S x))⟫_ℝ := by
    rw [hSR, inner_neg_right, hR, hRR]
  refine (stationSpectralSign E hf ht x (fun c hc hc' y hy => hx y (hBand c hc hc' y hy).1)
    (fun y hy => hx y (hEnds y (.inl hy)))).2 (fun y hy => hx y (hEnds y (.inr hy))) ?_
  exact neg_nonpos.mp (hId ▸ (show ⟪R x,S (R x)⟫_ℝ ≤ 0 from hNonpos))

end QG.Scalar.Measurements.Stations
