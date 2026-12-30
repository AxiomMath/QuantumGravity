import QG.Scalar.Measurements.Area.Multipoles.QuadrupoleRadial

/-! The degree-two basis rows and their reduction to the canonical zonal projection. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Interval Topology

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null

open private plane from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private markFrequency markFrequency_ne_zero from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleRadial

/-- The five scalar degree-two entries of the canonical profile. -/
def scalarQuadrupoleMode (i : Fin 5) : ModeIndex := ⟨.scalar, 2, i, by simp⟩

/-- The actual degree-two basis harmonic is the quadratic form obtained
from half its second derivative at the origin. -/
def scalarQuadrupoleForm (H : Harmonics) (i : Fin 5) : Space3 →L[ℝ] Space3 →L[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (H.atMode (scalarQuadrupoleMode i))) 0

theorem scalarQuadrupoleForm_diag (H : Harmonics) (i : Fin 5) (v : Space3) :
    scalarQuadrupoleForm H i v v = H.atMode (scalarQuadrupoleMode i) v := by
  let Y := H.atMode (scalarQuadrupoleMode i)
  have hs : ContDiff ℝ 2 Y := H.smooth 2 i 2
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => Y (u • v)) (fderiv ℝ Y (t • v) v) t := by
    have ht : HasDerivAt (fun u : ℝ => u • v) v t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const v
    exact (hs.differentiable (by decide) (t • v)).hasFDerivAt.comp_hasDerivAt t ht
  have hLine : (fun t : ℝ => Y (t • v)) = fun t => t^2 * Y v :=
    funext fun t => H.homogeneous 2 i t v
  have hD : (fun t : ℝ => fderiv ℝ Y (t • v) v) = fun t => 2*t*Y v := by
    funext t
    have h := (hd t).deriv
    rw [hLine] at h
    have hp : HasDerivAt (fun u : ℝ => u^2 * Y v) (2*t*Y v) t := by
      simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
        ((hasDerivAt_id' t).pow 2).mul_const (Y v)
    exact h.symm.trans hp.deriv
  have h₂ : HasFDerivAt (fderiv ℝ Y) (fderiv ℝ (fderiv ℝ Y) 0) 0 :=
    ((hs.fderiv_right (m := 1) (by decide)).differentiable (by decide) 0).hasFDerivAt
  have h₂' : HasDerivAt (fun t : ℝ => fderiv ℝ Y (t • v)) (fderiv ℝ (fderiv ℝ Y) 0 v) 0 := by
    have hd₂ : HasFDerivAt (fderiv ℝ Y) (fderiv ℝ (fderiv ℝ Y) 0) ((0 : ℝ) • v) := by
      simpa only [zero_smul] using h₂
    have h₀ : HasDerivAt (fun u : ℝ => u • v) v 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
    exact hd₂.comp_hasDerivAt 0 h₀
  have hEv := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h₂')
  change HasDerivAt (fun t : ℝ => fderiv ℝ Y (t • v) v) _ 0 at hEv
  rw [hD] at hEv
  have he := hEv.deriv.symm.trans
    ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (Y v)).deriv)
  change (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ Y) 0 v v = Y v
  change fderiv ℝ (fderiv ℝ Y) 0 v v = _ at he
  rw [he]
  ring

/-- Harmonicity removes the trace of the degree-two quadratic form. -/
theorem scalarQuadrupoleForm_trace (H : Harmonics) (i : Fin 5) :
    ∑ a : Axis, scalarQuadrupoleForm H i (axis a) (axis a) = 0 := by
  let Y := H.atMode (scalarQuadrupoleMode i)
  have hs : ContDiff ℝ 2 Y := H.smooth 2 i 2
  have hd : HasFDerivAt (fderiv ℝ Y) (fderiv ℝ (fderiv ℝ Y) 0) 0 :=
    ((hs.fderiv_right (m := 1) (by decide)).differentiable (by decide) 0).hasFDerivAt
  have hD (a : Axis) : partialD (partialD Y a) a 0 =
      fderiv ℝ (fderiv ℝ Y) 0 (axis a) (axis a) := by
    have ha := ((ContinuousLinearMap.apply ℝ ℝ (axis a)).hasFDerivAt.comp 0 hd)
    change partialD (partialD Y a) a 0 = _
    unfold partialD
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (axis a)) ∘ fderiv ℝ Y)
      0 (axis a) = _
    rw [ha.fderiv]
    rfl
  have h := congrFun (H.harmonic 2 i) (0 : Space3)
  change (∑ a : Axis, partialD (partialD Y a) a 0) = 0 at h
  simp only [scalarQuadrupoleForm, smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  change (2 : ℝ)⁻¹ * (∑ a : Axis, fderiv ℝ (fderiv ℝ Y) 0 (axis a) (axis a)) = _
  simp_rw [← hD]
  rw [h, mul_zero]

/-- Whole-sphere plane projection against an actual scalar degree-two row. -/
def scalarQuadrupolePlane (H : Harmonics) (i : Fin 5) (k : Space3) (r : ℝ) : ℂ :=
  ∫ n : Angle, (H.atMode (scalarQuadrupoleMode i) n.val : ℂ) * plane k (r • n.val) ∂solid

/-- The axial averaging identity for the canonical basis on solid-angle
measure, with its exact normalization. This is the angular input to the
fixed-mark theorem. -/
def ScalarQuadrupoleAzimuth (H : Harmonics) : Prop :=
  ∀ (i : Fin 5) (k : Space3), k ≠ 0 → ∀ r > (0 : ℝ),
    scalarQuadrupolePlane H i k r =
      (H.atMode (scalarQuadrupoleMode i) (‖k‖⁻¹ • k) : ℂ) *
        scalarQuadrupoleZonalPlane k r

/-- For each degree-two basis row, axial averaging supplies the exact
fixed-mark plane pairing on the full positive ray. -/
theorem scalarQuadrupolePlane_flux (H : Harmonics) (hH : ScalarQuadrupoleAzimuth H)
    (i : Fin 5) {k : Space3} (hk : k ≠ 0)
    (I : Band) {g : ℝ → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ I.range) :
    let T := 2 * I.center
    (∫ r in Ioi (0 : ℝ),
      deriv (fun t => cis (-‖k‖ * (T-t)) * ((t : ℂ) * scalarQuadrupolePlane H i k t)) r *
        (g r : ℂ)) =
      ((H.atMode (scalarQuadrupoleMode i) (‖k‖⁻¹ • k) : ℂ) *
        scalarDipoleMarkCharacteristic k (-T)) *
        ∫ r in 0..T, cis (‖k‖ * (2*r)) * (scalarQuadrupoleRadialProfile T g r : ℂ) := by
  let T := 2 * I.center
  let C := (H.atMode (scalarQuadrupoleMode i) (‖k‖⁻¹ • k) : ℂ)
  let U (t : ℝ) := cis (-‖k‖ * (T-t)) * ((t : ℂ) * scalarQuadrupolePlane H i k t)
  let V (t : ℝ) := cis (-‖k‖ * (T-t)) * ((t : ℂ) * scalarQuadrupoleZonalPlane k t)
  have hEq : ∀ t > (0 : ℝ), U t = C * V t := by
    intro t ht
    dsimp only [U,V]
    rw [hH i k hk t ht]
    ring
  have hV : ∀ t > (0 : ℝ), DifferentiableAt ℝ V t := by
    intro t ht
    have he : V =ᶠ[𝓝 t] fun r => ((-1 : ℂ)/(‖k‖ : ℂ)^2) *
        (scalarDipoleMarkCharacteristic k (-T) * scalarQuadrupoleRadialCone (markFrequency k) r) := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      dsimp only [V]
      rw [scalarQuadrupoleZonalPlane_eq hk hr, ← scalarQuadrupoleRaisedPlane_onCone hk]
      ring
    exact (he.differentiableAt_iff).mpr
      (((scalarQuadrupoleRadialCone_hasDerivAt (markFrequency_ne_zero hk) ht).const_mul
        (scalarDipoleMarkCharacteristic k (-T))).const_mul
          ((-1 : ℂ)/(‖k‖ : ℂ)^2)).differentiableAt
  have he (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : deriv U r = C * deriv V r := by
    have heq : U =ᶠ[𝓝 r] fun t => C * V t := by
      filter_upwards [Ioi_mem_nhds (show 0 < r from hr)] with t ht
      exact hEq t ht
    rw [heq.deriv_eq]
    exact ((hV r hr).hasDerivAt.const_mul C).deriv
  change (∫ r in Ioi (0 : ℝ), deriv U r * (g r : ℂ)) = (C * _) * ∫ r in 0..T, _
  calc
    _ = C * ∫ r in Ioi (0 : ℝ), deriv V r * (g r : ℂ) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [he r hr, mul_assoc]
    _ = _ := by
      change C * (∫ r in Ioi (0 : ℝ),
        deriv (fun t => cis (-‖k‖ * (T-t)) * ((t : ℂ) * scalarQuadrupoleZonalPlane k t)) r *
          (g r : ℂ)) = _
      rw [scalarQuadrupoleZonalPlane_flux hk I hg hs, mul_assoc]

end QG.Scalar.Laboratory
