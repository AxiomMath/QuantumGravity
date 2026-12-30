import QG.Scalar.Geometry.Dirichlet.FluxLaw

/-! Flux conservation along a signed arc with vanishing translation slopes. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel QG.Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet
open private fluxMap fluxMap_coordinates phase_pair_zero fluxAmp_X0 flux_eq_pair
  fluxAmp_vectorField pair_fluxAmp_swap spatialAxis_pair_skew from QG.Scalar.Geometry.Dirichlet.FluxLaw

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- Vanishing translation slopes force each flux component to stay constant
on the unordered time interval. -/
theorem broad_arc_flux {y g : ℝ → Amp} {t : ℝ}
    (hy : ∀ s, SmoothEnergy (y s))
    (hg : ∀ s ∈ uIcc 0 t, SmoothEnergy (g s))
    (hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r => coordinates 0 (y r))
      (coordinates 0 (vectorField (g s))) s)
    (hz : ∀ s ∈ uIcc 0 t, ∀ j : Axis, (pairAmp (g s) (spatialAxis j (y s))).re = 0) :
    ∀ s ∈ uIcc 0 t, flux (y s) = flux (y 0) := by
  intro s hs
  ext j
  let E (r : ℝ) := flux (y r) j
  let A := phaseEquiv.symm.toContinuousLinearMap
  let M := A ∘L fluxMap j
  let P (r : ℝ) := coordinates 0 (y r)
  have hRep (r : ℝ) : E r = ⟪M (P r), A (P r)⟫_ℝ := by
    have hu := hy r 0
    change flux (y r) j =
      ⟪phaseEquiv.symm (fluxMap j (coordinates 0 (y r))),
        phaseEquiv.symm (coordinates 0 (y r))⟫_ℝ
    rw [fluxMap_coordinates j hu, phase_pair_zero (fluxAmp_X0 j hu) hu, flux_eq_pair j hu]
  have hZero (r : ℝ) (hr : r ∈ uIcc 0 t) : HasDerivWithinAt E 0 (uIcc 0 t) r := by
    let u := y r
    let v := g r
    let w := vectorField v
    have hu : X 0 u := hy r 0
    have hw : X 0 w := vectorField_X0 (hg r hr 2)
    have hM : HasDerivAt (fun q => M (P q)) (M (coordinates 0 w)) r :=
      M.hasFDerivAt.comp_hasDerivAt r (hd r hr)
    have hA : HasDerivAt (fun q => A (P q)) (A (coordinates 0 w)) r :=
      A.hasFDerivAt.comp_hasDerivAt r (hd r hr)
    have hDeriv := hM.inner ℝ hA
    have hPair : ⟪M (P r), A (coordinates 0 w)⟫_ℝ + ⟪M (coordinates 0 w), A (P r)⟫_ℝ = 0 := by
      change ⟪phaseEquiv.symm (fluxMap j (coordinates 0 u)), phaseEquiv.symm (coordinates 0 w)⟫_ℝ +
        ⟪phaseEquiv.symm (fluxMap j (coordinates 0 w)), phaseEquiv.symm (coordinates 0 u)⟫_ℝ = 0
      rw [fluxMap_coordinates j hu, fluxMap_coordinates j hw,
        phase_pair_zero (fluxAmp_X0 j hu) hw, phase_pair_zero (fluxAmp_X0 j hw) hu,
        pair_fluxAmp_swap j u w, show fluxAmp j w = spatialAxis j v from fluxAmp_vectorField j v,
        pair_re_swap (spatialAxis j v) u, spatialAxis_pair_skew j u v]
      have hSlope : (pairAmp v (spatialAxis j u)).re = 0 := hz r hr j
      simp only [hSlope, neg_zero, add_zero]
    rw [hPair] at hDeriv
    exact hDeriv.hasDerivWithinAt.congr_of_mem (fun q _ => hRep q) hr
  have hBound := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) (f' := fun _ => 0) hZero (fun _ _ => by simp) left_mem_uIcc hs
  have he : E s = E 0 := by simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hBound
  exact he

end QG.Scalar.Dynamics.Radiation
