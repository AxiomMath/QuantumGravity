import QG.Scalar.Geometry.Dirichlet.FluxLaw
import QG.Scalar.Laboratory.Newton.Flow.NewtonFinitePath

/-! Conservation of the physical flux and Hamiltonian along the finite flight. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Canonical Canonical.BH.RegularFlow Geometry.Dirichlet Scattering QG.Scalar.Laboratory
open QG.Scalar.Geometry (X_translate)
open private fluxMap fluxMap_coordinates fluxAmp_X0 flux_eq_pair phase_pair_zero
  fluxAmp_vectorField pair_fluxAmp_swap spatialAxis_pair_skew from QG.Scalar.Geometry.Dirichlet.FluxLaw
open private translate_at_zero from QG.Scalar.Geometry.Dirichlet.SpatialGenerator

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private theorem finite_translation_pair_zero {F : ↥freeSpace → ℝ} (hF : NewtonKernelPair F)
    (hInv : ∀ b x, F (newtonTranslate b x) = F x)
    {u v : Amp} (hu : SmoothEnergy u) (hv : X 2 v)
    (hRep : newtonPoint v = newtonGradient F (newtonPoint u)) (j : Axis) :
    (pairAmp v (spatialAxis j u)).re = 0 := by
  obtain ⟨hAxis, hOrbit⟩ := spatialAxis_smooth 2 j hu
  have hd := (hF (newtonPoint u)).comp_hasDerivAt_of_eq 0 (newton_point_derivative hOrbit)
    (by simp only [zero_smul, translate_at_zero])
  have hconst : (fun t : ℝ => F (newtonPoint (DS.translate (t • axis j) u))) =
      fun _ : ℝ => F (newtonPoint u) := by
    funext t
    have hpoint : newtonPoint (DS.translate (t • axis j) u) =
        newtonTranslate (t • axis j) (newtonPoint u) := by
      rw [newton_point_eq (hu 2), newtonTranslate_apply, newton_point_eq (X_translate (hu 2) _)]
    rw [hpoint, hInv]
  simp only [Function.comp_def] at hd
  rw [hconst, ← hRep, newton_point_eq hv, newton_point_eq hAxis, trialWeakPhasePair_physical] at hd
  have hz := hd.unique (hasDerivAt_const (0 : ℝ) (F (newtonPoint u)))
  linarith only [hz]

private theorem finite_const_on_interval {T s t : ℝ} {e : ℝ → ℝ}
    (h : ∀ v ∈ Icc (-T) T, HasDerivWithinAt e 0 (Icc (-T) T) v)
    (hs : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T) : e t = e s := by
  have hn :=
    (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (f' := fun _ => 0) h (fun _ _ => by simp) hs ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by simpa only [zero_mul] using hn) (norm_nonneg _)))

/-- Both the physical flux and the full Hamiltonian have their entrance
values at each time of the signed finite flight. The pairings and initial
amplitude identification use Lebesgue measure on momentum space. -/
theorem high_finite_conservation {F : ↥freeSpace → ℝ} {r τ : ℝ} {z : Amp}
    {y : ℝ → Amp} {grad : Amp → Amp} (hPath : NewtonFinitePath F r τ z y grad)
    (hF : NewtonKernelPair F) (hInv : ∀ b x, F (newtonTranslate b x) = F x)
    (t : ℝ) (ht : |t| ≤ τ) :
    flux (y t) = flux z ∧ F (newtonPoint (y t)) = F (newtonPoint z) := by
  obtain ⟨T, hT, hSol, _⟩ := hPath.extend
  have htT : |t| ≤ T := ht.trans hT.le
  have hT₀ := (abs_nonneg t).trans htT
  have ht' : t ∈ Icc (-T) T := abs_le.mp htT
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT₀, hT₀⟩
  constructor
  · have hInit : flux (y 0) = flux z := by
      apply integral_congr_ae
      filter_upwards [hSol.1] with k hk
      simp only [ScalarModel.sq, hk]
    rw [← hInit]
    ext j
    let e := fun s : ℝ => flux (y s) j
    let A := phaseEquiv.symm.toContinuousLinearMap
    let M := A ∘L fluxMap j
    let P := fun s : ℝ => coordinates 0 (y s)
    have hrep (s : ℝ) (hs : s ∈ Icc (-T) T) : e s = ⟪M (P s), A (P s)⟫_ℝ := by
      have hu := (hSol.2 s hs).2.1 0
      change flux (y s) j =
        ⟪phaseEquiv.symm (fluxMap j (coordinates 0 (y s))), phaseEquiv.symm (coordinates 0 (y s))⟫_ℝ
      rw [fluxMap_coordinates j hu, phase_pair_zero (fluxAmp_X0 j hu) hu, flux_eq_pair j hu]
    refine finite_const_on_interval (e := e) (fun s hs => ?_) h0 ht'
    let u := y s
    let v := grad u
    let g := vectorField v
    have hSmooth : SmoothEnergy u := (hSol.2 s hs).2.1
    have hu : X 0 u := hSmooth 0
    have hg : X 0 g := vectorField_X0 (hPath.gradient s).1
    have hd : HasDerivAt P (coordinates 0 g) s := solves_coordinates_hasDerivAt hSol 0 s hs
    have hm : HasDerivAt (fun w => M (P w)) (M (coordinates 0 g)) s :=
      M.hasFDerivAt.comp_hasDerivAt s hd
    have ha : HasDerivAt (fun w => A (P w)) (A (coordinates 0 g)) s :=
      A.hasFDerivAt.comp_hasDerivAt s hd
    have hz : ⟪M (P s), A (coordinates 0 g)⟫_ℝ + ⟪M (coordinates 0 g), A (P s)⟫_ℝ = 0 := by
      change ⟪phaseEquiv.symm (fluxMap j (coordinates 0 u)), phaseEquiv.symm (coordinates 0 g)⟫_ℝ +
        ⟪phaseEquiv.symm (fluxMap j (coordinates 0 g)), phaseEquiv.symm (coordinates 0 u)⟫_ℝ = 0
      have hAxis := finite_translation_pair_zero hF hInv hSmooth (hPath.gradient s).1
        (hPath.gradient s).2 j
      have hmAxis : fluxAmp j g = spatialAxis j v := fluxAmp_vectorField j v
      rw [fluxMap_coordinates j hu, fluxMap_coordinates j hg,
        phase_pair_zero (fluxAmp_X0 j hu) hg, phase_pair_zero (fluxAmp_X0 j hg) hu,
        pair_fluxAmp_swap j u g, hmAxis, pair_re_swap (spatialAxis j v) u,
        spatialAxis_pair_skew j u v, hAxis]
      simp
    have hD := hm.inner ℝ ha
    rw [hz] at hD
    exact hD.hasDerivWithinAt.congr_of_mem hrep hs
  · let e := fun s : ℝ => F (newtonPoint (y s))
    have hzero (s : ℝ) (hs : s ∈ Icc (-T) T) : HasDerivWithinAt e 0 (Icc (-T) T) s := by
      let v := grad (y s)
      have hv : X 2 v := (hPath.gradient s).1
      have hvec : X 2 (vectorField v) := ((hSol.2 s hs).2.2 2).1
      have hd := newton_point_derivative (solves_coordinates_hasDerivAt hSol 2 s hs)
      have he := (hF (newtonPoint (y s))).comp_hasDerivAt_of_eq s hd rfl
      have hz : trialWeakPhasePair (newtonGradient F (newtonPoint (y s)))
          (newtonPoint (vectorField (grad (y s)))) = 0 := by
        rw [← (hPath.gradient s).2, newton_point_eq hv, newton_point_eq hvec,
          trialWeakPhasePair_physical]
        linarith only [vectorField_pair_skew v v]
      rw [hz] at he
      exact he.hasDerivWithinAt
    have hy0 : X 2 (y 0) := (hSol.2 0 h0).1.1
    have hc := SmallBranch.coordinates_congr hy0 (x_of_ae hy0 hSol.1) hSol.1
    have hInit : newtonPoint (y 0) = newtonPoint z := by
      unfold newtonPoint
      rw [hc]
    exact (finite_const_on_interval hzero h0 ht').trans (congrArg F hInit)

end QG.Scalar.Fields
