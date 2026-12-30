import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceBall
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceEquation
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceRegular
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceSix

/-! `sp:II:dy:fit-theorem`. The reference equation at an arbitrary smooth positive restart,
on a closed interval inside the existence time. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering
open QG.Scalar.Geometry (lower_X)
open QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- The common signed reference, including the two strict margins for
the exterior and the energy interval of the moving list. -/
structure OrbitReference (c : Constants) (a r T : ℝ) (u : Amp) (q : ℝ → Amp) : Prop where
  orbit : NewtonOrbit c r T q
  initial : q 0 =ᵐ[volume] newtonStrongCentre c u
  positive : 0 < normAmp (newtonStrongCentre c u)^2
  collar : ∀ s, |s| ≤ T →
    let d := normAmp (newtonStrongCentre c u)^2
    normAmp (q s)^2 ∈ Icc (127/128*d) (129/128*d)
  strict : ∀ s, |s| ≤ T → xNorm 2 (q s) < Real.sqrt (c.mass*a)/(4*(1+c.length^2))
  six : ∀ s, |s| ≤ T → xNorm 6 (q s) ≤ r/2
  continuous : ContinuousOn (newtonPoint ∘ q) (Icc (-T) T)
  compact : IsCompact (ampLp '' (q '' Icc (-T) T))
  orders : ∀ m, ∃ B ≥ (0:ℝ), ∀ s ∈ Icc (-T) T, xNorm m (q s) ≤ B
  scale : NewtonScaledReference c a (4*Real.sqrt (c.mass*a)) ((einsteinStationary c).E u)
    ((newtonPoint ∘ q) '' Icc (-T) T)

theorem orbit_reference_interval {c : Constants} {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {a b₀ r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 b₀)
    (hCap : 3 * Real.sqrt (c.mass*(2*a)) <
      min (einsteinStationary c).radius (newton_scaled_gradient c).choose) :
    ∃ δ > (0:ℝ), ∀ {u : Amp} {T : ℝ}, SmoothEnergy u → 0 < xNorm 6 u → xNorm 6 u ≤ δ →
      0 ≤ T → T < D.e.time / xNorm 6 u →
        OrbitReference c a r T u (fun s => newtonStrongCentre c (D.e.flow u s)) := by
  obtain ⟨d₁,hd₁,point⟩ := orbit_reference_ball D.e ha hr hSmall hCap
  obtain ⟨d₂,hd₂,equation⟩ := orbit_reference_equation D.e
  obtain ⟨d₃,hd₃,six⟩ := orbit_reference_six c (half_pos hr)
  have hB := D.e.positive.2.2.2.1
  have hBpos := zero_lt_one.trans_le hB
  let d := min (min d₁ d₃) (d₂/2)
  refine ⟨min D.e.small (d / D.e.bound),
    lt_min D.e.positive.2.1 (div_pos (lt_min (lt_min hd₁ hd₃) (half_pos hd₂)) hBpos),?_⟩
  intro u T hu hpos hSize hT ht
  let v := D.e.flow u
  let q s := newtonStrongCentre c (v s)
  have hδ : xNorm 6 u ∈ Ioc 0 D.e.small := ⟨hpos,hSize.trans (min_le_left _ _)⟩
  have hBound : D.e.bound * xNorm 6 u ≤ d :=
    (le_div_iff₀' hBpos).mp (hSize.trans (min_le_right _ _))
  have hInit := point hu ((le_mul_of_one_le_left hpos.le hB).trans
    (hBound.trans ((min_le_left _ _).trans (min_le_left _ _))))
  obtain ⟨sol,_,conserved⟩ := D.e.evolution u _ hu le_rfl hδ
  have smooth (s : ℝ) (hs : |s| ≤ T) : SmoothEnergy (v s) :=
    (sol.2 s (abs_le.mp (hs.trans ht.le))).2.1
  have size (s : ℝ) (hs : |s| ≤ T) : xNorm 6 (v s) ≤ d :=
    (conserved s (hs.trans ht.le)).1.trans hBound
  have state (s : ℝ) (hs : |s| ≤ T) : OrbitReferencePoint D.e a r (v s) :=
    point (smooth s hs) ((size s hs).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have energy (s : ℝ) (hs : |s| ≤ T) : D.e.E (v s) = D.e.E u :=
    (conserved s (hs.trans ht.le)).2.1
  obtain ⟨hc,hco,⟨V,hV,hSpeed⟩,hOrders⟩ := orbit_reference_regular D hu le_rfl hδ ht
  obtain ⟨B,hB',hSix⟩ := hOrders 6
  refine ⟨⟨hT,fun s h => newton_centre_smooth c (smooth s h),fun s h => (state s h).small,
    ⟨B,hB',fun s h => hSix s (abs_le.mp h)⟩,V,hV,?_⟩,?_,hInit.incident hu hpos,
    fun s h => hInit.collar (state s h) (energy s h),fun s h => (state s h).strict,
    fun s h => six (smooth s h) ((size s h).trans ((min_le_left _ _).trans (min_le_right _ _))),
    hc,hco,hOrders,?_⟩
  · intro s hs
    have hSmall' := ((lower_X (by decide : 2 ≤ 6) (smooth s hs 6)).2.trans
      ((size s hs).trans (min_le_right _ _))).trans_lt (half_lt_self hd₂)
    exact ⟨(state s hs).gradient,hSpeed s (abs_le.mp hs),
      equation hu le_rfl hδ (hs.trans_lt ht) hSmall'⟩
  · have eq := Canonical.SmallBranch.coordinates_congr (smooth 0 (abs_zero.le.trans hT) 2)
      (hu 2) sol.1
    change newtonStrongCentre c (v 0) =ᵐ[volume] newtonStrongCentre c u
    unfold newtonStrongCentre
    rw [eq]
    exact sol.1.add EventuallyEq.rfl
  · rintro _ ⟨s,hs,rfl⟩
    have h := (state s (abs_le.mpr hs)).scale
    rw [energy s (abs_le.mpr hs),hInit.energy] at h
    exact h (newtonPoint (q s)) (mem_singleton _)

end QG.Scalar.Dynamics.Einstein
