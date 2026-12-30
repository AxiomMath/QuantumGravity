import QG.Scalar.Measurements.NullFaces.Charts.FacePolarRadialRead
import QG.Scalar.Measurements.NullFaces.Charts.SeedLowFaceInverse

/-! Signed Volterra reconstruction of the two high polar orbit coordinates. -/

noncomputable section

open Filter MeasureTheory Set Matrix QG.Canonical.Null
open QG.ScalarModel (Constants Realized Label Test)
open QG.ScalarModel.Null (Block2 Completion Duo ModeIndex Param Seed angular)
open scoped ContDiff Interval Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private lowCut_integral_smooth lowCut_integral_zero from QG.Scalar.Measurements.NullFaces.Charts.SeedLowVolterra

private theorem polarCut_smooth_mulVec {A : ℝ → Block2} {v : ℝ → Duo} {r : ℝ}
    (hA : ContDiffAt ℝ ∞ A r) (hv : ContDiffAt ℝ ∞ v r) :
    ContDiffAt ℝ ∞ (fun s => (A s).mulVec (v s)) r := by
  apply contDiffAt_pi.mpr
  intro i
  let E : Block2 ≃L[ℝ] (Fin 2 → Fin 2 → ℝ) := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  have hCoord : ContDiffAt ℝ ∞ (fun s i j => A s i j) r := E.contDiff.contDiffAt.comp r hA
  have hArow := contDiffAt_pi.mp (contDiffAt_pi.mp hCoord i)
  change ContDiffAt ℝ ∞ (fun s => ∑ j : Fin 2, A s i j * v s j) r
  exact ContDiffAt.sum fun j _ => (hArow j).mul (contDiffAt_pi.mp hv j)

/-- The original triangular gauge equation has an explicit vertex-normalized
solution on the signed radial interval. A homogeneous target germ leaves
only the original connection in the gauge equation. -/
theorem polarCut_orbit_primitives {R : ℝ} (hR : 0 < R) {P : ℝ → Block2} {m : ℝ → ℝ}
    {T : ℝ → Duo} (hP : ∀ r ∈ Ioc 0 R, ContDiffAt ℝ ∞ P r)
    (hm : ∀ r ∈ Ioc 0 R, ContDiffAt ℝ ∞ m r) (hT₀ : T =ᶠ[𝓝 0] 0)
    (hT : ∀ r ∈ Ioc 0 R, ContDiffAt ℝ ∞ T r) :
    let G s := (P s).mulVec (deriv T s)
    let t₂ r := ∫ s in (0 : ℝ)..r, G s 1
    let t₁ r := ∫ s in (0 : ℝ)..r, m s * t₂ s + G s 0
    let t : ℝ → Duo := fun s => ![t₁ s,t₂ s]
    t =ᶠ[𝓝 0] 0 ∧ ∀ r ∈ Ioc 0 R,
      let J : Block2 := !![0,m r;0,0]
      ContDiffAt ℝ ∞ t r ∧ HasDerivAt t (J.mulVec (t r) + (P r).mulVec (deriv T r)) r ∧
        (T =ᶠ[𝓝 r] 0 → HasDerivAt t (J.mulVec (t r)) r) := by
  intro G t₂ t₁ t
  have hZero : G =ᶠ[𝓝 0] 0 := by
    have h := hT₀.deriv
    filter_upwards [h] with r hr
    have h' : deriv T r = 0 := by simpa using hr
    simp [G,h']
  have hGC (r : ℝ) (hr : r ∈ Ioc 0 R) : ContDiffAt ℝ ∞ G r :=
    polarCut_smooth_mulVec (hP r hr) ((hT r hr).derivWithin (m := ∞) (by simp))
  let g₂ r := G r 1
  have hg₂ := hZero.mono fun r hr => congrFun hr 1
  have hg₂C (r : ℝ) (hr : r ∈ Icc 0 R) : ContDiffAt ℝ ∞ g₂ r := by
    rcases hr.1.eq_or_lt with h | h
    · subst r
      exact contDiffAt_const.congr_of_eventuallyEq hg₂
    exact contDiffAt_pi.mp (hGC r ⟨h,hr.2⟩) 1
  have ht₂ := lowCut_integral_smooth hR hg₂C
  have ht₂₀ : t₂ =ᶠ[𝓝 0] 0 := lowCut_integral_zero hg₂
  let g₁ r := m r * t₂ r + G r 0
  have hg₁ : g₁ =ᶠ[𝓝 0] 0 := (hZero.and ht₂₀).mono fun r hr => by simp [g₁,hr.1,hr.2]
  have hg₁C (r : ℝ) (hr : r ∈ Icc 0 R) : ContDiffAt ℝ ∞ g₁ r := by
    rcases hr.1.eq_or_lt with h | h
    · subst r
      exact contDiffAt_const.congr_of_eventuallyEq hg₁
    exact ((hm r ⟨h,hr.2⟩).mul (ht₂ r hr).1).add (contDiffAt_pi.mp (hGC r ⟨h,hr.2⟩) 0)
  have ht₁ := lowCut_integral_smooth hR hg₁C
  have ht₁₀ : t₁ =ᶠ[𝓝 0] 0 := lowCut_integral_zero hg₁
  refine ⟨(ht₁₀.and ht₂₀).mono (fun r h => by ext i; fin_cases i <;> simp [t,h.1,h.2]), ?_⟩
  intro r hr J
  have hr' := Ioc_subset_Icc_self hr
  have htC : ContDiffAt ℝ ∞ t r := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact (ht₁ r hr').1
    · exact (ht₂ r hr').1
  have htD : HasDerivAt t (J.mulVec (t r) + G r) r := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [J, t, g₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using (ht₁ r hr').2
    · simpa [J, t, g₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (ht₂ r hr').2
  refine ⟨htC,htD,?_⟩
  intro hNear
  have hD : deriv T r = 0 := by simpa using hNear.deriv.eq_of_nhds
  simpa [G,hD] using htD

/-- Vertex-normalized reconstruction for the original triangular gauge
system, with the explicit orbit supplied by `polarCut_orbit_primitives`. -/
theorem polarCut_orbit_inverse {R : ℝ} (hR : 0 < R) {P : ℝ → Block2} {m : ℝ → ℝ}
    {T : ℝ → Duo} (hP : ∀ r ∈ Ioc 0 R, ContDiffAt ℝ ∞ P r)
    (hm : ∀ r ∈ Ioc 0 R, ContDiffAt ℝ ∞ m r) (hT₀ : T =ᶠ[𝓝 0] 0)
    (hT : ∀ r ∈ Ioc 0 R, ContDiffAt ℝ ∞ T r) :
    ∃ t : ℝ → Duo, t =ᶠ[𝓝 0] 0 ∧ ∀ r ∈ Ioc 0 R,
      let J : Block2 := !![0,m r;0,0]
      ContDiffAt ℝ ∞ t r ∧ HasDerivAt t (J.mulVec (t r) + (P r).mulVec (deriv T r)) r ∧
        (T =ᶠ[𝓝 r] 0 → HasDerivAt t (J.mulVec (t r)) r) :=
  ⟨_, polarCut_orbit_primitives hR hP hm hT₀ hT⟩

end QG.Scalar.Laboratory
