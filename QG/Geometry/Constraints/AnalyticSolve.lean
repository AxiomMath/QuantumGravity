import QG.Geometry.Constraints.Inversion

/-! A local analytic fixed point obtained by inverting the residual map. -/

noncomputable section

open Filter
open scoped Topology
namespace QG.Geometry

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- An analytic map with zero value and derivative at the origin has a locally unique
analytic fixed point in its second variable. -/
theorem analytic_fixed_point {F : X × Y → Y} (ha : AnalyticAt ℝ F 0) (h0 : F 0 = 0)
    (hd : HasFDerivAt F (0 : X × Y →L[ℝ] Y) 0) :
    ∃ w : X → Y, w 0 = 0 ∧ AnalyticAt ℝ w 0 ∧
      (∀ᶠ z in 𝓝 0, F (z, w z) = w z) ∧
      ∀ᶠ p : X × Y in 𝓝 0, F p = p.2 → p.2 = w p.1 := by
  let G (p : X × Y) : X × Y := (p.1, p.2 - F p)
  let i : (X × Y) ≃L[ℝ] (X × Y) := ContinuousLinearEquiv.refl ℝ (X × Y)
  let j : Y →L[ℝ] X × Y := ContinuousLinearMap.inr ℝ X Y
  let ℓ : X →L[ℝ] X × Y := ContinuousLinearMap.inl ℝ X Y
  have hG0 : G 0 = 0 := by simp [G, h0]
  have hGa : AnalyticAt ℝ G 0 :=
    analyticAt_fst.prod (analyticAt_snd.sub ha)
  have hGd : HasFDerivAt G i.toContinuousLinearMap 0 := by
    have h := (ContinuousLinearMap.id ℝ (X × Y)).hasFDerivAt.sub
      (j.hasFDerivAt.comp (0 : X × Y) hd)
    have hEq : (fun p : X × Y => p - j (F p)) = G := by
      funext p
      change (p.1 - 0, p.2 - F p) = (p.1, p.2 - F p)
      rw [sub_zero]
    change HasFDerivAt (fun p => p - j (F p)) _ _ at h
    rw [hEq] at h
    simpa [i] using h
  obtain ⟨R, hinv, hinv0, _, hleft, hright⟩ := analytic_inverse hGa hGd
  rw [hG0] at hinv hinv0 hright
  let w (z : X) : Y := (R (ℓ z)).2
  refine ⟨w, by simp [w, hinv0], ?_, ?_, ?_⟩
  · have hℓ : AnalyticAt ℝ ℓ 0 := ℓ.analyticAt 0
    have hcomp : AnalyticAt ℝ (R ∘ ℓ) 0 :=
      hinv.comp_of_eq hℓ (map_zero ℓ)
    exact analyticAt_snd.comp hcomp
  · have hℓ : Tendsto ℓ (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using (ℓ.continuous.continuousAt (x := 0)).tendsto
    filter_upwards [hℓ.eventually hright] with z hz
    let p := R (ℓ z)
    have hz' : G p = (z, 0) := hz
    have hfirst : p.1 = z := congrArg Prod.fst hz'
    have hsecond : p.2 - F p = 0 := congrArg Prod.snd hz'
    change F (z, p.2) = p.2
    rw [← hfirst]
    exact (sub_eq_zero.mp hsecond).symm
  · filter_upwards [hleft] with p hp hpF
    have hGp : G p = (p.1, 0) := by simp [G, hpF]
    rw [hGp] at hp
    exact (congrArg Prod.snd hp).symm

end QG.Geometry
