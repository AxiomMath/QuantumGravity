import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLocal
import QG.Scalar.Measurements.NullFaces.Charts.FaceWardCurvedRim

/-! The complete signed Green source leaves a pure Lie collar on the curved rim. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap movePoints lie)
open QG.Canonical.Null (completeIn rimSphere)
open scoped Topology ContDiff

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- In one open quotient collar about the original rim, the metric and
scalar of the moved pair are the Lie variation of the same displacement. -/
theorem SeedDiamondRawInputs.signedGreen_rimLie
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ ξ : Four → Four,
      let v := movePoints D.g D.field (A-R) ξ
      ∀ᶠ a : QuotientPoint in 𝓝 (0,D.rim), a ∈ D.patch ∧ ∀ n : Angle,
        let p := radialMap D.q a n.val
        v.1 p = lie D.g ξ p ∧ v.2 p = fderiv ℝ D.field p (ξ p) := by
  intro D J R A hJ hR hA ξ v
  have hr : D.rim ∈ Ioc 0 D.rim := ⟨P.rim_pos,le_rfl⟩
  have hp := D.chart.2.1 hr
  have hN := D.chart.1.mem_nhds hp
  have hQ := ((D.chart.2.2.1 0).1.contDiffAt hN).continuousAt
  obtain ⟨W,hW,hRim,hZero,_⟩ := faceWard_seedGreenDifference_rim P hχ hz hJ hR hA
  let F (p : QuotientPoint × Angle) := radialMap D.q p.1 p.2.val
  have hF (n : Angle) : ContinuousAt F ((0,D.rim),n) := by
    have hq := hQ.comp (f := Prod.fst) (x := ((0,D.rim),n)) continuous_fst.continuousAt
    have hn : ContinuousAt (fun p : QuotientPoint × Angle => p.2.val) ((0,D.rim),n) :=
      (continuous_subtype_val.comp continuous_snd).continuousAt
    exact hq.fst.prodMk (hq.snd.smul hn)
  have hSub : ({(0,D.rim)} : Set QuotientPoint) ×ˢ (univ : Set Angle) ⊆ interior (F ⁻¹' W) := by
    rintro ⟨a,n⟩ ⟨ha,_⟩
    have he : a = (0,D.rim) := ha
    subst a
    have hp : F ((0,D.rim),n) ∈ rimSphere b := by
      have hn := mem_sphere_zero_iff_norm.mp n.property
      rw [show F ((0,D.rim),n) = (0,b • n.val) by simp [F,radialMap,D.ends.2.2.2]]
      exact ⟨rfl,by rw [norm_smul,Real.norm_eq_abs,abs_of_pos P.radius_pos,hn,mul_one]⟩
    exact mem_interior_iff_mem_nhds.mpr ((hF n).preimage_mem_nhds (hW.mem_nhds (hRim hp)))
  have hAngle : IsCompact (univ : Set Angle) := by
    let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
    exact isCompact_univ
  obtain ⟨O,S,hO,_,hO₀,hS,hOS⟩ :=
    generalized_tube_lemma isCompact_singleton hAngle isOpen_interior hSub
  filter_upwards [hN,hO.mem_nhds (hO₀ rfl)] with a ha haO
  refine ⟨ha,fun n => ?_⟩
  have hFW : F (a,n) ∈ W := show (a,n) ∈ F ⁻¹' W from interior_subset (hOS ⟨haO,hS (mem_univ n)⟩)
  have hZ := hZero _ hFW
  change (A-R).1 (F (a,n)) + lie D.g ξ (F (a,n)) = _ ∧
    (A-R).2 (F (a,n)) + fderiv ℝ D.field (F (a,n)) (ξ (F (a,n))) = _
  simp only [hZ.1,hZ.2,zero_add]
  exact ⟨rfl,rfl⟩

end QG.Scalar.Laboratory
