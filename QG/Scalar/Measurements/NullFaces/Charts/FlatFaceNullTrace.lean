import QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarExtension
import QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarRead
import QG.Scalar.Measurements.NullFaces.Charts.FlatDiamondGreen
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceCommonMove

/-! Assemble the actual flat face profile from one common Bondi move. -/

noncomputable section

open Set
open QG.ScalarModel
open QG.ScalarModel.Null (Harmonics ModeIndex Profile Completion Seed movePoints tensorT)
open QG.Canonical.Null (Diamond Bondi polarGauge NullData polarProfile
  oddProfile rawEven evenData completeIn)

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}

/-- Once one common regular Bondi move is supplied for the causal
difference, the vacuum odd, polar, and scalar reads satisfy the literal
canonical `NullData` on the original affine interval. -/
theorem SeedDiamondRawInputs.vacuum_NullData_of_Bondi
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ H : Harmonics, ∃ F : Profile, NullData D H false (A-R) F := by
  classical
  intro D J R A hR hA ξ v hGauge hBondi H
  have hGeometry := P.vacuum_face hχ hz
  have hAff (r : ℝ) (hr : r ∈ Ioc 0 D.rim) : D.affine r = r :=
    (hGeometry.incoming r (hGeometry.rim ▸ Ioc_subset_Icc_self hr)).2.2.2.2
  have hMode (j : ModeIndex) : ∃ f : ℝ → ℝ,
      (j.type = .odd → ∀ r ∈ Ioc 0 D.rim, f (D.affine r) = oddProfile D H (A-R).1 j r) ∧
      (j.type ≠ .odd → if 2 ≤ j.degree then polarProfile D H v j f
        else ∀ r ∈ Ioc 0 D.rim, f (D.affine r) = rawEven D H v j r 1 / Real.sqrt c.hbar) := by
    by_cases ho : j.type = .odd
    · exact ⟨oddProfile D H (A-R).1 j, fun _ r hr => by rw [hAff r hr],
        fun h => (h ho).elim⟩
    · by_cases hj : 2 ≤ j.degree
      · obtain ⟨Y,hY,hY₀,_,hRaw⟩ := P.vacuum_rawEven_extension hχ hz hR hA hGauge H j hj
        have hProfile := P.vacuum_polarRead_tensorT hχ hz H v j hj Y hY hY₀ hRaw
        refine ⟨fun r => (if j.type = .polar then tensorT Y r else rawEven D H v j r 1) /
          Real.sqrt c.hbar, fun h => (ho h).elim, fun _ => ?_⟩
        rw [ite_eq_left hj]
        exact hProfile
      · refine ⟨fun r => rawEven D H v j r 1 / Real.sqrt c.hbar,
          fun h => (ho h).elim, fun _ => ?_⟩
        rw [ite_eq_right hj]
        intro r hr
        rw [hAff r hr]
  choose F hF using hMode
  refine ⟨F,fun j hj => (hF j).1 hj,ξ,hGauge,hBondi,?_⟩
  intro j hj
  exact (hF j).2 hj

/-- The exact signed branches and one common regular Bondi move give
the Green and null-data conjuncts for the original complete source. -/
theorem SeedDiamondRawInputs.vacuum_signedNullData_of_Bondi
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ (J : Source), completeIn D J →
      (∀ R A, Green c D.g D.field D.slab J R true → Green c D.g D.field D.slab J A false →
        ∃ ξ : Four → Four, let v := movePoints D.g D.field (A-R) ξ
          polarGauge D.q D.patch ξ v ∧ Bondi D v.1) →
      ∀ H : Harmonics, ∃ R A F,
        Green c D.g D.field D.slab J R true ∧ Green c D.g D.field D.slab J A false ∧
          NullData D H false (A-R) F := by
  intro D J hJ hMove H
  obtain ⟨R,A,hR,hA⟩ := P.vacuum_signedGreen hχ hz J hJ.1
  obtain ⟨ξ,hg,hB⟩ := hMove R A hR hA
  obtain ⟨F,hF⟩ := P.vacuum_NullData_of_Bondi hχ hz hR hA (ξ := ξ) hg hB H
  exact ⟨R,A,F,hR,hA,hF⟩

/-- One signed Green pair and one regular Bondi move serve every harmonic
system for the original complete source. -/
theorem SeedDiamondRawInputs.vacuum_signedNullData
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ (J : Source), completeIn D J →
      ∃ (R A : Source) (ξ : Four → Four),
        Green c D.g D.field D.slab J R true ∧ Green c D.g D.field D.slab J A false ∧
        let v := movePoints D.g D.field (A-R) ξ
        polarGauge D.q D.patch ξ v ∧ Bondi D v.1 ∧
        ∀ H : Harmonics, ∃ F : Profile, NullData D H false (A-R) F := by
  intro D J hJ
  obtain ⟨R,A,hR,hA⟩ := P.vacuum_signedGreen hχ hz J hJ.1
  obtain ⟨ξ,_,_,hGauge,hBondi,_⟩ := P.vacuum_signedGreen_bondiMove hχ hz hR hA
  exact ⟨R,A,ξ,hR,hA,hGauge,hBondi,
    fun H => P.vacuum_NullData_of_Bondi hχ hz hR hA (ξ := ξ) hGauge hBondi H⟩

end QG.Scalar.Laboratory
