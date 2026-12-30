import QG.Scalar.Scattering.AnnularFrames.CellAnnularCommonSections
import QG.Scalar.Scattering.AnnularFrames.CellAnnularOccupationFubini

/-! The full mass-cut Fock space over the common unit-rest coefficient sum. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.LogMass

open private lpTwoIsometryEquiv from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCommon

variable {c : Constants}

abbrev UnitRestCoefficient := FixedTotalOccupationSum (1,0) unitOccupationTotal_future

abbrev MassVelocityRestSections := Lp UnitRestCoefficient 2 velocityMassBaseMeasure

/-- Exchange the occupation sum and the common mass-velocity base integral. -/
def commonRestSections (ϑ : Cutoff) :
    CommonVelocityRestOccupationSum ϑ ≃ₗᵢ[ℂ] MassVelocityRestSections :=
  (lpTwoIsometryEquiv (occupationCommonSections ϑ)).trans (occupationFubini velocityMassBaseMeasure).symm

theorem ae_commonRestSections (ϑ : Cutoff) (f : CommonVelocityRestOccupationSum ϑ) (n : ℕ) :
    ∀ᵐ t ∂velocityMassBaseMeasure,
      (commonRestSections ϑ f t n).val =ᵐ[occupationRestMeasure n] fun q => (f n).val (t.1,t.2,q) := by
  have h := ae_occupationFubini velocityMassBaseMeasure (commonRestSections ϑ f) n
  have he : occupationFubini velocityMassBaseMeasure (commonRestSections ϑ f) n =
      occupationCommonSections ϑ n (f n) :=
    congrArg (fun g : lp (fun i => Lp (UnitRestOccupation i) 2 velocityMassBaseMeasure) 2 => g n)
      ((occupationFubini velocityMassBaseMeasure).apply_symm_apply
        (lpTwoIsometryEquiv (occupationCommonSections ϑ) f))
  rw [he] at h
  filter_upwards [h, ae_occupationCommonSections (f n)] with t ht hr
  rwa [← ht]

theorem commonRestSections_massSupport (ϑ : Cutoff) (f : CommonVelocityRestOccupationSum ϑ)
    (massFloor : ℝ) :
    (∀ᵐ t ∂velocityMassBaseMeasure,
      ¬ massFloor ≤ massAt ϑ t.1 / c.mass → commonRestSections ϑ f t = 0) ↔
    (∀ n, ∀ᵐ z ∂occupationCommonVelocityProduct n,
      ¬ massFloor ≤ massAt ϑ z.1 / c.mass → (f n).val z = 0) := by
  have he (n : ℕ) : occupationFubini velocityMassBaseMeasure (commonRestSections ϑ f) n =
      occupationCommonSections ϑ n (f n) :=
    congrArg (fun g : lp (fun i => Lp (UnitRestOccupation i) 2 velocityMassBaseMeasure) 2 => g n)
      ((occupationFubini velocityMassBaseMeasure).apply_symm_apply
        (lpTwoIsometryEquiv (occupationCommonSections ϑ) f))
  have ha (n : ℕ) : ⇑(occupationCommonSections ϑ n (f n)) =ᵐ[velocityMassBaseMeasure]
      fun t => commonRestSections ϑ f t n := by
    rw [← he]
    exact ae_occupationFubini velocityMassBaseMeasure (commonRestSections ϑ f) n
  constructor
  · intro h n
    apply (occupationCommonSections_massSupport (c := c) (f n) massFloor).mp
    filter_upwards [h, ha n] with t ht hn hm
    rw [hn, ht hm]
    rfl
  · intro h
    have hs (n : ℕ) := (occupationCommonSections_massSupport (c := c) (f n) massFloor).mpr (h n)
    filter_upwards [ae_all_iff.mpr ha, ae_all_iff.mpr hs] with t ht hs hm
    apply lp.ext
    funext n
    exact (ht n).symm.trans (hs n hm)

/-- Isometric coefficient sections of the original positive mass-cut Fock space. -/
def massCutRestSections (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) : massCutFock x massFloor →ₗᵢ[ℂ] MassVelocityRestSections :=
  (commonRestSections ϑ).toLinearIsometry.comp (massCutCommonCoordinates x ϑ hFloor)

theorem ae_massCutRestSections (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) (v : massCutFock x massFloor) (n : ℕ) :
    ∀ᵐ t ∂velocityMassBaseMeasure,
      (massCutRestSections x ϑ hFloor v t n).val =ᵐ[occupationRestMeasure n] fun q =>
        (velocityMassScale ϑ n t.1 : ℂ) • (fockVelocityRest x ϑ n v.val).val (t.1,t.2,q) := by
  have h := ae_velocityRestCommonUnitary (fockVelocityRest x ϑ n v.val)
  have hp := measurePreserving_prodAssoc (volume : Measure ℝ) Canonical.CellFrame.velocityMeasure
    (occupationRestMeasure n)
  have h' := Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae h)
  filter_upwards [ae_commonRestSections ϑ (massCutCommonCoordinates x ϑ hFloor v) n, h'] with t ht hr
  exact ht.trans hr

/-- Every common coefficient section above the original invariant-mass floor
comes from a physical vector in that mass cut. -/
theorem massCutRestSections_range (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) (g : MassVelocityRestSections) :
    (∃ v : massCutFock x massFloor, massCutRestSections x ϑ hFloor v = g) ↔
      ∀ᵐ t ∂velocityMassBaseMeasure, ¬ massFloor ≤ massAt ϑ t.1 / c.mass → g t = 0 := by
  let e := commonRestSections ϑ
  let f := e.symm g
  have hG : (∃ v : massCutFock x massFloor, massCutRestSections x ϑ hFloor v = g) ↔
      ∃ v : massCutFock x massFloor, massCutCommonCoordinates x ϑ hFloor v = f := by
    exact exists_congr fun v => (e.toEquiv.eq_symm_apply :
      massCutCommonCoordinates x ϑ hFloor v = f ↔ e (massCutCommonCoordinates x ϑ hFloor v) = g).symm
  rw [hG, massCutCommonCoordinates_range, ← commonRestSections_massSupport (c := c), e.apply_symm_apply]

/-- The closed subspace of common sections supported at the original mass floor. -/
def massSupportedRestSections (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) : Submodule ℂ MassVelocityRestSections :=
  (massCutRestSections x ϑ hFloor).toLinearMap.range

theorem mem_massSupportedRestSections (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) (g : MassVelocityRestSections) :
    g ∈ massSupportedRestSections x ϑ hFloor ↔
      ∀ᵐ t ∂velocityMassBaseMeasure, ¬ massFloor ≤ massAt ϑ t.1 / c.mass → g t = 0 :=
  massCutRestSections_range x ϑ hFloor g

theorem isClosed_massSupportedRestSections (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) : IsClosed (massSupportedRestSections x ϑ hFloor : Set MassVelocityRestSections) := by
  let : CompleteSpace (massCutFock x massFloor) := (isClosed_massCutFock x massFloor).completeSpace_coe
  exact (massCutRestSections x ϑ hFloor).isometry.antilipschitzWith.isClosed_range
    (massCutRestSections x ϑ hFloor).isometry.uniformContinuous

/-- The onto mass-cut spectral coordinates before the three-particle comparison. -/
def massCutRestUnitary (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) : massCutFock x massFloor ≃ₗᵢ[ℂ] massSupportedRestSections x ϑ hFloor :=
  (massCutRestSections x ϑ hFloor).equivRange

end QG.Scalar.Scattering.AnnularFrame
