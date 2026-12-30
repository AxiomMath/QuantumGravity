import QG.Scalar.Scattering.AnnularFrames.CellAnnularCommonMassMeasure
import QG.Scalar.Scattering.AnnularFrames.CellAnnularMassCutOccupations
import QG.Scalar.Scattering.AnnularFrames.CellAnnularSquareDensity
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCommon

/-! Move every physical occupation to the same log-mass and velocity base. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame Canonical.LogMass

open private lpTwoIsometryEquiv from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCommon

variable {c : Constants} {ϑ : Cutoff} {n : ℕ}

theorem occupationCommonVelocityProduct_ac (ϑ : Cutoff) (n : ℕ) :
    occupationCommonVelocityProduct n ≪ occupationVelocityProduct ϑ n := by
  rw [occupationVelocityProduct_eq_withDensity]
  exact withDensity_absolutelyContinuous'
    (ENNReal.measurable_ofReal.comp (((measurable_velocityMassScale ϑ n).comp
      measurable_fst).pow_const 2)).aemeasurable
    (Eventually.of_forall fun z => ENNReal.ofReal_ne_zero_iff.mpr
      (sq_pos_of_pos (velocityMassScale_pos ϑ n z.1)))

theorem occupationVelocityProduct_ac_common (ϑ : Cutoff) (n : ℕ) :
    occupationVelocityProduct ϑ n ≪ occupationCommonVelocityProduct n := by
  rw [occupationVelocityProduct_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

abbrev CommonVelocitySpinAmbient (n : ℕ) :=
  Lp (FixedTotalSpin n) 2 (occupationCommonVelocityProduct n)

private def densityUnitary {μ : Measure (OccupationVelocitySpace n)}
    (h : μ = (occupationCommonVelocityProduct n).withDensity
      (fun z => ENNReal.ofReal (velocityMassScale ϑ n z.1 ^ 2))) :
    Lp (FixedTotalSpin n) 2 μ ≃ₗᵢ[ℂ] CommonVelocitySpinAmbient n := by
  subst μ
  exact l2SquareDensityEquiv (occupationCommonVelocityProduct n) (fun z => velocityMassScale ϑ n z.1)
    ((measurable_velocityMassScale ϑ n).comp measurable_fst) (fun z => velocityMassScale_pos ϑ n z.1)

private theorem ae_densityUnitary {μ : Measure (OccupationVelocitySpace n)}
    (h : μ = (occupationCommonVelocityProduct n).withDensity
      (fun z => ENNReal.ofReal (velocityMassScale ϑ n z.1 ^ 2))) (f : Lp (FixedTotalSpin n) 2 μ) :
    ⇑(densityUnitary h f) =ᵐ[occupationCommonVelocityProduct n]
      fun z => (velocityMassScale ϑ n z.1 : ℂ) • f z := by
  subst μ
  exact ae_l2SquareDensityEquiv _ _ _ _ f

/-- Remove the physical occupation's positive density by its square root. -/
def occupationCommonDensity (ϑ : Cutoff) (n : ℕ) :
    VelocitySpinAmbient ϑ n ≃ₗᵢ[ℂ] CommonVelocitySpinAmbient n :=
  densityUnitary (occupationVelocityProduct_eq_withDensity ϑ n)

theorem ae_occupationCommonDensity (f : VelocitySpinAmbient ϑ n) :
    ⇑(occupationCommonDensity ϑ n f) =ᵐ[occupationCommonVelocityProduct n]
      fun z => (velocityMassScale ϑ n z.1 : ℂ) • f z :=
  ae_densityUnitary (occupationVelocityProduct_eq_withDensity ϑ n) f

theorem velocityPacketPerm_common_measurePreserving (σ : Equiv.Perm (Fin (2+n))) :
    MeasurePreserving (velocityPacketPerm σ) (occupationCommonVelocityProduct n)
      (occupationCommonVelocityProduct n) :=
  (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
    (occupationFibreMeasure_perm_preserving n unitOccupationTotal_future σ))

/-- The screened Bose common carrier is the image of the original rest submodule. -/
def commonVelocityRestSpin (ϑ : Cutoff) (n : ℕ) :
    Submodule ℂ (CommonVelocitySpinAmbient n) :=
  (VelocityRestSpin ϑ n).map (occupationCommonDensity ϑ n).toLinearEquiv.toLinearMap

theorem mem_commonVelocityRestSpin (g : CommonVelocitySpinAmbient n) :
    g ∈ commonVelocityRestSpin ϑ n ↔
      (∀ᵐ z ∂occupationCommonVelocityProduct n, SpinScreened z.2.2 (g z).ofLp) ∧
      ∀ σ : Equiv.Perm (Fin (2+n)), ∀ᵐ z ∂occupationCommonVelocityProduct n,
        ∀ i : Spins (2+n), (g (velocityPacketPerm σ z)).ofLp (i ∘ σ) = (g z).ofLp i := by
  let e := occupationCommonDensity ϑ n
  let f := e.symm g
  have h := ae_occupationCommonDensity f
  change ⇑(e (e.symm g)) =ᵐ[occupationCommonVelocityProduct n] _ at h
  rw [e.apply_symm_apply] at h
  have hm : g ∈ commonVelocityRestSpin ϑ n ↔ f ∈ VelocityRestSpin ϑ n := by
    constructor
    · rintro ⟨w, hw, (hwg : e w = g)⟩
      have he : w = f := e.injective (hwg.trans (e.apply_symm_apply g).symm)
      rwa [he] at hw
    · intro hf
      exact ⟨f, hf, e.apply_symm_apply g⟩
  rw [hm]
  change VelocitySpinValid ϑ (fun z => z.2.2) f ↔ _
  have hn (z : OccupationVelocitySpace n) : (velocityMassScale ϑ n z.1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (velocityMassScale_pos ϑ n z.1).ne'
  constructor
  · intro hf
    constructor
    · filter_upwards [h, (occupationCommonVelocityProduct_ac ϑ n).ae_le hf.1] with z hz hs
      rw [hz, WithLp.ofLp_smul]
      exact spinScreened_const_mul _ hs
    · intro σ
      filter_upwards [h, (velocityPacketPerm_common_measurePreserving σ).quasiMeasurePreserving.ae h,
        (occupationCommonVelocityProduct_ac ϑ n).ae_le (hf.2 σ)] with z hz hp hs i
      rw [hz, hp]
      change (velocityMassScale ϑ n z.1 : ℂ) * (f (velocityPacketPerm σ z)).ofLp (i ∘ σ) =
        (velocityMassScale ϑ n z.1 : ℂ) * (f z).ofLp i
      rw [hs i]
  · intro hg
    constructor
    · apply (occupationVelocityProduct_ac_common ϑ n).ae_le
      filter_upwards [h, hg.1] with z hz hs
      rw [hz, WithLp.ofLp_smul] at hs
      have he := spinScreened_const_mul (velocityMassScale ϑ n z.1 : ℂ)⁻¹ hs
      change SpinScreened z.2.2 ((velocityMassScale ϑ n z.1 : ℂ)⁻¹ •
        ((velocityMassScale ϑ n z.1 : ℂ) • (f z).ofLp)) at he
      rwa [smul_smul, inv_mul_cancel₀ (hn z), one_smul] at he
    · intro σ
      apply (occupationVelocityProduct_ac_common ϑ n).ae_le
      filter_upwards [h, (velocityPacketPerm_common_measurePreserving σ).quasiMeasurePreserving.ae h,
        hg.2 σ] with z hz hp hs i
      have hi := hs i
      rw [hz, hp] at hi
      exact mul_left_cancel₀ (hn z) hi

def velocityRestCommonUnitary (ϑ : Cutoff) (n : ℕ) :
    VelocityRestSpin ϑ n ≃ₗᵢ[ℂ] commonVelocityRestSpin ϑ n :=
  (occupationCommonDensity ϑ n).submoduleMap (VelocityRestSpin ϑ n)

theorem ae_velocityRestCommonUnitary (f : VelocityRestSpin ϑ n) :
    ⇑(velocityRestCommonUnitary ϑ n f).val =ᵐ[occupationCommonVelocityProduct n]
      fun z => (velocityMassScale ϑ n z.1 : ℂ) • f.val z :=
  ae_occupationCommonDensity f.val

theorem velocityRestCommonUnitary_massSupport (f : VelocityRestSpin ϑ n) (massFloor : ℝ) :
    (∀ᵐ z ∂occupationCommonVelocityProduct n,
      ¬ massFloor ≤ massAt ϑ z.1 / c.mass → (velocityRestCommonUnitary ϑ n f).val z = 0) ↔
    (∀ᵐ z ∂occupationVelocityProduct ϑ n,
      ¬ massFloor ≤ massAt ϑ z.1 / c.mass → f.val z = 0) := by
  constructor
  · intro h
    apply (occupationVelocityProduct_ac_common ϑ n).ae_le
    filter_upwards [h, ae_velocityRestCommonUnitary f] with z hz he hm
    have hz' := hz hm
    rw [he] at hz'
    exact (smul_eq_zero.mp hz').resolve_left (Complex.ofReal_ne_zero.mpr
      (velocityMassScale_pos ϑ n z.1).ne')
  · intro h
    filter_upwards [(occupationCommonVelocityProduct_ac ϑ n).ae_le h,
      ae_velocityRestCommonUnitary f] with z hz he hm
    rw [he, hz hm, smul_zero]

abbrev CommonVelocityRestOccupationSum (ϑ : Cutoff) :=
  lp (fun n : ℕ => ↥(commonVelocityRestSpin ϑ n)) 2

/-- The physical mass-cut coordinates with a common log-mass base measure. -/
def massCutCommonCoordinates (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) :
    massCutFock x massFloor →ₗᵢ[ℂ] CommonVelocityRestOccupationSum ϑ :=
  (lpTwoIsometryEquiv (velocityRestCommonUnitary ϑ)).toLinearIsometry.comp
    (massCutFockCoordinates x ϑ hFloor)

theorem massCutCommonCoordinates_apply (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) (v : massCutFock x massFloor) (n : ℕ) :
    massCutCommonCoordinates x ϑ hFloor v n =
      velocityRestCommonUnitary ϑ n (fockVelocityRest x ϑ n v.val) := rfl

theorem massCutCommonCoordinates_range (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) (g : CommonVelocityRestOccupationSum ϑ) :
    (∃ v : massCutFock x massFloor, massCutCommonCoordinates x ϑ hFloor v = g) ↔
      ∀ n, ∀ᵐ z ∂occupationCommonVelocityProduct n,
        ¬ massFloor ≤ massAt ϑ z.1 / c.mass → (g n).val z = 0 := by
  let e := lpTwoIsometryEquiv (velocityRestCommonUnitary ϑ)
  let f := e.symm g
  have he (n : ℕ) : velocityRestCommonUnitary ϑ n (f n) = g n :=
    congrArg (fun u : CommonVelocityRestOccupationSum ϑ => u n) (e.apply_symm_apply g)
  have hG : (∃ v : massCutFock x massFloor, massCutCommonCoordinates x ϑ hFloor v = g) ↔
      ∃ v : massCutFock x massFloor, massCutFockCoordinates x ϑ hFloor v = f := by
    exact exists_congr fun v => (e.toEquiv.eq_symm_apply :
      massCutFockCoordinates x ϑ hFloor v = f ↔ e (massCutFockCoordinates x ϑ hFloor v) = g).symm
  rw [hG, massCutFockCoordinates_range]
  exact forall_congr' fun n => (velocityRestCommonUnitary_massSupport (c := c) (f n)
    massFloor).symm.trans (by rw [he n])

end QG.Scalar.Scattering.AnnularFrame
