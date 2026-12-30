import QG.Scalar.Scattering.AnnularFrames.CellAnnularMassCutRestSections

/-! Physical occupation three over the common log-mass and total-velocity measure. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame Canonical.LogMass

open private numberAt_charge_commute from QG.Scalar.Scattering.AnnularFrames.CellAnnularInjection
open private fockVelocityRest_eq_of_wave from QG.Scalar.Scattering.AnnularFrames.CellAnnularMassCutOccupations
open private lpTwoIsometryEquiv from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCommon

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {c : Constants}

abbrev TripleMassSections := Lp (UnitRestOccupation 1) 2 velocityMassBaseMeasure

/-- Projection onto occupation three within the physical mass cut. -/
def massCutFockNumberThree (x : Realized c) (massFloor : ℝ)
    (v : massCutFock x massFloor) : massCutFock x massFloor := by
  refine ⟨numberAt x 3 v.val, ?_⟩
  have h := DFunLike.congr_fun (numberAt_charge_commute x 3 (massEvent (c := c) massFloor)
    (massEvent_measurable (c := c) massFloor)).eq v.val
  change numberAt x 3 (massCut x massFloor v.val) = massCut x massFloor (numberAt x 3 v.val) at h
  change massCut x massFloor (numberAt x 3 v.val) = _
  exact h.symm.trans (congrArg (numberAt x 3) v.prop)

private theorem fockVelocityRest_numberThree_self (x : Realized c) (ϑ : Cutoff) (v : x.H.E) :
    fockVelocityRest x ϑ 1 (numberAt x 3 v) = fockVelocityRest x ϑ 1 v := by
  apply fockVelocityRest_eq_of_wave
  filter_upwards [x.F.count {(3 : ℝ)} (measurableSet_singleton _) 3 v] with k hk
  simpa [numberAt] using hk

private theorem fockVelocityRest_numberThree_ne (x : Realized c) (ϑ : Cutoff) (v : x.H.E)
    {n : ℕ} (hn : n ≠ 1) : fockVelocityRest x ϑ n (numberAt x 3 v) = 0 := by
  rw [← (fockVelocityRest x ϑ n).map_zero]
  apply fockVelocityRest_eq_of_wave
  have hcℕ : 2 + n ≠ 3 := by omega
  have hc : (2 + (n : ℝ)) ≠ 3 := by exact_mod_cast hcℕ
  have hz := fock_wave_sub x.F (2+n) v v
  rw [sub_self] at hz
  filter_upwards [x.F.count {(3 : ℝ)} (measurableSet_singleton _) (2+n) v, hz] with k hk hz
  simp only [Set.mem_singleton_iff, Nat.cast_add, Nat.cast_ofNat, ite_eq_right hc] at hk
  rw [hz, sub_self]
  exact hk

private abbrev MassOccupationFibre (n : ℕ) : Type := Lp (UnitRestOccupation n) 2 velocityMassBaseMeasure
private abbrev MassOccupationSections := ↥(lp MassOccupationFibre 2)

private theorem occupationFubini_massCutRestSections (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) (v : massCutFock x massFloor) (n : ℕ) :
    occupationFubini velocityMassBaseMeasure (massCutRestSections x ϑ hFloor v) n =
      occupationCommonSections ϑ n (massCutCommonCoordinates x ϑ hFloor v n) := by
  let e := occupationFubini (E := UnitRestOccupation) velocityMassBaseMeasure
  let f : MassOccupationSections := lpTwoIsometryEquiv (occupationCommonSections ϑ)
    (massCutCommonCoordinates x ϑ hFloor v)
  exact congrArg (fun w : MassOccupationSections => w n) (e.apply_symm_apply f)

/-- The physical third-occupation coordinate as a bounded linear map on the original mass cut. -/
def tripleMassSections (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) : massCutFock x massFloor →L[ℂ] TripleMassSections :=
  (lp.evalCLM ℂ (fun n => Lp (UnitRestOccupation n) 2 velocityMassBaseMeasure) 2 1).comp
    ((occupationFubini velocityMassBaseMeasure).toLinearIsometry.toContinuousLinearMap.comp
      (massCutRestSections x ϑ hFloor).toContinuousLinearMap)

theorem ae_tripleMassSections (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) (v : massCutFock x massFloor) :
    ⇑(tripleMassSections x ϑ hFloor v) =ᵐ[velocityMassBaseMeasure]
      fun t => massCutRestSections x ϑ hFloor v t 1 :=
  ae_occupationFubini velocityMassBaseMeasure (massCutRestSections x ϑ hFloor v) 1

theorem massCutRestSections_numberThree_coordinates (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) (v : massCutFock x massFloor) :
    occupationFubini velocityMassBaseMeasure (massCutRestSections x ϑ hFloor
      (massCutFockNumberThree x massFloor v)) =
        lp.single (E := fun n => Lp (UnitRestOccupation n) 2 velocityMassBaseMeasure) 2 1
          (tripleMassSections x ϑ hFloor v) := by
  apply lp.ext
  funext n
  rw [occupationFubini_massCutRestSections, massCutCommonCoordinates_apply]
  by_cases hn : n = 1
  · subst n
    rw [lp.single_apply_self]
    change occupationCommonSections ϑ 1 (velocityRestCommonUnitary ϑ 1
      (fockVelocityRest x ϑ 1 (numberAt x 3 v.val))) = _
    rw [fockVelocityRest_numberThree_self]
    exact (occupationFubini_massCutRestSections x ϑ hFloor v 1).symm
  · rw [lp.single_apply_ne _ _ _ hn]
    change occupationCommonSections ϑ n (velocityRestCommonUnitary ϑ n
      (fockVelocityRest x ϑ n (numberAt x 3 v.val))) = 0
    rw [fockVelocityRest_numberThree_ne x ϑ v.val hn, (velocityRestCommonUnitary ϑ n).map_zero]
    exact (occupationCommonSections ϑ n).map_zero

/-- The third-occupation coordinate has exactly the physical projected norm. -/
theorem tripleMassSections_norm (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) (v : massCutFock x massFloor) :
    ‖tripleMassSections x ϑ hFloor v‖ = ‖numberAt x 3 v.val‖ := by
  let F := occupationFubini (E := UnitRestOccupation) velocityMassBaseMeasure
  let w := massCutFockNumberThree x massFloor v
  have h := congrArg norm (massCutRestSections_numberThree_coordinates x ϑ hFloor v)
  change ‖F (massCutRestSections x ϑ hFloor w)‖ = _ at h
  rw [F.norm_map, (massCutRestSections x ϑ hFloor).norm_map,
    lp.norm_single (p := 2) (by norm_num)] at h
  exact h.symm

/-- Every third-occupation section supported on the physical mass floor is attained. -/
theorem tripleMassSections_range (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) (g : TripleMassSections) :
    (∃ v : massCutFock x massFloor, tripleMassSections x ϑ hFloor v = g) ↔
      ∀ᵐ t ∂velocityMassBaseMeasure, ¬ massFloor ≤ massAt ϑ t.1 / c.mass → g t = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    have hs := (massCutRestSections_range x ϑ hFloor _).mp ⟨v, rfl⟩
    filter_upwards [hs, ae_tripleMassSections x ϑ hFloor v] with t hs he hm
    rw [he, hs hm]
    rfl
  · intro hg
    let F := occupationFubini (E := UnitRestOccupation) velocityMassBaseMeasure
    let z : MassOccupationSections := lp.single 2 1 g
    let G := F.symm z
    have hz : F G = z := F.apply_symm_apply z
    have hc (n : ℕ) : ⇑(z n) =ᵐ[velocityMassBaseMeasure] fun t => G t n := by
      have h := ae_occupationFubini velocityMassBaseMeasure G n
      rwa [hz] at h
    have hsupport (n : ℕ) : ∀ᵐ t ∂velocityMassBaseMeasure,
        ¬ massFloor ≤ massAt ϑ t.1 / c.mass → G t n = 0 := by
      by_cases hn : n = 1
      · subst n
        have hh := hc 1
        change ⇑(lp.single (E := MassOccupationFibre) 2 1 g 1 : TripleMassSections) =ᵐ[velocityMassBaseMeasure] _ at hh
        rw [lp.single_apply_self] at hh
        filter_upwards [hh, hg] with t ht hm hf
        exact ht.symm.trans (hm hf)
      · have hh := hc n
        change ⇑(lp.single (E := MassOccupationFibre) 2 1 g n : MassOccupationFibre n) =ᵐ[velocityMassBaseMeasure] _ at hh
        rw [lp.single_apply_ne _ _ _ hn] at hh
        filter_upwards [hh, Lp.coeFn_zero (UnitRestOccupation n) 2 velocityMassBaseMeasure] with t ht hzero _
        exact ht.symm.trans hzero
    have hs : ∀ᵐ t ∂velocityMassBaseMeasure, ¬ massFloor ≤ massAt ϑ t.1 / c.mass → G t = 0 := by
      filter_upwards [ae_all_iff.mpr hsupport] with t ht hm
      exact lp.ext (funext fun n => ht n hm)
    obtain ⟨v, hv⟩ := (massCutRestSections_range x ϑ hFloor G).mpr hs
    refine ⟨v, ?_⟩
    change F (massCutRestSections x ϑ hFloor v) 1 = g
    rw [hv, hz]
    exact lp.single_apply_self (E := MassOccupationFibre) 2 1 g

end QG.Scalar.Scattering.AnnularFrame
