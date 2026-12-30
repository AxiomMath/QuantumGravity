import QG.Scalar.Scattering.AnnularFrames.CellAnnularMassCutRestSections
import QG.Scalar.Scattering.AnnularFrames.CellAnnularOccupationRestMate

/-! The physical charge, scalar sign and momentum reversal on the full common sections. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame Canonical.LogMass
open QG.Scalar.Binding.RowSign (weight)

open private charge_commute from QG.Scalar.Scattering.AnnularFrames.CellAnnularInjection
open private velocityMeasure_neg from QG.Scalar.Scattering.AnnularFrames.CellAnnularInjectionSymmetry
open private occupationRestMeasure_neg from QG.Scalar.Scattering.AnnularFrames.CellAnnularOccupationRestMate

variable {c : Constants} (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
  (hFloor : 0 < massFloor)

local instance : SFinite velocityMeasure := by
  unfold velocityMeasure
  infer_instance

private theorem ae_velocityMassBase_of_occupation {n : ℕ} {p : OccupationVelocitySpace n → Prop}
    (h : ∀ᵐ z ∂occupationVelocityProduct ϑ n, p z) :
    ∀ᵐ t ∂velocityMassBaseMeasure, ∀ᵐ q ∂occupationRestMeasure n, p (t.1,t.2,q) :=
  let he := measurePreserving_prodAssoc (volume : Measure ℝ) velocityMeasure (occupationRestMeasure n)
  Measure.ae_ae_of_ae_prod (he.quasiMeasurePreserving.ae ((occupationCommonVelocityProduct_ac ϑ n).ae_le h))

def massCutFockCharge (B : Set Four) (hB : MeasurableSet B) (v : massCutFock x massFloor) :
    massCutFock x massFloor := by
  refine ⟨x.F.charge.P B v.val, ?_⟩
  change massCut x massFloor (x.F.charge.P B v.val) = _
  have h := DFunLike.congr_fun (charge_commute x (massEvent (c := c) massFloor) B
    (massEvent_measurable (c := c) massFloor) hB).eq v.val
  change massCut x massFloor (x.F.charge.P B v.val) = x.F.charge.P B (massCut x massFloor v.val) at h
  exact h.trans (congrArg (x.F.charge.P B) v.prop)

def massCutFockSign (v : massCutFock x massFloor) : massCutFock x massFloor :=
  ⟨x.θ.boundary.symmetry.sign v.val, (massCut_sign x massFloor _).trans
    (congrArg (x.θ.boundary.symmetry.sign : x.H.E → x.H.E) v.prop)⟩

def massCutFockMate (v : massCutFock x massFloor) : massCutFock x massFloor :=
  ⟨x.θ.boundary.symmetry.mate v.val, (massCut_mate x massFloor _).trans
    (congrArg x.θ.boundary.symmetry.mate v.prop)⟩

theorem ae_massCutRestSections_charge (B : Set Four) (hB : MeasurableSet B)
    (v : massCutFock x massFloor) :
    ∀ᵐ t ∂velocityMassBaseMeasure,
      massCutRestSections x ϑ hFloor (massCutFockCharge x B hB v) t =
        if massAt ϑ t.1 • velocityFour t.2 ∈ B then massCutRestSections x ϑ hFloor v t else 0 := by
  classical
  have h (n : ℕ) := ae_velocityMassBase_of_occupation ϑ
    (fockVelocityRest_charge x ϑ n B hB v.val)
  filter_upwards [ae_all_iff.mpr (ae_massCutRestSections x ϑ hFloor (massCutFockCharge x B hB v)),
    ae_all_iff.mpr (ae_massCutRestSections x ϑ hFloor v), ae_all_iff.mpr h] with t hc hv ht
  apply lp.ext
  funext n
  split_ifs with hB'
  · apply Subtype.ext
    apply Lp.ext
    filter_upwards [hc n, hv n, ht n] with q hq hr he
    change _ = (velocityMassScale ϑ n t.1 : ℂ) •
      (fockVelocityRest x ϑ n (x.F.charge.P B v.val)).val (t.1,t.2,q) at hq
    rw [hq, hr, he, ite_eq_left hB']
  · apply Subtype.ext
    apply Lp.ext
    filter_upwards [hc n, ht n, Lp.coeFn_zero (FixedTotalSpin n) 2 (occupationRestMeasure n)]
      with q hq he hz
    change _ = (velocityMassScale ϑ n t.1 : ℂ) •
      (fockVelocityRest x ϑ n (x.F.charge.P B v.val)).val (t.1,t.2,q) at hq
    change _ = (0 : Lp (FixedTotalSpin n) 2 (occupationRestMeasure n)) q
    rw [hq, he, ite_eq_right hB', smul_zero]
    exact hz.symm

theorem ae_massCutRestSections_sign (v : massCutFock x massFloor) (n : ℕ) :
    ∀ᵐ t ∂velocityMassBaseMeasure, ∀ᵐ q ∂occupationRestMeasure n, ∀ i,
      ((massCutRestSections x ϑ hFloor (massCutFockSign x v) t n).val q).ofLp i =
        weight i * ((massCutRestSections x ϑ hFloor v t n).val q).ofLp i := by
  have h := ae_velocityMassBase_of_occupation ϑ (fockVelocityRest_sign x ϑ n v.val)
  filter_upwards [ae_massCutRestSections x ϑ hFloor (massCutFockSign x v) n,
    ae_massCutRestSections x ϑ hFloor v n, h] with t ht hv hsign
  filter_upwards [ht, hv, hsign] with q hq hr he i
  rw [hq, hr]
  change (velocityMassScale ϑ n t.1 : ℂ) *
    ((fockVelocityRest x ϑ n (x.θ.boundary.symmetry.sign v.val)).val (t.1,t.2,q)).ofLp i =
      weight i * ((velocityMassScale ϑ n t.1 : ℂ) *
        ((fockVelocityRest x ϑ n v.val).val (t.1,t.2,q)).ofLp i)
  rw [he i, mul_left_comm]

private def velocityMassReverse (t : VelocityMassBase) : VelocityMassBase := (t.1, -t.2)

private theorem velocityMassReverse_preserving :
    MeasurePreserving velocityMassReverse velocityMassBaseMeasure velocityMassBaseMeasure :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod velocityMeasure_neg

theorem ae_massCutRestSections_mate (v : massCutFock x massFloor) :
    ∀ᵐ t ∂velocityMassBaseMeasure, ∀ n,
      massCutRestSections x ϑ hFloor (massCutFockMate x v) t n =
        restOccupationMate n (massCutRestSections x ϑ hFloor v (t.1,-t.2) n) := by
  apply ae_all_iff.mpr
  intro n
  have h := ae_velocityMassBase_of_occupation ϑ (fockVelocityRest_mate x ϑ n v.val)
  have hv := velocityMassReverse_preserving.quasiMeasurePreserving.ae
    (ae_massCutRestSections x ϑ hFloor v n)
  filter_upwards [ae_massCutRestSections x ϑ hFloor (massCutFockMate x v) n, h, hv]
    with t ht hmate hrev
  have hrev' : ∀ᵐ q ∂occupationRestMeasure n,
      (massCutRestSections x ϑ hFloor v (t.1,-t.2) n).val (-q) =
        (velocityMassScale ϑ n t.1 : ℂ) • (fockVelocityRest x ϑ n v.val).val (t.1,-t.2,-q) :=
    (occupationRestMeasure_neg n).quasiMeasurePreserving.ae hrev
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ht, hmate, hrev',
    ae_restOccupationMate n (massCutRestSections x ϑ hFloor v (t.1,-t.2) n)]
    with q hq hr hz hm
  rw [hq, hm, hz]
  apply WithLp.ofLp_injective 2
  funext i
  change (velocityMassScale ϑ n t.1 : ℂ) *
    ((fockVelocityRest x ϑ n (x.θ.boundary.symmetry.mate v.val)).val (t.1,t.2,q)).ofLp i =
      conj ((velocityMassScale ϑ n t.1 : ℂ) *
        ((fockVelocityRest x ϑ n v.val).val (t.1,-t.2,-q)).ofLp i)
  rw [hr i, map_mul, Complex.conj_ofReal]
  rfl

end QG.Scalar.Scattering.AnnularFrame
