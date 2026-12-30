import QG.Scalar.Scattering.AnnularFrames.CellAnnularMassCutSectionActions
import QG.Scalar.Scattering.AnnularFrames.CellAnnularFockRestRotation
import QG.Scalar.Scattering.AnnularFrames.CellAnnularOddRestOccupation

/-! Physical rotations of the full common coefficient sections. -/

noncomputable section

open Filter Function MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame Canonical.LogMass QG.Scalar.Binding
open BindingSourceRotation (spinMix)

open private unitRestSumRotation unitRestSumMate
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularOddRestOccupation
open private ae_velocityMassBase_of_occupation from QG.Scalar.Scattering.AnnularFrames.CellAnnularMassCutSectionActions
open private spatialRotationLorentz from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleOrientation
open private spatialRotationLorentz_rest spatialRotationLorentz_rotation tripleMatrixRotation_inv
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleSpin
open private reserveRotateFour reserve_boost_rotate reserve_spinMix_transport
  from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private velocityMeasure_isometry from QG.Scalar.Scattering.AnnularFrames.CellAnnularInjectionSymmetry
open private separable_fixedTotalOccupationSum from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupation

variable {c : Constants}

private theorem lorentz_eq_of_L_eq {A B : Lorentz} (h : A.L = B.L) : A = B := by
  cases A
  cases B
  cases h
  rfl

private theorem velocityRestRotation_rest (A : Lorentz) (hA : A.L (1,0) = (1,0)) (u : Space3) :
    velocityRestRotation A u = A := by
  let R := (vacancyLorentzRotation A hA).val
  let B := rotationlessBoost (velocityAction A u)
  have he : composeBoost B (velocityRestRotation A u) = composeBoost B A := by
    rw [compose_rotationlessBoost_velocityRestRotation]
    have hL : (composeBoost A (rotationlessBoost u)).L = (composeBoost B A).L := by
      ext p : 1
      change A.L (boostTo (velocityFour u) p) = boostTo (velocityFour (velocityAction A u)) (A.L p)
      have hu : velocityFour (velocityAction A u) = reserveRotateFour R (velocityFour u) := by
        rw [velocityFour_action]
        exact vacancyLorentzRotation_apply A hA _
      rw [hu, vacancyLorentzRotation_apply A hA (boostTo (velocityFour u) p),
        vacancyLorentzRotation_apply A hA p]
      exact (reserve_boost_rotate R (velocityFour u) p).symm
    exact lorentz_eq_of_L_eq hL
  have hL : (velocityRestRotation A u).L = A.L := by
    ext p : 1
    exact B.L.injective (congrArg (fun C : Lorentz => C.L p) he)
  exact lorentz_eq_of_L_eq hL

/-- The proper rotation on the original Fock realization in the standard spatial basis. -/
def fockRestRotation (g : VacancySO3) : Lorentz := spatialRotationLorentz (tripleMatrixRotation g)

theorem fockRestRotation_rest (g : VacancySO3) : (fockRestRotation g).L (1,0) = (1,0) :=
  spatialRotationLorentz_rest _

def massCutFockRotation (x : Realized c) (massFloor : ℝ) (g : VacancySO3)
    (v : massCutFock x massFloor) : massCutFock x massFloor :=
  ⟨x.F.boost (fockRestRotation g) v.val,
    (massCut_rotate x massFloor _ (fockRestRotation_rest g) _).trans
      (congrArg (x.F.boost (fockRestRotation g) : x.H.E → x.H.E) v.prop)⟩

private theorem occupationVelocityAction_rotation (g : VacancySO3) {n : ℕ}
    (z : OccupationVelocitySpace n) :
    occupationVelocityAction (fockRestRotation g) z =
      (z.1, ((tripleMatrixRotation g).val z.2.1, (tripleMatrixRotation g).val ∘ z.2.2)) := by
  let A := fockRestRotation g
  have hA := fockRestRotation_rest g
  have hR : (vacancyLorentzRotation A hA).val = (tripleMatrixRotation g).val :=
    spatialRotationLorentz_rotation _
  unfold occupationVelocityAction
  rw [velocityRestRotation_rest A hA]
  have h (u : Space3) : momentumMap A u = (tripleMatrixRotation g).val u := by
    simp [momentumMap, vacancyLorentzRotation_apply A hA, hR, nullVec]
  simp only [velocityAction]
  rfl

/-- Proper rotations on every occupation of the common rest coefficient sum. -/
def fullRestRotation (g : VacancySO3) : UnitRestCoefficient ≃ₗᵢ[ℂ] UnitRestCoefficient :=
  unitRestSumRotation g

theorem fullRestRotation_apply (g : VacancySO3) (u : UnitRestCoefficient) (n : ℕ) :
    fullRestRotation g u n = restOccupationRotation n g (u n) := rfl

theorem fullRestRotation_mul (g h : VacancySO3) (u : UnitRestCoefficient) :
    fullRestRotation (g*h) u = fullRestRotation g (fullRestRotation h u) :=
  lp.ext (funext fun n => restOccupationRotation_mul n g h (u n))

theorem measurable_fullRestRotation (u : UnitRestCoefficient) :
    @Measurable VacancySO3 UnitRestCoefficient _ (borel _) (fun g => fullRestRotation g u) := by
  let E (n : ℕ) := (fixedTotalOccupationHilbert n (1,0) unitOccupationTotal_future).E
  let : MeasurableSpace (lp E 2) := borel _
  let : BorelSpace (lp E 2) := ⟨rfl⟩
  let : TopologicalSpace.SeparableSpace (lp E 2) :=
    separable_fixedTotalOccupationSum (1,0) unitOccupationTotal_future
  change Measurable (fun g : VacancySO3 => (fullRestRotation g u : lp E 2))
  apply measurable_of_tendsto_metrizable
    (f := fun k (g : VacancySO3) => ∑ n ∈ Finset.range k,
      lp.single (E := E) 2 n (restOccupationRotation n g (u n)))
  · intro k
    apply Finset.measurable_sum
    intro n _
    let : MeasurableSpace (E n) := restOccupationMeasurable n
    let : BorelSpace (E n) := restOccupationBorel n
    exact (lp.singleContinuousLinearMap ℂ E 2 n).continuous.measurable.comp
      (measurable_restOccupationRotation n (u n))
  · apply tendsto_pi_nhds.mpr
    intro g
    simpa only [fullRestRotation_apply] using
      (lp.hasSum_single ENNReal.ofNat_ne_top (fullRestRotation g u)).tendsto_sum_nat

theorem ae_massCutRestSections_rotation (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) (g : VacancySO3) (v : massCutFock x massFloor) :
    ∀ᵐ t ∂velocityMassBaseMeasure,
      massCutRestSections x ϑ hFloor (massCutFockRotation x massFloor g v)
          (t.1, (tripleMatrixRotation g).val t.2) =
        fullRestRotation g (massCutRestSections x ϑ hFloor v t) := by
  let A := fockRestRotation g
  have hA := fockRestRotation_rest g
  let R := (tripleMatrixRotation g).val
  let v' := massCutFockRotation x massFloor g v
  have hBase : MeasurePreserving (Prod.map id R) velocityMassBaseMeasure velocityMassBaseMeasure :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (velocityMeasure_isometry R)
  suffices h : ∀ᵐ t ∂velocityMassBaseMeasure, ∀ n,
      massCutRestSections x ϑ hFloor v' (t.1,R t.2) n =
        restOccupationRotation n g (massCutRestSections x ϑ hFloor v t n) from
    h.mono fun _ ht => lp.ext (funext ht)
  apply ae_all_iff.mpr
  intro n
  let S (q : Shell (2+n)) := R ∘ q
  have hShape : MeasurePreserving S (occupationRestMeasure n) (occupationRestMeasure n) :=
    occupationRestMeasure_orthogonal R n
  let T := occupationVelocityAction A (n := n)
  let U := fockVelocityRest x ϑ n v.val
  let W := fockVelocityRest x ϑ n v'.val
  have h := ae_velocityMassBase_of_occupation ϑ (fockVelocityRest_rotation x ϑ n A hA v.val)
  have hs := ae_velocityMassBase_of_occupation ϑ U.prop.1
  have hOut := hBase.quasiMeasurePreserving.ae (ae_massCutRestSections x ϑ hFloor v' n)
  filter_upwards [h, hs, hOut, ae_massCutRestSections x ϑ hFloor v n] with t ht hscr ho hi
  let u := massCutRestSections x ϑ hFloor v t n
  let w := massCutRestSections x ϑ hFloor v' (t.1,R t.2) n
  have hw := hShape.quasiMeasurePreserving.ae ho
  have hrot := hShape.quasiMeasurePreserving.ae (ae_restOccupationRotation n g u)
  apply Subtype.ext
  apply Lp.ext
  have hPull : ∀ᵐ q ∂occupationRestMeasure n, w.val (S q) = (restOccupationRotation n g u).val (S q) := by
    filter_upwards [ht, hscr, hw, hi, hrot] with q ht hsq hw hi hrot
    have hp : T (t.1,t.2,q) = (t.1,R t.2,S q) := occupationVelocityAction_rotation g _
    have hl : W.val (t.1,R t.2,S q) = WithLp.toLp 2 (spinMix R (U.val (t.1,t.2,q)).ofLp) := by
      change W.val (T (t.1,t.2,q)) = _ at ht
      rw [hp, velocityRestRotation_rest A hA] at ht
      have hR : (vacancyLorentzRotation A hA).val = R := spatialRotationLorentz_rotation _
      rw [← reserve_spinMix_transport A hA hsq, hR] at ht
      exact ht
    have hqi : (tripleMatrixRotation g⁻¹).val ∘ S q = q := by
      rw [tripleMatrixRotation_inv]
      exact funext fun j => R.symm_apply_apply (q j)
    have hw' : w.val (S q) = (velocityMassScale ϑ n t.1 : ℂ) • W.val (t.1,R t.2,S q) := hw
    have hrot' : (restOccupationRotation n g u).val (S q) =
        WithLp.toLp 2 (spinMix R (u.val ((tripleMatrixRotation g⁻¹).val ∘ S q)).ofLp) := hrot
    rw [hw', hl, hrot', hqi, show u.val q = _ from hi]
    apply WithLp.ofLp_injective 2
    funext i
    change (velocityMassScale ϑ n t.1 : ℂ) * spinMix R (U.val (t.1,t.2,q)).ofLp i =
      spinMix R (fun j => (velocityMassScale ϑ n t.1 : ℂ) * (U.val (t.1,t.2,q)).ofLp j) i
    simp only [spinMix, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hInv := (occupationRestMeasure_orthogonal R.symm n).quasiMeasurePreserving.ae hPull
  filter_upwards [hInv] with q hq
  have he : S (R.symm ∘ q) = q := funext fun i => R.apply_symm_apply (q i)
  exact he ▸ hq

/-- Conjugated momentum reversal on the entire coefficient Hilbert sum. -/
def fullRestMate : UnitRestCoefficient ≃ₗᵢ⋆[ℂ] UnitRestCoefficient :=
  LinearIsometryEquiv.ofSurjective unitRestSumMate
    (Function.Involutive.surjective (f := unitRestSumMate)
      (fun u => lp.ext (funext fun n => restOccupationMate_involutive n (u n))))

theorem fullRestMate_apply (u : UnitRestCoefficient) (n : ℕ) :
    fullRestMate u n = restOccupationMate n (u n) := rfl

theorem fullRestMate_involutive : Involutive fullRestMate :=
  fun u => lp.ext (funext fun n => restOccupationMate_involutive n (u n))

theorem fullRestMate_commutes (g : VacancySO3) : Function.Commute fullRestMate (fullRestRotation g) :=
  fun u => lp.ext (funext fun n => restOccupationMate_commutes n g (u n))

theorem ae_massCutRestSections_fullMate (x : Realized c) (ϑ : Cutoff)
    {massFloor : ℝ} (hFloor : 0 < massFloor) (v : massCutFock x massFloor) :
    ∀ᵐ t ∂velocityMassBaseMeasure,
      massCutRestSections x ϑ hFloor (massCutFockMate x v) t =
        fullRestMate (massCutRestSections x ϑ hFloor v (t.1,-t.2)) :=
  (ae_massCutRestSections_mate x ϑ hFloor v).mono fun _ ht => lp.ext (funext ht)

end QG.Scalar.Scattering.AnnularFrame
