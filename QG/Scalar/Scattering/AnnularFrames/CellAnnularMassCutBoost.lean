import QG.Scalar.Scattering.AnnularFrames.CellAnnularFockBoost
import QG.Scalar.Scattering.AnnularFrames.CellAnnularMassCutSectionRotation
import QG.Scalar.Scattering.AnnularFrames.CellAnnularRestVelocityProduct

/-! Residual Lorentz rotations on the literal mass-cut coefficient sections. -/

noncomputable section

open Filter Function MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame Canonical.LogMass QG.Scalar.Binding
open BindingSourceRotation (spinMix)

open private ae_velocityRestLeg_ne_zero from QG.Scalar.Scattering.AnnularFrames.CellAnnularScreenedCarrier
open private massCutFock_norm_sq from QG.Scalar.Scattering.AnnularFrames.CellAnnularMassCutOccupations
open private ae_velocityMassBase_of_occupation from QG.Scalar.Scattering.AnnularFrames.CellAnnularMassCutSectionActions
open private reserve_spinMix_transport from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private tripleMatrixRotation_axis tripleMatrixRotation_inv from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleSpin
open private vacancyFrameBasis from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {c : Constants}

private def projectedBoost (x : Realized c) (massFloor : ℝ) (A : Lorentz)
    (v : massCutFock x massFloor) : massCutFock x massFloor :=
  ⟨massCut x massFloor (x.F.boost A v.val), massCut_idempotent x massFloor _⟩

private theorem fockVelocityRest_projectedBoost (x : Realized c) (ϑ : Cutoff) (n : ℕ)
    (massFloor : ℝ) (A : Lorentz) (v : massCutFock x massFloor) :
    ∀ᵐ z ∂occupationVelocityProduct ϑ n,
      (fockVelocityRest x ϑ n (projectedBoost x massFloor A v).val).val (occupationVelocityAction A z) =
        WithLp.toLp 2 (transport (velocityRestRotation A z.2.1).L z.2.2
          ((fockVelocityRest x ϑ n v.val).val z).ofLp) := by
  let T := occupationVelocityAction A (n := n)
  let w := x.F.boost A v.val
  have hi := fockVelocityRest_massCut x ϑ massFloor n v.val
  rw [show massCut x massFloor v.val = v.val from v.prop] at hi
  filter_upwards [(occupationVelocityAction_measurePreserving ϑ A n).quasiMeasurePreserving.ae
      (fockVelocityRest_massCut x ϑ massFloor n w), fockVelocityRest_boost x ϑ n A v.val, hi]
    with z ho hb hi
  change _ = (if massFloor ≤ massAt ϑ z.1 / c.mass then (fockVelocityRest x ϑ n w).val (T z) else 0) at ho
  rw [show (fockVelocityRest x ϑ n (projectedBoost x massFloor A v).val).val (T z) = _ from ho, hb]
  split_ifs with h
  · rfl
  · rw [ite_eq_right h] at hi
    rw [hi]
    apply WithLp.ofLp_injective 2
    funext i
    simp [transport]

private theorem fockVelocityRest_norm_projectedBoost (x : Realized c) (ϑ : Cutoff) (n : ℕ)
    (massFloor : ℝ) (A : Lorentz) (v : massCutFock x massFloor) :
    ‖fockVelocityRest x ϑ n (projectedBoost x massFloor A v).val‖ =
      ‖fockVelocityRest x ϑ n v.val‖ := by
  let U := fockVelocityRest x ϑ n v.val
  let W := fockVelocityRest x ϑ n (projectedBoost x massFloor A v).val
  let G := occupationVelocityAction_measurePreserving ϑ A n
  let T : VelocitySpinAmbient ϑ n →ₗᵢ[ℂ] VelocitySpinAmbient ϑ n :=
    Lp.compMeasurePreservingₗᵢ ℂ (occupationVelocityAction A (n := n)) G
  change ‖W.val‖ = ‖U.val‖
  rw [← T.norm_map W.val, Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [Lp.coeFn_compMeasurePreserving W.val G,
    fockVelocityRest_projectedBoost x ϑ n massFloor A v, U.prop.1,
    ae_velocityRestLeg_ne_zero ϑ n] with z ht hU hs hz
  change (T W.val) z = W.val (occupationVelocityAction A z) at ht
  rw [ht, hU]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact transport_lorentz_norm_sq (velocityRestRotation A z.2.1) hz hs

/-- Arbitrary Lorentz transformations preserve the original positive mass cut. -/
theorem massCutFock_boost_mem (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) (A : Lorentz) (v : massCutFock x massFloor) :
    x.F.boost A v.val ∈ massCutFock x massFloor := by
  let w := x.F.boost A v.val
  let P := massCut x massFloor
  have h := massCutFock_norm_sq x ϑ hFloor (projectedBoost x massFloor A v)
  simp_rw [fockVelocityRest_norm_projectedBoost x ϑ _ massFloor A v] at h
  have hnorm : ‖P w‖ ^ 2 = ‖w‖ ^ 2 := by
    calc
      _ = ‖v‖ ^ 2 := h.symm.trans (massCutFock_norm_sq x ϑ hFloor v)
      _ = _ := by rw [show ‖w‖ = ‖v‖ from (x.F.boost A).norm_map v.val]
  have hP : P.adjoint = P := (x.F.charge.symm (massEvent (c := c) massFloor)
    (massEvent_measurable (c := c) massFloor)).star_eq
  have hzero : P (w - P w) = 0 := by
    rw [map_sub, show P (P w) = P w from massCut_idempotent x massFloor w, sub_self]
  have hi : ⟪P w, w - P w⟫_ℂ = 0 := by
    rw [← P.adjoint_inner_right, hP, hzero, inner_zero_right]
  have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P w) (w - P w) hi
  simp only [← pow_two] at hs
  rw [add_sub_cancel, hnorm] at hs
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : ‖w - P w‖ ^ 2 = 0)))).symm

/-- The physical Fock boost restricted to the mass cut. -/
def massCutFockBoost (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) (A : Lorentz) (v : massCutFock x massFloor) : massCutFock x massFloor :=
  ⟨x.F.boost A v.val, massCutFock_boost_mem x ϑ hFloor A v⟩

/-- The proper spatial rotation obtained by returning the transported total to rest. -/
def residualSO3 (A : Lorentz) (u : Space3) : VacancySO3 :=
  vacancySpatialRotationMatrix (vacancyLorentzRotation (velocityRestRotation A u) (velocityRestRotation_unit A u))

theorem residualSO3_spatial (A : Lorentz) (u : Space3) :
    (tripleMatrixRotation (residualSO3 A u)).val =
      (vacancyLorentzRotation (velocityRestRotation A u) (velocityRestRotation_unit A u)).val := by
  let R := vacancyLorentzRotation (velocityRestRotation A u) (velocityRestRotation_unit A u)
  apply vacancyFrameBasis.toBasis.ext_linearIsometryEquiv
  intro j
  ext i
  have haxis : vacancyFrameBasis.toBasis j = axis j := EuclideanSpace.basisFun_apply (Fin 3) ℝ j
  change (tripleMatrixRotation (residualSO3 A u)).val (vacancyFrameBasis.toBasis j) i =
    R.val (vacancyFrameBasis.toBasis j) i
  rw [haxis, tripleMatrixRotation_axis, ← haxis]
  rfl

private def matrixOfColumns (F : Space3 × Space3 → Space3) (u : Space3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => F (u, axis j) i

private theorem measurable_matrixOfColumns {F : Space3 × Space3 → Space3} (hF : Measurable F) :
    Measurable (matrixOfColumns F) := by
  apply Measurable.of_eval_matrix
  intro i j
  have hPair : Measurable (fun u : Space3 => (u, axis j)) :=
    (measurable_id : Measurable (id : Space3 → Space3)).prodMk (measurable_const (a := axis j))
  have hCoord : Measurable (fun v : Space3 => v i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable
  change Measurable ((fun v : Space3 => v i) ∘ (F ∘ fun u : Space3 => (u, axis j)))
  exact hCoord.comp (hF.comp hPair)

private theorem residualMatrix_eq (A : Lorentz) :
    (fun u : Space3 => (residualSO3 A u).val) =
      matrixOfColumns (fun p => momentumMap (velocityRestRotation A p.1) p.2) := by
  funext u i j
  change (residualSO3 A u).val i j = momentumMap (velocityRestRotation A u) (axis j) i
  rw [← tripleMatrixRotation_axis, residualSO3_spatial]
  exact (congrArg (fun p : Four => p.2 i) (vacancyLorentzRotation_apply
    (velocityRestRotation A u) (velocityRestRotation_unit A u) (nullVec (axis j)))).symm

theorem measurable_residualSO3 (A : Lorentz) : Measurable (residualSO3 A) := by
  apply Measurable.subtype_mk
  change Measurable (fun u : Space3 => (residualSO3 A u).val)
  rw [residualMatrix_eq]
  exact measurable_matrixOfColumns (measurable_velocityRestMomentum A)

/-- The same residual rotation acts on the rest labels of the extra velocity. -/
theorem velocityToRest_residualSO3 (A : Lorentz) (v u : Space3) :
    velocityToRest (velocityAction A v) (velocityAction A u) =
      (tripleMatrixRotation (residualSO3 A v)).val (velocityToRest v u) := by
  rw [velocityToRest_action, residualSO3_spatial]
  have h := congrArg (Prod.snd : Four → Space3) (vacancyLorentzRotation_apply (velocityRestRotation A v)
    (velocityRestRotation_unit A v) (velocityFour (velocityToRest v u)))
  exact h

/-- The literal original boost on the full common coefficient sections is
conjugate to the residual rotation, with the log mass unchanged. -/
theorem ae_massCutRestSections_boost (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) (A : Lorentz) (v : massCutFock x massFloor) :
    ∀ᵐ t ∂velocityMassBaseMeasure,
      massCutRestSections x ϑ hFloor (massCutFockBoost x ϑ hFloor A v)
          (t.1, velocityAction A t.2) =
        fullRestRotation (residualSO3 A t.2) (massCutRestSections x ϑ hFloor v t) := by
  let v' := massCutFockBoost x ϑ hFloor A v
  have hBase : MeasurePreserving (Prod.map id (velocityAction A)) velocityMassBaseMeasure velocityMassBaseMeasure :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (velocityAction_measurePreserving A)
  suffices h : ∀ᵐ t ∂velocityMassBaseMeasure, ∀ n,
      massCutRestSections x ϑ hFloor v' (t.1, velocityAction A t.2) n =
        restOccupationRotation n (residualSO3 A t.2) (massCutRestSections x ϑ hFloor v t n) from
    h.mono fun _ ht => lp.ext (funext ht)
  apply ae_all_iff.mpr
  intro n
  let T := occupationVelocityAction A (n := n)
  let U := fockVelocityRest x ϑ n v.val
  let W := fockVelocityRest x ϑ n v'.val
  have h := ae_velocityMassBase_of_occupation ϑ (fockVelocityRest_boost x ϑ n A v.val)
  have hs := ae_velocityMassBase_of_occupation ϑ U.prop.1
  have hOut := hBase.quasiMeasurePreserving.ae (ae_massCutRestSections x ϑ hFloor v' n)
  filter_upwards [h, hs, hOut, ae_massCutRestSections x ϑ hFloor v n] with t ht hscr ho hi
  let g := residualSO3 A t.2
  let R := (tripleMatrixRotation g).val
  let C := velocityRestRotation A t.2
  have hC := velocityRestRotation_unit A t.2
  have hR : (vacancyLorentzRotation C hC).val = R := (residualSO3_spatial A t.2).symm
  let S (q : Shell (2+n)) := R ∘ q
  have hShape : MeasurePreserving S (occupationRestMeasure n) (occupationRestMeasure n) :=
    occupationRestMeasure_orthogonal R n
  let u := massCutRestSections x ϑ hFloor v t n
  let w := massCutRestSections x ϑ hFloor v' (t.1,velocityAction A t.2) n
  have hw := hShape.quasiMeasurePreserving.ae ho
  have hrot := hShape.quasiMeasurePreserving.ae (ae_restOccupationRotation n g u)
  apply Subtype.ext
  apply Lp.ext
  have hPull : ∀ᵐ q ∂occupationRestMeasure n, w.val (S q) = (restOccupationRotation n g u).val (S q) := by
    filter_upwards [ht, hscr, hw, hi, hrot] with q ht hsq hw hi hrot
    have hp : T (t.1,t.2,q) = (t.1,velocityAction A t.2,S q) := by
      change (t.1, velocityAction A t.2, momentumMap C ∘ q) = _
      have hmap (k : Space3) : momentumMap C k = R k :=
        (congrArg Prod.snd (vacancyLorentzRotation_apply C hC (nullVec k))).trans (congrArg (fun L => L k) hR)
      exact congrArg (fun p : Shell (2+n) => (t.1, velocityAction A t.2, p)) (funext fun j => hmap (q j))
    have hl : W.val (t.1,velocityAction A t.2,S q) =
        WithLp.toLp 2 (spinMix R (U.val (t.1,t.2,q)).ofLp) := by
      change W.val (T (t.1,t.2,q)) = WithLp.toLp 2 (transport C.L q (U.val (t.1,t.2,q)).ofLp) at ht
      rw [hp, ← reserve_spinMix_transport C hC hsq, hR] at ht
      exact ht
    have hqi : (tripleMatrixRotation g⁻¹).val ∘ S q = q := by
      rw [tripleMatrixRotation_inv]
      exact funext fun j => R.symm_apply_apply (q j)
    have hw' : w.val (S q) = (velocityMassScale ϑ n t.1 : ℂ) • W.val (t.1,velocityAction A t.2,S q) := hw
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

end QG.Scalar.Scattering.AnnularFrame
