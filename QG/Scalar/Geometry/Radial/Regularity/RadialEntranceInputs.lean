import QG.Scalar.Geometry.Radial.Regularity.RadialEntrancePhysical

/-! The actual auxiliary and free words in the norms used by the ADM rows. -/

noncomputable section
open Filter MeasureTheory Set Matrix Metric
open scoped ENNReal Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet.EntrancePhysical

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow QG.Approximation
open private sliceProfile from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private dirichletWord_value from QG.Scalar.Geometry.MassVariation.MassRaySelectedEntrance
open private aux_eq_of_slots from QG.Scalar.Geometry.MassVariation.MassRayScalarStrongBall

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}
  (hK : IsCompact K) (r : SelectedScalarDirection A K C)

include hK
private theorem selectedAuxiliaryGerm :
    ∃ Z : ℝ → AuxiliarySlot → ScalarCompletion 6, ContDiffAt ℝ 1 Z 0 ∧
      ∀ᶠ s in 𝓝 0, nativeAuxiliaryIncrement (Z s) = r.aux s := by
  obtain ⟨e,he,_,hCharts⟩ := continuation_selected_mixed_compact A hK 1
  obtain ⟨Z,_,hZ,_,_,hAgree⟩ := hCharts ⟨r.t,r.ht⟩
  obtain ⟨B,hB⟩ := continuation_centre_auxiliary_dirichletValue A r.t
  let p (s : ℝ) := s • coordinates 6 r.w
  have hp : ContDiff ℝ 1 p := contDiff_id.smul contDiff_const
  have hZero : p 0 = 0 := zero_smul ..
  have hChart : ContDiffAt ℝ 1 Z (p 0) := hZero ▸
    hZ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self he))
  refine ⟨fun s => B + Z (p s),contDiffAt_const.add (hChart.comp 0 hp.contDiffAt),?_⟩
  have hSmall : ∀ᶠ s : ℝ in 𝓝 0, |s| * xNorm 6 r.w < e :=
    ((continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (by simpa using he))
  filter_upwards [hSmall] with s hs
  have hNorm : xNorm 6 (r.free s - A.y r.t) < e := by
    rw [SelectedScalarDirection.free,add_comm (A.y r.t),add_sub_cancel_right,xNorm_smul s (r.hw 6)]
    exact hs
  have hP : coordinates 6 (r.free s) - coordinates 6 (A.y r.t) = p s := by
    rw [SelectedScalarDirection.free,coordinates_add ((A.lift r.t).2.1 6) (x_smul s (r.hw 6)),
      coordinates_smul s (r.hw 6),add_comm,add_sub_cancel_right]
  have h := (hAgree (r.free s) (r.free_smooth s) hNorm).1
  rw [hP] at h
  change phaseSixAuxiliary (A.a r.t) (p s,Z (p s)) = r.aux s at h
  rw [← h]
  apply aux_eq_of_slots
  intro q x
  rw [nativeAuxiliaryIncrement_slot,phaseSixAuxiliary_slot,nativeAuxiliaryIncrement_slot]
  change dirichletValue 4 (B q + Z (p s) q) x = _
  rw [map_add,BoundedContinuousFunction.add_apply,Pi.add_apply,hB q x]

omit hK in
private theorem scalarWord_bounded_value (l : List Axis) (hl : l.length ≤ 2) (u : ScalarCompletion 6) :
    ⇑(strongScalarDerivativeBounded l (hl.trans (by decide)) u) =
      spatialDerivative (dirichletValue 4 u) l := by
  let B := strongScalarDerivativeBounded l (hl.trans (by decide))
  let D := (dirichletValue (4-l.length)).comp (dirichletWord (s := 6) l ((4-l.length)+2) (by omega))
  have hD := dirichletWord_value l (n := 4) (m := 4-l.length) (by omega) u
  rw [← hD]
  change ⇑(B u) = ⇑(D u)
  suffices h : B u = D u from congrArg _ h
  refine (dense_scalar 6).induction_on u (isClosed_eq B.continuous D.continuous) ?_
  intro f
  ext x
  change B (includeScalar 6 f) x = (dirichletValue (4-l.length)
    (dirichletWord l ((4-l.length)+2) _ (includeScalar 6 f))) x
  rw [show ⇑(B (includeScalar 6 f)) = _ from strongScalarDerivativeBounded_test _ _ f,
    dirichletWord_test,dirichletValue_test]
  exact (congrFun (testDerivatives_apply l f) x).symm

omit hK in
private theorem scalarWord_l2_value (l : List Axis) (hl₀ : 0 < l.length) (hl : l.length ≤ 2)
    (u : ScalarCompletion 6) :
    ⇑(strongScalarDerivativeTwo l hl₀ (hl.trans (by decide)) u) =ᵐ[volume]
      spatialDerivative (dirichletValue 4 u) l := by
  let B := strongScalarDerivativeBounded l (hl.trans (by decide))
  let L := strongScalarDerivativeTwo l hl₀ (hl.trans (by decide))
  rw [← scalarWord_bounded_value l hl]
  change (B u,L u) ∈ scalarReadoutAgreement
  refine (dense_scalar 6).induction_on u
    (scalarReadoutAgreement_closed.preimage (B.continuous.prodMk L.continuous)) ?_
  intro f
  change ⇑(L (includeScalar 6 f)) =ᵐ[volume] ⇑(B (includeScalar 6 f))
  rw [show ⇑(B (includeScalar 6 f)) = _ from strongScalarDerivativeBounded_test _ _ f]
  exact strongScalarDerivativeTwo_test _ _ _ f

theorem aux_words (q : AuxiliarySlot) (l : List Axis) (hl : l.length ≤ 2) :
    SmoothRay (0 < l.length) (fun u => spatialDerivative (auxiliarySlot (r.aux u) q) l) := by
  obtain ⟨Z,hZ,hRep⟩ := selectedAuxiliaryGerm hK r
  let π : (AuxiliarySlot → ScalarCompletion 6) →L[ℝ] ScalarCompletion 6 := ContinuousLinearMap.proj q
  let f := π ∘ Z
  have hf : ContDiffAt ℝ 1 f 0 := π.contDiff.contDiffAt.comp 0 hZ
  have he : ∀ᶠ u in 𝓝 0, ⇑(dirichletValue 4 (f u)) = auxiliarySlot (r.aux u) q := by
    filter_upwards [hRep] with u hu
    rw [← hu,nativeAuxiliaryIncrement_slot]
    rfl
  let B := strongScalarDerivativeBounded l (hl.trans (by decide))
  refine ⟨⟨B ∘ f,B.contDiff.contDiffAt.comp 0 hf,he.mono fun u hu => ?_⟩,fun hl₀ => ?_⟩
  · change ⇑(B (f u)) = _
    rw [scalarWord_bounded_value l hl, hu]
  · let L := strongScalarDerivativeTwo l hl₀ (hl.trans (by decide))
    exact ⟨L ∘ f,L.contDiff.contDiffAt.comp 0 hf,he.mono fun u hu => by
      change ⇑(L (f u)) =ᵐ[volume] _
      rw [← hu]
      exact scalarWord_l2_value l hl₀ hl (f u)⟩

theorem aux_value (q : AuxiliarySlot) : Coeff (fun u => auxiliarySlot (r.aux u) q) := by
  simpa only [List.length_nil,lt_irrefl,spatialDerivative,List.foldr_nil] using
    aux_words hK r q [] (by simp)

theorem aux_gradient (q : AuxiliarySlot) (k : Axis) :
    Rate (fun u => partialD (auxiliarySlot (r.aux u) q) k) := by
  simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.zero_lt_succ,spatialDerivative,
    List.foldr_cons,List.foldr_nil] using aux_words hK r q [k] (by simp)

theorem aux_second (q : AuxiliarySlot) (k l : Axis) :
    Rate (fun u => partialD (partialD (auxiliarySlot (r.aux u) q) l) k) := by
  simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.zero_lt_succ,spatialDerivative,
    List.foldr_cons,List.foldr_nil] using aux_words hK r q [k,l] (by simp)

omit hK in
theorem free_words (c : ScalarModel.Component) (l : List Axis) (hl : l.length ≤ 2) (pos : Bool) :
    SmoothRay (pos = false ∨ 0 < l.length)
      (fun u => spatialDerivative (if pos then position (r.free u) c else velocity (r.free u) c) l) := by
  let p (s : ℝ) := coordinates 6 (A.y r.t) + s • coordinates 6 r.w
  have hp : ContDiff ℝ 1 p := contDiff_const.add (contDiff_id.smul contDiff_const)
  have he (s : ℝ) : p s = coordinates 6 (r.free s) := by
    simp only [p,SelectedScalarDirection.free,
      coordinates_add ((A.lift r.t).2.1 6) (x_smul s (r.hw 6)),coordinates_smul s (r.hw 6)]
  cases pos
  · let B := phaseSixVelocityDerivativeBounded l (hl.trans (by decide)) c
    let L := phaseSixVelocityDerivativeLp l (hl.trans (by decide)) c
    refine ⟨⟨B ∘ p,(B.contDiff.comp hp).contDiffAt,.of_forall fun s => ?_⟩,
      fun _ => ⟨L ∘ p,(L.contDiff.comp hp).contDiffAt,.of_forall fun s => ?_⟩⟩
    · change ⇑(B (p s)) = _
      rw [he]
      exact phaseSixVelocityDerivativeBounded_value l _ c (r.free_smooth s)
    · change ⇑(L (p s)) =ᵐ[volume] _
      rw [he]
      exact phaseSixVelocityDerivativeLp_ae l _ c (r.free_smooth s)
  · let B := phaseSixPositionDerivativeBounded l (hl.trans (by decide)) c
    refine ⟨⟨B ∘ p,(B.contDiff.comp hp).contDiffAt,.of_forall fun s => ?_⟩,fun h => ?_⟩
    · change ⇑(B (p s)) = _
      rw [he]
      exact phaseSixPositionDerivativeBounded_value l _ c (r.free_smooth s)
    · have h₀ : 1 ≤ l.length := h.resolve_left (by decide)
      let L := phaseSixPositionDerivativeLp l h₀ (hl.trans (by decide)) c
      refine ⟨L ∘ p,(L.contDiff.comp hp).contDiffAt,.of_forall fun s => ?_⟩
      change ⇑(L (p s)) =ᵐ[volume] _
      rw [he]
      exact phaseSixPositionDerivativeLp_ae l _ _ c (r.free_smooth s)

omit hK in
theorem free_velocity (c : ScalarModel.Component) (l : List Axis) (hl : l.length ≤ 2) :
    Rate (fun u => spatialDerivative (velocity (r.free u) c) l) := by
  simpa only [Bool.false_eq_true,ite_false,or_true,true_or] using free_words r c l hl false

omit hK in
theorem free_position (c : ScalarModel.Component) (l : List Axis) (hl₀ : 0 < l.length) (hl : l.length ≤ 2) :
    Rate (fun u => spatialDerivative (position (r.free u) c) l) := by
  simpa only [ite_true,hl₀,or_true] using free_words r c l hl true

omit hK in
theorem free_scalar_profile (q : Option Axis) (l : List Axis) (hl : l.length ≤ 1) :
    Rate (fun u => spatialDerivative (sliceProfile (r.free u) q) l) := by
  cases q with
  | none => exact free_velocity r sc l (hl.trans (by decide))
  | some j =>
    simpa only [sliceProfile,spatialDerivative,List.foldr_append,List.foldr_cons,List.foldr_nil]
      using free_position r sc (l ++ [j]) (by simp) (by simp; omega)

theorem metric_value (i j : Axis) : Coeff (fun u x => r.metric u x i j) := by
  have hp : Coeff (fun u => position (r.free u) (tt i j)) := by
    simpa only [List.length_nil,lt_irrefl,or_false,Bool.true_eq_false,ite_true,
      spatialDerivative,List.foldr_nil] using free_words r (tt i j) [] (by simp) true
  have hu := aux_value hK r (false,none)
  have h := ((SmoothRay.const 1).add hu).scale (kr i j)
  apply (h.add (hp.scale units.kappa)).eventuallyEq
  exact .of_forall fun u x => by
    change kr i j * (1 + (r.aux u).1.1 x) + units.kappa * position (r.free u) (tt i j) x =
      (1 + (r.aux u).1.1 x) * kr i j + units.kappa * position (r.free u) (tt i j) x
    ring

theorem metric_word (l : List Axis) (hl₀ : 0 < l.length) (hl : l.length ≤ 2) (i j : Axis) :
    Rate (fun u => spatialDerivative (fun x => r.metric u x i j) l) := by
  have ha : Rate (fun u => spatialDerivative (auxiliarySlot (r.aux u) (false,none)) l) := by
    simpa only [hl₀] using aux_words hK r (false,none) l hl
  refine ((ha.scale (kr i j)).add ((free_position r (tt i j) l hl₀ hl).scale units.kappa)).eventuallyEq ?_
  filter_upwards [(r.stationary hK).2] with u hu
  exact fun x => (congrFun (r.metric_word_of_pos u l hl₀
    (hu.regular _ (auxiliarySlot_mem _ (false,none))).1 i j) x).symm

theorem metric_gradient (k i j : Axis) :
    Rate (fun u x => matD (r.metric u) k x i j) := metric_word hK r [k] (by simp) (by simp) i j

end QG.Scalar.Geometry.Dirichlet.EntrancePhysical
