import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColumnActions

/-! Propagation of the literal signed and rotated continuation through the
original guarded recoil keys and stationary packed coefficient. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical QG.Canonical.PolygonView QG.Scalar.Binding
open QG.ScalarModel.BH.IdleLaw (recoilFourier recoilPhase restore)
open QG.Canonical.BH.IdleLaw
  (Opening Feed Live RecoilTransform RecoilSpace fieldContinued polygonMeasure travelling)
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Microscopic.PhysicalFrozenOpticalActions

open QG.Scalar.Integration (registeredStationaryCoefficient registeredStationaryCoefficient_identity)
open PhysicalStationaryOpening (Family)
open PhysicalPolygonResidualSupport (recoil_commute_compLp)
open PhysicalOrderedCoefficientMap (coefficientIdentity_unique)
open PhysicalPackedCoefficientSynthesis
  (JointContinuation jointContinuation keyShape keyIntegral recoilKey synthesis synthesis_memLp
    coefficient coefficient_identity)
open PhysicalAdmittedColumnActions (CoefficientSign CoefficientRotation)
open private rotateIndex from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColumnActions
open private rotMatrix inverseRotation rotFrame_preserving from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation
open private reorderRecoil_preserving guarded guarded_memLp conj_memLp
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis
open private integrable_dense from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilMomentum
open private momentumCut from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions
open PhysicalRecoilMomentum (restore_wave_momentum)
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot
open private carrierSign from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedSymmetries

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : Opening B s}
  {b : Radius} {p : Body.Calibration b}

private theorem keyShape_zero_of_scalar (z : Slot) (e : PartnerFrame.Signs)
    (j : Fin P.packed.n) (ζ : ℝ) (y : QG.ScalarModel.BH.IdleLaw.Shape41)
    (h : P.polygonChart.oddShape y ≠ e.2) : keyShape P z e j ζ y = 0 := by
  have hn : P.polygonChart.signs y ≠ e :=
    fun hEq => h (congrArg Prod.snd hEq)
  cases z with
  | resident a m l =>
    simp only [keyShape, Shapes.liveWave]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
    have hz : P.polygonShapes.live a e k i y = 0 := by
      by_contra hne
      exact hn ((P.polygonShapes.liveLaw a e k i).2.2.2.1 y
        (subset_tsupport _ hne)).2.1
    rw [hz, mul_zero]
  | departed a t =>
    have hz : P.polygonShapes.spent a e t y = 0 := by
      by_contra hne
      exact hn ((P.polygonShapes.spentLaw a e t).2.2.2 y
        (subset_tsupport _ hne)).2.1
    simp only [keyShape, hz, mul_zero]

private theorem scalarFourier_flip (e : PartnerFrame.Signs) (b : Bool) :
    PartnerEntry.scalarFourier e (!b) = carrierSign e.2 * PartnerEntry.scalarFourier e b := by
  obtain ⟨a,d⟩ := e
  cases d <;> cases b <;>
    simp [PartnerEntry.scalarFourier, PartnerFrame.character, carrierSign, scalarCount, div_eq_mul_inv]

private def recoilTurn (R : Space3 ≃ₗᵢ[ℝ] Space3) (q : Four) : Four :=
  (q.1, R q.2)

private theorem recoilTurn_preserving (R : Space3 ≃ₗᵢ[ℝ] Space3) :
    MeasurePreserving (recoilTurn R) (volume : Measure Four) volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod R.measurePreserving

private theorem recoil_kernel_turn {H : Hilbert} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (u : Four → H.E) (p : Four) :
    recoilFourier (H := H) (u ∘ recoilTurn R) p.1 p.2 =
      recoilFourier (H := H) u p.1 (R p.2) := by
  let e := (MeasurableEquiv.refl ℝ).prodCongr R.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e (volume : Measure Four) volume := recoilTurn_preserving R
  let f (q : Four) := recoilPhase q.1 p.1 q.2 (R p.2) • u q
  unfold recoilFourier
  rw [← he.integral_comp' f]
  apply integral_congr_ae
  apply ae_of_all
  intro q
  change recoilPhase q.1 p.1 q.2 p.2 • u (recoilTurn R q) =
    recoilPhase q.1 p.1 (R q.2) (R p.2) • u (recoilTurn R q)
  rw [recoilPhase, recoilPhase, R.inner_map_map]

private theorem recoil_turn_commutes {H : Hilbert} (T : RecoilTransform H)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (u : RecoilSpace H) :
    T.fourier (Lp.compMeasurePreserving (recoilTurn R) (recoilTurn_preserving R) u) =
      Lp.compMeasurePreserving (recoilTurn R) (recoilTurn_preserving R) (T.fourier u) := by
  let W : RecoilSpace H →ₗᵢ[ℂ] RecoilSpace H := Lp.compMeasurePreservingₗᵢ ℂ (recoilTurn R) (recoilTurn_preserving R)
  change T.fourier (W u) = W (T.fourier u)
  let E : Set (RecoilSpace H) := {v | T.fourier (W v) = W (T.fourier v)}
  have hclosed : IsClosed E := isClosed_eq
    (T.fourier.continuous.comp W.continuous) (W.continuous.comp T.fourier.continuous)
  apply hclosed.closure_subset_iff.mpr _ (integrable_dense u)
  intro v hi
  have hWv : ⇑(W v) =ᵐ[volume] (⇑v ∘ recoilTurn R) :=
    Lp.coeFn_compMeasurePreserving v (recoilTurn_preserving R)
  have hW : Integrable (⇑(W v)) :=
    ((recoilTurn_preserving R).integrable_comp_of_integrable hi).congr hWv.symm
  have hOutput := (recoilTurn_preserving R).quasiMeasurePreserving.ae (T.kernel v hi)
  have hOut : ⇑(W (T.fourier v)) =ᵐ[volume] (⇑(T.fourier v) ∘ recoilTurn R) :=
    Lp.coeFn_compMeasurePreserving (T.fourier v) (recoilTurn_preserving R)
  change T.fourier (W v) = W (T.fourier v)
  apply Lp.ext
  filter_upwards [T.kernel (W v) hW, hOut, hOutput] with p hp hw hf
  change T.fourier v (recoilTurn R p) =
    recoilFourier (H := H) (⇑v) p.1 (R p.2) at hf
  rw [hp, hw, Function.comp_apply, hf, ← recoil_kernel_turn R (⇑v) p]
  apply integral_congr_ae
  exact hWv.mono fun q hq => congrArg (recoilPhase q.1 p.1 q.2 p.2 • ·) hq

private theorem recoil_action {H : Hilbert} (T : RecoilTransform H) (D : Op H)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) {u v : RecoilSpace H}
    (h : ∀ᵐ q : Four ∂volume, v q = D (u (recoilTurn R q))) :
    ∀ᵐ q : Four ∂volume, T.fourier v q = D (T.fourier u (recoilTurn R q)) := by
  let W : RecoilSpace H →+ RecoilSpace H := Lp.compMeasurePreserving (recoilTurn R) (recoilTurn_preserving R)
  have hv : v = D.compLp (W u) := by
    apply Lp.ext
    filter_upwards [h, D.coeFn_compLp (W u), Lp.coeFn_compMeasurePreserving u
      (recoilTurn_preserving R)] with q hq hd hw
    rw [hd, hw]
    exact hq
  rw [hv, recoil_commute_compLp, recoil_turn_commutes]
  filter_upwards [D.coeFn_compLp (W (T.fourier u)),
    Lp.coeFn_compMeasurePreserving (T.fourier u) (recoilTurn_preserving R)] with q hd hw
  rw [hd, hw]
  rfl

private theorem recoilKey_action {R R' : Mat3 × Four → x.H.E}
    (hR : MemLp R 2 (P.frame.μ.prod (volume : Measure Four)))
    (D : Op x.H) (gMap : Mat3 → Mat3) (kMap : Space3 ≃ₗᵢ[ℝ] Space3)
    (hg : MeasurePreserving gMap P.frame.μ P.frame.μ)
    (h : ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Four),
      R' q = D (R (gMap q.1, recoilTurn kMap q.2)))
    (j : Fin P.packed.n) (hk : MemLp (P.packed.key j) 2 volume) :
    ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Space3),
      recoilKey P R' j q = D (recoilKey P R j (gMap q.1,kMap q.2)) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  have hF := Measure.ae_ae_of_ae_prod
    ((reorderRecoil_preserving P.frame.μ).quasiMeasurePreserving.ae h)
  have hSlice := QG.Scalar.Records.RotorFubini.ae_memLp_fibreSection (guarded_memLp (s := s) hR)
  filter_upwards [hF, (hg.prod kMap.measurePreserving).quasiMeasurePreserving.ae hSlice]
    with gk hη hLp
  let k := P.packed.key j
  have hi : Integrable (fun η => conj (k η) • guarded s R ((gMap gk.1,kMap gk.2),η))
      (volume.restrict (Ioi (0 : ℝ))) :=
    memLp_one_iff_integrable.mp ((conj_memLp (hk.restrict (Ioi 0))).smul hLp)
  unfold recoilKey keyIntegral
  rw [← D.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hη] with η hEq
  change R' (gk.1, η, gk.2) = D (R (gMap gk.1, η, kMap gk.2)) at hEq
  by_cases hc : ‖gk.2‖ ≤ r s.1 ^ (3/4 : ℝ)
  · simp only [guarded, LinearIsometryEquiv.norm_map, hc, ite_true, hEq, map_smul, k]
  · simp only [guarded, LinearIsometryEquiv.norm_map, hc, ite_false, smul_zero, map_zero]

private theorem key_actions_on_polygon {R R' : PartnerFrame.Signs → Mat3 × Four → x.H.E}
    (hR : ∀ a, MemLp (R a) 2 (P.frame.μ.prod (volume : Measure Four)))
    (D : Op x.H) (flip : Bool → Bool) (gMap : Mat3 → Mat3)
    (kMap : Space3 ≃ₗᵢ[ℝ] Space3) (hg : MeasurePreserving gMap P.frame.μ P.frame.μ)
    (h : ∀ a, ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Four),
      R' a q = D (R (a.1,flip a.2) (gMap q.1, recoilTurn kMap q.2)))
    (hk : ∀ j, MemLp (P.packed.key j) 2 volume) :
    ∀ᵐ q ∂polygonMeasure P.frame.μ, ∀ a j,
      recoilKey P (R' a) j (q.1,q.2.1) =
        D (recoilKey P (R (a.1,flip a.2)) j (gMap q.1,kMap q.2.1)) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let ν := (volume : Measure ℝ).prod (volume : Measure QG.ScalarModel.BH.IdleLaw.Shape41)
  have hLift :=
    (Measure.quasiMeasurePreserving_fst (μ := P.frame.μ.prod (volume : Measure Space3)) (ν := ν)).comp
      (measurePreserving_prodAssoc P.frame.μ (volume : Measure Space3) ν).symm.quasiMeasurePreserving
  exact hLift.ae (ae_all_iff.mpr fun a => ae_all_iff.mpr fun j =>
    recoilKey_action (hR (a.1,flip a.2)) D gMap kMap hg (h a) j (hk j))

private theorem synthesis_sign (z : Slot) (D : Op x.H)
    {R R' : PartnerFrame.Signs → Mat3 × Four → x.H.E}
    (hR : ∀ a, MemLp (R a) 2 (P.frame.μ.prod (volume : Measure Four)))
    (h : ∀ a, ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Four), R' a q = D (R (a.1,!a.2) q))
    (hk : ∀ j, MemLp (P.packed.key j) 2 volume) :
    ∀ᵐ q ∂polygonMeasure P.frame.μ,
      synthesis P z R' q = carrierSign (P.polygonChart.oddShape q.2.2.2) • D (synthesis P z R q) := by
  have hh (a : PartnerFrame.Signs) : ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Four),
      R' a q = D (R (a.1,!a.2) (id q.1, recoilTurn (LinearIsometryEquiv.refl ℝ Space3) q.2)) :=
    h a
  filter_upwards [key_actions_on_polygon hR D Bool.not id (LinearIsometryEquiv.refl ℝ Space3)
    (MeasurePreserving.id P.frame.μ) hh hk] with q hq
  simp only [synthesis, map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp (Equiv.boolNot)]
  refine Finset.sum_congr rfl fun d _ => ?_
  change ∀ (a : PartnerFrame.Signs) (j : Fin P.packed.n),
    recoilKey P (R' a) j (q.1,q.2.1) = D (recoilKey P (R (a.1,!a.2)) j (q.1,q.2.1)) at hq
  simp only [Equiv.boolNot_apply, Bool.not_not, scalarFourier_flip, mul_smul, hq]
  by_cases he : P.polygonChart.oddShape q.2.2.2 = e.2
  · rw [he]
  · simp only [keyShape_zero_of_scalar z e _ _ _ he, zero_smul, Finset.sum_const_zero, smul_zero]

private theorem rotateIndex_preserving (R : VacancyRotation) :
    MeasurePreserving (rotateIndex R) (polygonMeasure P.frame.μ) (polygonMeasure P.frame.μ) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  exact (rotFrame_preserving R P.frame.uniform).prod
    (R.val.measurePreserving.prod (MeasurePreserving.id _))

private def jointTurn (R : VacancyRotation) (q : Mat3 × Four) : Mat3 × Four :=
  (rotMatrix R * q.1, recoilTurn R.val q.2)

private theorem jointTurn_preserving (R : VacancyRotation) :
    MeasurePreserving (jointTurn R) (P.frame.μ.prod (volume : Measure Four))
      (P.frame.μ.prod (volume : Measure Four)) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  exact (rotFrame_preserving R P.frame.uniform).prod (recoilTurn_preserving R.val)

private theorem synthesis_rotation (z : Slot) (D : Op x.H)
    {R R' : PartnerFrame.Signs → Mat3 × Four → x.H.E} (I : VacancyRotation)
    (hR : ∀ a, MemLp (R a) 2 (P.frame.μ.prod (volume : Measure Four)))
    (h : ∀ a, ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Four), R' a q = D (R a (jointTurn I q)))
    (hk : ∀ j, MemLp (P.packed.key j) 2 volume) :
    ∀ᵐ q ∂polygonMeasure P.frame.μ,
      synthesis P z R' q = D (synthesis P z R (rotateIndex I q)) := by
  filter_upwards [key_actions_on_polygon hR D id (fun g => rotMatrix I * g) I.val
    (rotFrame_preserving I P.frame.uniform) h hk] with q hq
  simp only [synthesis, map_sum, map_smul, hq, rotateIndex, id_eq]

variable (A : Family B) (key : Live B) (G : Feed p (A.table.atKey key))

local notation "O" => A.table.atKey key

private def continued (z : Slot) (v : x.H.E) : JointContinuation G v z :=
  jointContinuation G v z (fun e =>
    PhysicalSignedAdmissionMeasurable.fieldContinued_memLp A.charts A.copy (late A.charts A.floor key)
      (A.atKey key) G v e z)

private theorem packedKeys (j : Fin (O).packed.n) : MemLp ((O).packed.key j) 2 volume :=
  PhysicalOpeningContinuation.packed_key_memLp A.charts A.copy (late A.charts A.floor key)
    (A.atKey key) j

private theorem coefficient_ae_synthesis (z : Slot) (v : x.H.E) :
    ⇑(registeredStationaryCoefficient A key G z v) =ᵐ[polygonMeasure (O).frame.μ]
      synthesis O z (continued A key G z v).transform := by
  rw [coefficientIdentity_unique G (registeredStationaryCoefficient_identity A key G z v)
    (coefficient_identity G (continued A key G z v) (packedKeys A key))]
  exact (synthesis_memLp O z (continued A key G z v).square (packedKeys A key)).coeFn_toLp

/-- The scalar flip in the literal Fourier continuation yields the physical
residual and carrier signs on all of the original stationary packed read. -/
private theorem coefficientSign_of_transform (z : Slot) (v : x.H.E)
    (h : ∀ a, ∀ᵐ q ∂(O).frame.μ.prod (volume : Measure Four),
      (continued A key G z (x.θ.boundary.symmetry.sign v)).transform a q =
        x.θ.boundary.symmetry.sign ((continued A key G z v).transform (a.1,!a.2) q)) :
    CoefficientSign (registeredStationaryCoefficient A key G z v)
      (registeredStationaryCoefficient A key G z (x.θ.boundary.symmetry.sign v)) := by
  let U := x.θ.boundary.symmetry.sign
  filter_upwards [coefficient_ae_synthesis A key G z v, coefficient_ae_synthesis A key G z (U v),
    synthesis_sign z U.toLinearIsometry.toContinuousLinearMap (continued A key G z v).square h (packedKeys A key)]
    with q hv hv' hq
  rw [hv', hv]
  exact hq

/-- The proper-frame action of the literal Fourier continuation yields the
same residual boost and inverse coordinate action on the registered read. -/
private theorem coefficientRotation_of_transform (L : Lorentz) (hL : L.L (1,0) = (1,0)) (z : Slot)
    (v : x.H.E)
    (h : ∀ a, ∀ᵐ q ∂(O).frame.μ.prod (volume : Measure Four),
      (continued A key G z (x.F.boost L v)).transform a q =
        x.F.boost L ((continued A key G z v).transform a
          (jointTurn (inverseRotation (vacancyLorentzRotation L hL)) q))) :
    CoefficientRotation L hL (registeredStationaryCoefficient A key G z v)
      (registeredStationaryCoefficient A key G z (x.F.boost L v)) := by
  let I := inverseRotation (vacancyLorentzRotation L hL)
  let D := (x.F.boost L).toLinearIsometry.toContinuousLinearMap
  filter_upwards [(rotateIndex_preserving (P := O) I).quasiMeasurePreserving.ae
      (coefficient_ae_synthesis A key G z v), coefficient_ae_synthesis A key G z (x.F.boost L v),
    synthesis_rotation z D I (continued A key G z v).square h (packedKeys A key)] with q hv hv' hq
  change registeredStationaryCoefficient A key G z (x.F.boost L v) q =
    D (registeredStationaryCoefficient A key G z v (rotateIndex I q))
  rw [hv', show registeredStationaryCoefficient A key G z v (rotateIndex I q) = _ from hv]
  exact hq

private theorem transform_action (z : Slot) (v v' : x.H.E) (D : Op x.H)
    (flip : Bool → Bool) (gMap : Mat3 → Mat3) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (hg : MeasurePreserving gMap (O).frame.μ (O).frame.μ)
    (a : PartnerFrame.Signs)
    (h : ∀ᵐ q ∂(O).frame.μ.prod (volume : Measure Four),
      fieldContinued G v' q.1 a z q.2 =
        D (fieldContinued G v (gMap q.1) (a.1,flip a.2) z (recoilTurn R q.2))) :
    ∀ᵐ q ∂(O).frame.μ.prod (volume : Measure Four),
      (continued A key G z v').transform a q =
        D ((continued A key G z v).transform (a.1,flip a.2) (gMap q.1, recoilTurn R q.2)) := by
  let : IsProbabilityMeasure (O).frame.μ := (O).frame.uniform.1
  let V := continued A key G z v
  let W := continued A key G z v'
  let p := hg.prod (recoilTurn_preserving R)
  have hh :
      ∀ᵐ g ∂(O).frame.μ, ∀ᵐ q : Four ∂volume,
        W.transform a (g,q) = D (V.transform (a.1,flip a.2) (gMap g, recoilTurn R q)) := by
    filter_upwards [Measure.ae_ae_of_ae_prod h, W.section_ae, W.transform_ae,
      hg.quasiMeasurePreserving.ae V.section_ae, hg.quasiMeasurePreserving.ae V.transform_ae]
      with g ha hw hwf hv hvf
    have he : ∀ᵐ q : Four ∂volume, W.input g a q =
        D (V.input (gMap g) (a.1,flip a.2) (recoilTurn R q)) := by
      filter_upwards [ha, hw a, (recoilTurn_preserving R).quasiMeasurePreserving.ae (hv (a.1,flip a.2))]
        with q hq hwl hvl
      exact hwl.trans (hq.trans (congrArg D hvl.symm))
    filter_upwards [recoil_action G.recoil D R he, hwf a,
      (recoilTurn_preserving R).quasiMeasurePreserving.ae (hvf (a.1,flip a.2))]
      with q hq hwl hvl
    exact hwl.trans (hq.trans (congrArg D hvl.symm))
  let μ := (O).frame.μ.prod (volume : Measure Four)
  let left := W.transform a
  let right := fun q : Mat3 × Four => D (V.transform (a.1,flip a.2) (gMap q.1, recoilTurn R q.2))
  let : MeasurableSpace x.H.E := borel x.H.E
  let : BorelSpace x.H.E := ⟨rfl⟩
  have hl : AEMeasurable left μ := (W.square a).aestronglyMeasurable.aemeasurable
  have hr : AEMeasurable right μ := D.continuous.measurable.comp_aemeasurable
    ((V.square (a.1,flip a.2)).aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
      p.quasiMeasurePreserving)
  have hm : hl.mk left =ᵐ[μ] hr.mk right := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hl.measurable_mk hr.measurable_mk)).mpr
    filter_upwards [hh, Measure.ae_ae_eq_curry_of_prod hl.ae_eq_mk,
      Measure.ae_ae_eq_curry_of_prod hr.ae_eq_mk] with g he hl hr
    filter_upwards [he, hl, hr] with q he hl hr
    exact hl.symm.trans (he.trans hr)
  exact hl.ae_eq_mk.trans (hm.trans hr.ae_eq_mk.symm)

/-- The exact scalar comparison on the continued field, before integrating
the original recoil coordinates. The mirror bit, frame and centre are fixed. -/
def ContinuedSign (z : Slot) (v : x.H.E) : Prop :=
  ∀ a : PartnerFrame.Signs, ∀ᵐ q ∂(O).frame.μ.prod (volume : Measure Four),
    fieldContinued G (x.θ.boundary.symmetry.sign v) q.1 a z q.2 =
      x.θ.boundary.symmetry.sign (fieldContinued G v q.1 (a.1,!a.2) z q.2)

/-- The exact rest rotation on the continued field. The two signs and the
age are fixed, and the frame and centre rotate together. -/
def ContinuedRotation (L : Lorentz) (hL : L.L (1,0) = (1,0)) (z : Slot) (v : x.H.E) : Prop :=
  let I := inverseRotation (vacancyLorentzRotation L hL)
  ∀ a : PartnerFrame.Signs, ∀ᵐ q ∂(O).frame.μ.prod (volume : Measure Four),
    fieldContinued G (x.F.boost L v) q.1 a z q.2 =
      x.F.boost L (fieldContinued G v (rotMatrix I * q.1) a z (recoilTurn I.val q.2))

/-- Scalar covariance on the original stationary coefficient for every
incident for which the literal continued field has the scalar comparison. -/
theorem coefficientSign_of_continued (z : Slot) (v : x.H.E) (h : ContinuedSign A key G z v) :
    CoefficientSign (registeredStationaryCoefficient A key G z v)
      (registeredStationaryCoefficient A key G z (x.θ.boundary.symmetry.sign v)) := by
  apply coefficientSign_of_transform
  intro a
  exact transform_action A key G z v _ x.θ.boundary.symmetry.sign.toLinearIsometry.toContinuousLinearMap
    Bool.not id (LinearIsometryEquiv.refl ℝ Space3) (MeasurePreserving.id (O).frame.μ) a (h a)

/-- Proper-frame covariance on the original stationary coefficient for
every incident with the literal continued-field rotation comparison. -/
theorem coefficientRotation_of_continued (L : Lorentz) (hL : L.L (1,0) = (1,0)) (z : Slot)
    (v : x.H.E) (h : ContinuedRotation A key G L hL z v) :
    CoefficientRotation L hL (registeredStationaryCoefficient A key G z v)
      (registeredStationaryCoefficient A key G z (x.F.boost L v)) := by
  let I := inverseRotation (vacancyLorentzRotation L hL)
  apply coefficientRotation_of_transform
  intro a
  exact transform_action A key G z v _ (x.F.boost L).toLinearIsometry.toContinuousLinearMap
    id (fun g => rotMatrix I * g) I.val (rotFrame_preserving I (O).frame.uniform) a (h a)

private theorem restore_sign (X : Space3) (v : x.H.E) :
    restore x 0 X (x.θ.boundary.symmetry.sign v) = x.θ.boundary.symmetry.sign (restore x 0 X v) := by
  apply QG.Scalar.Scattering.wave_extensionality x.F
  intro n
  filter_upwards [restore_wave_momentum X (x.θ.boundary.symmetry.sign v) n,
    restore_wave_momentum X v n, RowSign.wave_sign x.θ.boundary.symmetry n v,
    RowSign.wave_sign x.θ.boundary.symmetry n (restore x 0 X v)] with k h₁ h₂ h₃ h₄
  funext σ
  rw [h₁ σ, h₃ σ, h₄ σ, h₂ σ]
  ring

private theorem restore_rotation (L : Lorentz) (hL : L.L (1,0) = (1,0)) (X : Space3)
    (v : x.H.E) :
    restore x 0 X (x.F.boost L v) =
      x.F.boost L (restore x 0 ((vacancyLorentzRotation L hL).val.symm X) v) := by
  let R := (vacancyLorentzRotation L hL).val
  apply QG.Scalar.Scattering.wave_extensionality x.F
  intro n
  have hRest := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving.ae
    (restore_wave_momentum (R.symm X) v n)
  filter_upwards [restore_wave_momentum X (x.F.boost L v) n, hRest,
    BindingSourceRotation.wave_boost_rest x.F L hL n v,
    BindingSourceRotation.wave_boost_rest x.F L hL n (restore x 0 (R.symm X) v)]
    with k h₁ h₂ h₃ h₄
  have hk : Body.momentum c (vacancyShellIsometry R.symm n k) = R.symm (Body.momentum c k) := by
    change c.length • ∑ j, R.symm (k j) = R.symm (c.length • ∑ j, k j)
    rw [map_smul, map_sum]
  funext σ
  change ∀ σ, x.F.wave n (x.F.boost L v) k σ =
    BindingSourceRotation.spinMix R (x.F.wave n v (vacancyShellIsometry R.symm n k)) σ at h₃
  change ∀ σ, x.F.wave n (x.F.boost L (restore x 0 (R.symm X) v)) k σ =
    BindingSourceRotation.spinMix R
      (x.F.wave n (restore x 0 (R.symm X) v) (vacancyShellIsometry R.symm n k)) σ at h₄
  rw [h₁ σ, h₃ σ, h₄ σ]
  change ∀ σ, x.F.wave n (restore x 0 (R.symm X) v) (vacancyShellIsometry R.symm n k) σ =
    cis (-⟪R.symm X,Body.momentum c (vacancyShellIsometry R.symm n k)⟫_ℝ) *
      x.F.wave n v (vacancyShellIsometry R.symm n k) σ at h₂
  simp only [BindingSourceRotation.spinMix, h₂, hk, LinearIsometryEquiv.inner_map_map, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- The scalar comparison needs only the finite sum after the original
pack or stored action and before the common centre restoration. -/
theorem continuedSign_of_placed (z : Slot) (v : x.H.E)
    (h : ∀ a : PartnerFrame.Signs, ∀ᵐ q ∂(O).frame.μ.prod (volume : Measure Four),
      (∑ l, G.place z l (travelling G (x.θ.boundary.symmetry.sign v) q.1 a z l q.2)) =
        x.θ.boundary.symmetry.sign
          (∑ l, G.place z l (travelling G v q.1 (a.1,!a.2) z l q.2))) :
    ContinuedSign A key G z v := by
  intro a
  filter_upwards [h a] with q hq
  rw [fieldContinued, fieldContinued, hq, restore_sign]

/-- The proper-frame comparison needs only the finite sum after the
original pack or stored action, with the inverse centre and frame. -/
theorem continuedRotation_of_placed (L : Lorentz) (hL : L.L (1,0) = (1,0)) (z : Slot)
    (v : x.H.E)
    (h : let I := inverseRotation (vacancyLorentzRotation L hL)
      ∀ a : PartnerFrame.Signs, ∀ᵐ q ∂(O).frame.μ.prod (volume : Measure Four),
        (∑ l, G.place z l (travelling G (x.F.boost L v) q.1 a z l q.2)) =
          x.F.boost L (∑ l, G.place z l (travelling G v (rotMatrix I * q.1) a z l
            (recoilTurn I.val q.2)))) :
    ContinuedRotation A key G L hL z v := by
  intro a
  filter_upwards [h a] with q hq
  rw [fieldContinued, fieldContinued, hq, restore_rotation L hL]
  rfl

section NativeOptics

open PhysicalRecoilEventCovariance (completedFrozenInput frozenNativeColumn nativeRecoilFourier)
open PhysicalFrozenChart (frozenInputProjection lift)
open PhysicalStationaryLink (FeedInputs source)
open private completed completed_spec from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryLink
open private preplacement_frozenNativeColumn from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryIncidentCoordinates
open OpeningInactiveStore (ReleasedRead)
open QG.Canonical.BH.IdleLaw (Table)
open QG.Canonical.BH.OldSource (Points)
open QG.Scalar.Barriers.ApertureCoherentLift (system_frozenOptical system_frozenOptical_onPair)
open private opticalColumn opticalColumn_memLp from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFeedBeforePlacement

variable {a : QG.Canonical.BH.Inputs B} (s : Live B)

/-- Conjugacy of the original right-hand frozen operation on the original
incident factor. The label on the right is the one before pullback. -/
def RightOpticalAction (U : Unitary x.H x.H) (q q' : Front.Fine) : Prop :=
  ∀ z : x.H.E,
    a.released.frozen (SpatialInput.oldLabel q) (a.released.incident.field.symm (U z)) =
      U (a.released.frozen (SpatialInput.oldLabel q') (a.released.incident.field.symm z))

/-- The exact right optical equation gives covariance on the original
paired carrier when the same residual split and regrouping intertwine. -/
theorem frozenOptical_of_right (U : Unitary x.H x.H) (q q' : Front.Fine)
    (hPair : ∀ d z : x.H.E, U ((a.released.placement (r s.val.1)).residual.pair d z) = (a.released.placement (r s.val.1)).residual.pair (U d) (U z))
    (hRegroup : ∀ z : x.H.E, ((a.released.placement (r s.val.1)).travel s.val.1).regroup (U z) =
      U (((a.released.placement (r s.val.1)).travel s.val.1).regroup z))
    (hRight : RightOpticalAction (a := a) U q q') (v : x.H.E) :
    system_frozenOptical a s.val.1 q (U v) = U (system_frozenOptical a s.val.1 q' v) := by
  let M : Op x.H := (system_frozenOptical a s.val.1 q).toContinuousLinearMap.comp
    U.toLinearIsometry.toContinuousLinearMap
  let N : Op x.H := U.toLinearIsometry.toContinuousLinearMap.comp
    (system_frozenOptical a s.val.1 q').toContinuousLinearMap
  have hEq : M = N := by
    apply onTotal (QG.Witness.pairTotal (a.released.placement (r s.val.1)).residual)
    rintro ⟨d,z⟩
    change system_frozenOptical a s.val.1 q (U ((a.released.placement (r s.val.1)).residual.pair d z)) =
      U (system_frozenOptical a s.val.1 q' ((a.released.placement (r s.val.1)).residual.pair d z))
    rw [hPair, system_frozenOptical_onPair, system_frozenOptical_onPair]
    rw [hRight z, ← hPair, hRegroup]
  exact DFunLike.congr_fun hEq v

variable [SFinite (a.released.placement (r s.val.1)).labelMeasure]
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)

/-- The native column on the original completed input inherits a label
and centre action from the exact completed input and right optical data. -/
theorem frozenNativeColumn_of_completed (T : Table B) (U : Unitary x.H x.H)
    (label : Front.Fine → Front.Fine) (turn : Space3 ≃ₗᵢ[ℝ] Space3)
    (hLabel : MeasurePreserving label (a.released.placement (r s.val.1)).labelMeasure (a.released.placement (r s.val.1)).labelMeasure)
    (hPair : ∀ d z : x.H.E, U ((a.released.placement (r s.val.1)).residual.pair d z) = (a.released.placement (r s.val.1)).residual.pair (U d) (U z))
    (hRegroup : ∀ z : x.H.E, ((a.released.placement (r s.val.1)).travel s.val.1).regroup (U z) =
      U (((a.released.placement (r s.val.1)).travel s.val.1).regroup z))
    (hRight : ∀ᵐ l ∂(a.released.placement (r s.val.1)).labelMeasure, RightOpticalAction (a := a) U l (label l))
    (v : x.H.E)
    (hInput : ∀ᵐ q : Points ∂(a.released.placement (r s.val.1)).labelMeasure.prod (volume : Measure Four),
      completedFrozenInput s reads (U v) q =
        U (completedFrozenInput s reads v (label q.1, recoilTurn turn q.2))) :
    ∀ᵐ q : Points ∂(a.released.placement (r s.val.1)).labelMeasure.prod (volume : Measure Four),
      frozenNativeColumn reads s T (U v) q =
        U (frozenNativeColumn reads s T v (label q.1, recoilTurn turn q.2)) := by
  have h (w : x.H.E) : ∀ᵐ q : Points ∂(a.released.placement (r s.val.1)).labelMeasure.prod (volume : Measure Four),
      frozenNativeColumn reads s T w q = opticalColumn reads s w q :=
    (opticalColumn_memLp reads s T w).coeFn_toLp
  have hPull := (hLabel.prod (recoilTurn_preserving turn)).quasiMeasurePreserving.ae (h v)
  have hOpt := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Four))).ae hRight
  filter_upwards [h (U v), hPull, hInput, hOpt] with q hq hq' hInput hRight
  change frozenNativeColumn reads s T v (label q.1, recoilTurn turn q.2) =
    opticalColumn reads s v (label q.1, recoilTurn turn q.2) at hq'
  rw [hq, hq']
  change system_frozenOptical a s.val.1 q.1 (completedFrozenInput s reads (U v) q) =
    U (system_frozenOptical a s.val.1 (label q.1)
      (completedFrozenInput s reads v (label q.1, recoilTurn turn q.2)))
  rw [hInput]
  exact frozenOptical_of_right s U q.1 (label q.1) hPair hRegroup hRight _

section Source

variable {cal : IncidentCalibration.OnInputs a} {A : Family B}
  [∀ k : Live B, IsSeparable (a.released.placement (r k.val.1)).labelMeasure]
  [∀ k : Live B, SFinite (a.released.placement (r k.val.1)).labelMeasure]
  (inputs : ∀ k : Live B, FeedInputs (p := p) cal A k)

omit [SFinite (a.released.placement (r s.val.1)).labelMeasure] in
/-- Identify the lifted whole field of the original stationary source
with the very same frozen native column on its completed labelled split. -/
theorem source_lift_eq_frozenNativeColumn (v : x.H.E) :
    lift (completed inputs s) (inputs s).divide ((source reads inputs s).whole v) =
      frozenNativeColumn reads s A.table v := by
  exact preplacement_frozenNativeColumn reads s (completed inputs s) (inputs s).divide
    (completed_spec inputs s).2.1 (inputs s).bodies (inputs s).admission
    (inputs s).partner (inputs s).exit v

/-- On the original frozen input slices, combine the checked native
momentum reduction with the scalar and proper-frame continuation laws. -/
theorem frozenRows_of_completed_and_continued
    (hMomentum : ∀ (U : Set Space3), MeasurableSet U → ∀ (k : Live B) (v : x.H.E),
      frozenInputProjection reads k v = v →
        ∀ᵐ q : Four ∂volume, ∀ᵐ l ∂(a.released.placement (r k.val.1)).labelMeasure,
          let μ := (a.released.placement (r k.val.1)).labelMeasure
          nativeRecoilFourier μ (completedFrozenInput k reads (momentumCut U v)) (l,q) =
            if (c.hbar / c.length) • q.2 ∈ U then
              nativeRecoilFourier μ (completedFrozenInput k reads v) (l,q) else 0)
    (hSign : ∀ (k : Live B) (v : x.H.E), frozenInputProjection reads k v = v →
      ∀ z : Slot, ContinuedSign A k (source reads inputs k) z v)
    (hRotation : ∀ (L : Lorentz) (hL : L.L (1,0) = (1,0)) (k : Live B) (v : x.H.E),
      frozenInputProjection reads k v = v →
      ∀ z : Slot, ContinuedRotation A k (source reads inputs k) L hL z v) :
    PhysicalAdmittedColumnActions.FrozenRowActions reads A (source reads inputs) where
  momentum U hU k v hv z :=
    PhysicalAdmittedColumnActions.frozenRowMomentum_of_completedInput reads inputs U hU k v
      (hMomentum U hU k v hv) z
  scalar k v hv z := coefficientSign_of_continued A k (source reads inputs k) z v (hSign k v hv z)
  rotation L hL k v hv z :=
    coefficientRotation_of_continued A k (source reads inputs k) L hL z v (hRotation L hL k v hv z)

end Source

end NativeOptics

end QG.Scalar.Microscopic.PhysicalFrozenOpticalActions
