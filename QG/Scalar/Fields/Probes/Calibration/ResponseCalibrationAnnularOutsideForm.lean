import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionRowFubini
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionPairAnchor
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAnnularProfile

/-! Factor the installed row through the original physical outside annihilators. -/

noncomputable section
set_option quotPrecheck false
open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition

theorem responseCalibration_positionOutsideProfile_eq_raw {H : Hilbert}
    (S : Sectors H) (c : Constants) (r a : ℝ) {B : Set Space3} (hB : MeasurableSet B)
    (ha : 0 < a) (hr : 0 ≤ r) (n m : ℕ) (mark : Option Bool) (v : H.E)
    (d : Spins 1) (b : Space3) :
    let R := responseCalibrationOutsideMarkedRow S (n+m) c ha hr hB mark v d b
    ∀ᵐ z : Modes n × Modes m ∂(dm n).prod (dm m),
      responseCalibrationPositionOutsideProfile S c r a B n m mark v d (z,b) =
        raw (S.wave (n+m) R) z.1 z.2 := by
  intro R
  have he := (join_preserving n m).quasiMeasurePreserving.ae
    (responseCalibration_outsideMarkedRow_wave S (n+m) c ha hr hB mark v d b)
  filter_upwards [he] with z hz
  change S.wave (n+m) R (Removal.join z.1 z.2).1 (Removal.join z.1 z.2).2 = _ at hz
  rw [responseCalibration_positionOutsideProfile_eq]
  dsimp only [Function.uncurry] at hz
  dsimp only
  rw [← hz]
  rfl

end QG.Scalar.Fields

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields Recognition FittedTaylorWickSymmetry Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet
open private installedRawRow_out installedRawRow_in from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawSpectatorRow
open private rawActiveCut rawActiveCut_finite from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawBounds

variable {j : ℕ} (c : Constants) (B : Assignment j) (L r : ℝ) (ε : Fin 3 → Bool)
    {H : Hilbert} (S : Sectors H) (m : ℕ)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)
local notation "ω" => responseCalibrationInstalledSlots ε

/-- The exact five-leg form on the two states after removal of the exterior
annihilator. Its raw factors use the remaining original total sectors. -/
def installedPositionMiddleForm (mark : Fin 5 → Option Bool) (b : Space3)
    (x y : H.E) : ℂ :=
  ∫ z : ResponseCalibrationMiddleModes (i+1) (o+1) m,
    installedPositionMiddleKernel c B L r ε mark b z.1.1 z.1.2 *
      conj (raw (S.wave (o+1+m) y) z.1.1 z.2) * raw (S.wave (i+1+m) x) z.1.2 z.2
        ∂responseCalibrationMiddleMeasure (i+1) (o+1) m

/-- The two original outside states at the same spin and anchor. Their
inputs may already carry any endpoint energy or number projections. -/
abbrev installedPositionOutside (n : ℕ) (hr : 0 ≤ r) (mark : Option Bool)
    (x : H.E) (d : Spins 1) (b : Space3) :=
  responseCalibrationOutsideMarkedRow S (n+m) c (radius_pos B.1) hr
    (unitBand_measurable j) mark x d b

set_option maxHeartbeats 300000 in
theorem installedPositionMiddleForm_profiles (hr : 0 ≤ r)
    (mark : ResponseCalibrationSevenSlots → Option Bool) (x y : H.E) (d : Spins 1) (b : Space3) :
    let U := installedPositionOutside c B r S m (i+1) hr (mark (.inl 1)) x d b
    let V := installedPositionOutside c B r S m (o+1) hr (mark (.inl 0)) y d b
    let F := responseCalibrationPositionOutsideProfile S c r (radius B.1) (unitBand j)
      (o+1) m (mark (.inl 0)) y
    let G := responseCalibrationPositionOutsideProfile S c r (radius B.1) (unitBand j)
      (i+1) m (mark (.inl 1)) x
    installedPositionMiddleForm c B L r ε S m (fun t => mark (.inr t)) b U V =
      ∫ z : ResponseCalibrationMiddleModes (i+1) (o+1) m,
        installedPositionMiddleKernel c B L r ε (fun t => mark (.inr t)) b z.1.1 z.1.2 *
          conj (F d ((z.1.1,z.2),b)) * G d ((z.1.2,z.2),b)
            ∂responseCalibrationMiddleMeasure (i+1) (o+1) m := by
  intro U V F G
  have hOut := (installedRawRow_out (o+1) (i+1) m).ae
    (responseCalibration_positionOutsideProfile_eq_raw S c r (radius B.1) (unitBand_measurable j)
      (radius_pos B.1) hr (o+1) m (mark (.inl 0)) y d b)
  have hIn := (installedRawRow_in (o+1) (i+1) m).ae
    (responseCalibration_positionOutsideProfile_eq_raw S c r (radius B.1) (unitBand_measurable j)
      (radius_pos B.1) hr (i+1) m (mark (.inl 1)) x d b)
  unfold installedPositionMiddleForm
  apply integral_congr_ae
  filter_upwards [hOut,hIn] with z ho hi
  change F d ((z.1.1,z.2),b) = _ at ho
  change G d ((z.1.2,z.2),b) = _ at hi
  rw [ho, hi]

set_option maxHeartbeats 300000 in
theorem installedPositionMiddleForm_outside_integrable (hL : 0 < L) (hr : 0 < r)
    (mark : ResponseCalibrationSevenSlots → Option Bool) (x y : H.E) (d : Spins 1) :
    let F := responseCalibrationPositionOutsideProfile S c r (radius B.1) (unitBand j)
      (o+1) m (mark (.inl 0)) y
    let G := responseCalibrationPositionOutsideProfile S c r (radius B.1) (unitBand j)
      (i+1) m (mark (.inl 1)) x
    (∀ᵐ b ∂volume, Integrable (fun z : ResponseCalibrationMiddleModes (i+1) (o+1) m =>
      installedPositionMiddleKernel c B L r ε (fun t => mark (.inr t)) b z.1.1 z.1.2 *
        conj (F d ((z.1.1,z.2),b)) * G d ((z.1.2,z.2),b))
        (responseCalibrationMiddleMeasure (i+1) (o+1) m)) ∧
    Integrable (fun b =>
      installedPositionMiddleForm c B L r ε S m (fun t => mark (.inr t)) b
        (installedPositionOutside c B r S m (i+1) hr.le (mark (.inl 1)) x d b)
        (installedPositionOutside c B r S m (o+1) hr.le (mark (.inl 0)) y d b)) := by
  let p := o+1
  let n := i+1
  let α := dm p
  let β := dm n
  let τ := dm m
  let U := rawActiveCut j p
  let V := rawActiveCut j n
  let Z := ResponseCalibrationMiddleModes n p m
  let J : Z × Space3 → Space3 × (Modes (o+1) × Modes (i+1)) := fun z => (z.2,z.1.1)
  have hJ : Measurable J := measurable_snd.prodMk measurable_fst.fst
  obtain ⟨C, hC, hMeas, hBound, hSupport⟩ := installedPositionMiddleKernel_bounds c B L r ε hL hr.ne'
  let middleMark : Fin 5 → Option Bool := fun t => mark (.inr t)
  let M := (fun z : Space3 × (Modes (o+1) × Modes (i+1)) =>
    installedPositionMiddleKernel c B L r ε middleMark z.1 z.2.1 z.2.2) ∘ J
  have hM := (hMeas middleMark).comp hJ
  let F := responseCalibrationPositionOutsideProfile S c r (radius B.1) (unitBand j)
    p m (mark (.inl 0)) y d
  let G := responseCalibrationPositionOutsideProfile S c r (radius B.1) (unitBand j)
    n m (mark (.inl 1)) x d
  have hF := (responseCalibration_positionOutsideProfile_weighted S c r (radius B.1) (unitBand j)
    (unitBand_measurable j) (radius_pos B.1) hr.le p m (mark (.inl 0)) y).1 d
  have hG := (responseCalibration_positionOutsideProfile_weighted S c r (radius B.1) (unitBand j)
    (unitBand_measurable j) (radius_pos B.1) hr.le n m (mark (.inl 1)) x).1 d
  have hU : MeasurableSet U := measurable_fst (trialLegSet_measurable (unitBand_measurable j) p)
  have hV : MeasurableSet V := measurable_fst (trialLegSet_measurable (unitBand_measurable j) n)
  let _ : SigmaFinite α := instSigmaFiniteModesDm p
  let _ : SigmaFinite β := instSigmaFiniteModesDm n
  let _ : SigmaFinite τ := instSigmaFiniteModesDm m
  have h := responseCalibration_positionPair_anchor (α := α) (β := β) (τ := τ)
    (ξ := volume) (f := F) (g := G) (K := M) hU hV (rawActiveCut_finite j p) (rawActiveCut_finite j n)
    hF hG hC hM.aestronglyMeasurable (fun z => hBound middleMark z.2 z.1.1.1 z.1.1.2)
    (fun z hz => hSupport middleMark z.2 z.1.1.1 z.1.1.2 hz)
  exact ⟨h.1, h.2.1.congr (ae_of_all _ fun b =>
    (installedPositionMiddleForm_profiles c B L r ε S m hr.le mark x y d b).symm)⟩

end QG.Scalar.Scattering.ParticleCalibration
