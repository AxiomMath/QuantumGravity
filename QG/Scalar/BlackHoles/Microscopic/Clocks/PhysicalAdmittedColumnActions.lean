import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryEnergyInstallation
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryPutMomentum
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSecondActions
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningCoefficientActions
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.NativeFrozenMomentum

/-! Physical action comparisons for the literal installed stationary slot columns. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical QG.Canonical.PolygonView QG.Scalar.Binding
open QG.Canonical.BH.IdleLaw (Opening Feed Live places polygonMeasure)
open scoped Classical BigOperators InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalAdmittedColumnActions

set_option autoImplicit false
set_option maxHeartbeats 1000000

open QG.Scalar.Integration (PhysicalPolygonReadData registeredStationaryCoefficient registeredStationaryPlaces_iff)
open PhysicalPolygonRead (Coefficients OrderedEq OrderedCoordinates coordinatesOnly orderedWave
  ordered_sampling orderedMomentumEq_of_rows chart_factor_pos chart_pull_ae)
open PhysicalOrderedSlotRealization (packedWave_installed literalColumn literalColumns_sum_of_places
  places_iff_part_eq)
open PhysicalStationaryInsertionMomentum (CoefficientMomentum places_momentum)
open PhysicalStationaryOpening (Family)
open BindingSourceRotation (wave_boost_rest spinMix spinWeight)
open private momentumCut from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions
open private coordinates_qmp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonLinearity
open private carrierSign weight_insert wave_signResidual
  from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedSymmetries
open private ChartRotation ChartRotation.domain rotMatrix rotRow inverseRotation rotRow_inverse inverseRotation_inverse
  rotRow_preserving occupied_rotate supported_rotate shell_inverse insert_rotate factor_rotate
  profile_rotate ttWeight spinMix_insert placed_sum opening_rotation
  from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : Opening B s}

/-- The residual parity includes the sign of the optional carrier scalar of
the same shape. The equation is on the original coefficient measure. -/
def CoefficientSign (V W : Coefficients P) : Prop :=
  ∀ᵐ q ∂polygonMeasure P.frame.μ,
    W q = carrierSign (P.polygonChart.oddShape q.2.2.2) • x.θ.boundary.symmetry.sign (V q)

private def rotateIndex (R : VacancyRotation) (q : PhysicalPolygonRead.Base) : PhysicalPolygonRead.Base :=
  (rotMatrix R * q.1, R.val q.2.1, q.2.2)

private theorem rotateIndex_coordinates (R : VacancyRotation) (a : Row) :
    rotateIndex R (coordinatesOnly a) = coordinatesOnly (rotRow R a) := rfl

/-- The residual rotates by the actual Fock boost and pulls back frame and
carrier momentum by its inverse, keeping the same price and shape. -/
def CoefficientRotation (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (V W : Coefficients P) : Prop :=
  ∀ᵐ q ∂polygonMeasure P.frame.μ,
    W q = x.F.boost L (V (rotateIndex (inverseRotation (vacancyLorentzRotation L hL)) q))

/-- Scalar parity on the installed packed slot from its exact original
coefficient equation, including both ordered parity branches. -/
theorem slotInsertion_sign (K : PhysicalPolygonReadData P)
    (z : Slot) (u u' : (K.insertion.space z).E)
    (hC : CoefficientSign (K.insertion.read z u) (K.insertion.read z u')) :
    x.θ.boundary.symmetry.sign (K.insertion.slotInsertion z u) = K.insertion.slotInsertion z u' := by
  let A := P.polygonChart
  let v := K.insertion.slotInsertion z u
  let v' := K.insertion.slotInsertion z u'
  let S := x.θ.boundary.symmetry.sign
  let W := packedWave_installed K
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  have hOcc : PhysicalPolygonRead.IsOccupied A (S v) := by
    intro n
    filter_upwards [W.occupied z u n, RowSign.wave_sign x.θ.boundary.symmetry n v] with k hk hs σ hn
    exact hk σ (fun hz => hn (by rw [hs σ, hz, mul_zero]))
  apply K.coordinates.determines _ _ hOcc (W.occupied z u')
  apply orderedMomentumEq_of_rows A
  intro odd
  have hWave (n : ℕ) := Measure.ae_ae_of_ae_prod
    ((ordered_sampling c odd n (A.momenta '' A.domain odd)).ae
      (RowSign.wave_sign x.θ.boundary.symmetry (16 + scalarCount odd + n) v))
  have hWave := chart_pull_ae A (K.coordinates.jacobianMeasurable odd) (ae_all_iff.mpr hWave)
  filter_upwards [W.ordered odd z u, W.ordered odd z u', hWave, (coordinates_qmp odd).ae hC]
    with a hv hv' hw hC ha n
  have hC' : K.insertion.read z u' (coordinatesOnly a) =
      carrierSign odd • S (K.insertion.read z u (coordinatesOnly a)) := by
    have ho := (A.regular odd a ha).2.2.2.1
    change K.insertion.read z u' (coordinatesOnly a) =
      carrierSign (A.oddShape a.shape) • S (K.insertion.read z u (coordinatesOnly a)) at hC
    rwa [ho] at hC
  filter_upwards [hv ha n, hv' ha n, hw ha n,
    wave_signResidual odd (K.insertion.read z u (coordinatesOnly a)) n]
    with k hv hv' hw hr σ τ
  apply smul_right_injective (M := ℂ) (chart_factor_pos (c := c) A ha n).ne'
  have hs := hw (insertSpins odd τ σ)
  change orderedWave odd n (S v) (A.momenta a) k σ τ =
    RowSign.weight (insertSpins odd τ σ) * orderedWave odd n v (A.momenta a) k σ τ at hs
  change A.factor c odd n a • orderedWave odd n (S v) (A.momenta a) k σ τ =
    A.factor c odd n a • orderedWave odd n v' (A.momenta a) k σ τ
  rw [hs, weight_insert, hv' σ τ, hC', hr σ]
  have h := hv σ τ
  simp only [Complex.real_smul] at h ⊢
  rw [mul_left_comm, h]
  split <;> simp_all only [zero_mul, mul_assoc, mul_left_comm, mul_comm]

/-- A proper rotation of the original installed packed slot. The common
arm selector depends only on the unchanged shape. -/
private theorem slotInsertion_rotation (K : PhysicalPolygonReadData P)
    (D : ChartRotation P.polygonChart) (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (z : Slot) (u u' : (K.insertion.space z).E)
    (hC : CoefficientRotation L hL (K.insertion.read z u) (K.insertion.read z u')) :
    x.F.boost L (K.insertion.slotInsertion z u) = K.insertion.slotInsertion z u' := by
  let A := P.polygonChart
  let v := K.insertion.slotInsertion z u
  let v' := K.insertion.slotInsertion z u'
  let W := packedWave_installed K
  let R := vacancyLorentzRotation L hL
  let I := inverseRotation R
  let S := x.F.boost L
  have hμ := P.frame.uniform
  let : IsProbabilityMeasure P.frame.μ := hμ.1
  have hOcc : PhysicalPolygonRead.IsOccupied A (S v) :=
    supported_rotate L hL (W.occupied z u) (fun _ _ _ _ hm ho => occupied_rotate D R hm ho)
  apply K.coordinates.determines _ _ hOcc (W.occupied z u')
  apply orderedMomentumEq_of_rows A
  intro odd
  let mp := (rotRow_preserving R hμ odd).quasiMeasurePreserving
  have hw (n : ℕ) := Measure.ae_ae_of_ae_prod
    ((ordered_sampling c odd n (A.momenta '' A.domain odd)).ae
      (wave_boost_rest x.F L hL (16 + scalarCount odd + n) v))
  have hw := mp.ae (chart_pull_ae A (K.coordinates.jacobianMeasurable odd) (ae_all_iff.mpr hw))
  have hRows : ∀ᵐ a ∂rows P.frame.μ odd, a ∈ A.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ τ,
        orderedWave odd n (S v) (A.momenta (rotRow R a)) (vacancyShellIsometry R.val n k) σ τ =
        orderedWave odd n v' (A.momenta (rotRow R a)) (vacancyShellIsometry R.val n k) σ τ := by
    filter_upwards [W.ordered odd z u, mp.ae (W.ordered odd z u'), hw,
      mp.ae ((coordinates_qmp odd).ae hC)] with a hv hv' hw hC ha n
    have hRa := ChartRotation.domain D R odd a ha
    have hC' : K.insertion.read z u' (coordinatesOnly (rotRow R a)) =
        S (K.insertion.read z u (coordinatesOnly a)) := by
      change _ = S (K.insertion.read z u (rotateIndex I (coordinatesOnly (rotRow R a)))) at hC
      rwa [rotateIndex_coordinates, rotRow_inverse] at hC
    let mk := (vacancyShellIsometry_measurePreserving R.val n).quasiMeasurePreserving
    have hr := mk.ae (wave_boost_rest x.F L hL n (K.insertion.read z u (coordinatesOnly a)))
    filter_upwards [hv ha n, mk.ae (hv' hRa n), mk.ae (hw hRa n), hr]
      with k hv hv' hw hr σ τ
    have hh := hw (insertSpins odd τ σ)
    change orderedWave odd n (S v) (A.momenta (rotRow R a))
      (vacancyShellIsometry R.val n k) σ τ =
      spinMix R.val (x.F.wave (16 + scalarCount odd + n) v
        (vacancyShellIsometry R.val.symm _ (insertMomenta c odd (A.momenta (rotRow R a))
          (vacancyShellIsometry R.val n k)))) (insertSpins odd τ σ) at hh
    rw [insert_rotate D R ha, shell_inverse] at hh
    have hr' := hr σ
    change x.F.wave n (S (K.insertion.read z u (coordinatesOnly a)))
      (vacancyShellIsometry R.val n k) σ =
      spinMix R.val (x.F.wave n (K.insertion.read z u (coordinatesOnly a))
        (vacancyShellIsometry R.val.symm n (vacancyShellIsometry R.val n k))) σ at hr'
    rw [shell_inverse] at hr'
    apply smul_right_injective (M := ℂ) (chart_factor_pos (c := c) A hRa n).ne'
    change A.factor c odd n (rotRow R a) •
      orderedWave odd n (S v) (A.momenta (rotRow R a)) (vacancyShellIsometry R.val n k) σ τ =
      A.factor c odd n (rotRow R a) •
        orderedWave odd n v' (A.momenta (rotRow R a)) (vacancyShellIsometry R.val n k) σ τ
    rw [hh, hv' σ τ, factor_rotate D R ha, spinMix_insert, hC', hr']
    by_cases hArm : P.polygonChart.armAt a.shape = arm z
    · have hArm' : P.polygonChart.armAt (rotRow R a).shape = arm z := hArm
      simp only [ite_eq_left hArm, Complex.real_smul] at hv
      simp only [ite_eq_left hArm', Complex.real_smul]
      rw [profile_rotate D R ha]
      have ht (η : Fin 16 → Axis × Axis) (ρ : Spins n) :
          (A.factor c odd n a : ℂ) * x.F.wave (16 + scalarCount odd + n) v
            (insertMomenta c odd (A.momenta a) k) (insertSpins odd η ρ) =
          (A.profile odd a η : ℂ) * (1 * x.F.wave n
            (K.insertion.read z u (coordinatesOnly a)) k ρ) := by
        simpa only [one_mul, orderedWave] using hv ρ η
      simpa only [one_mul, spinMix] using
        (placed_sum _ 1 _ (ttWeight R τ) (spinWeight R.val σ) _ _ ht)
    · have hArm' : P.polygonChart.armAt (rotRow R a).shape ≠ arm z := hArm
      simp only [ite_eq_right hArm] at hv
      simp only [ite_eq_right hArm', Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_eq_zero fun η _ => Finset.sum_eq_zero fun ρ _ => ?_
      rw [mul_left_comm]
      have hh : (A.factor c odd n a : ℂ) * x.F.wave (16 + scalarCount odd + n) v
          (insertMomenta c odd (A.momenta a) k) (insertSpins odd η ρ) = 0 := hv ρ η
      rw [hh, mul_zero]
  have hRows := (rotRow_preserving I hμ odd).quasiMeasurePreserving.ae hRows
  have hback (a : Row) : rotRow R (rotRow I a) = a := by
    simpa only [I, inverseRotation_inverse] using rotRow_inverse I a
  filter_upwards [hRows] with a hrows ha n
  have hk := (vacancyShellIsometry_measurePreserving R.val.symm n).quasiMeasurePreserving.ae
    (hrows (ChartRotation.domain D I _ _ ha) n)
  have hi (k : Shell n) : vacancyShellIsometry R.val n (vacancyShellIsometry R.val.symm n k) = k :=
    shell_inverse R.val.symm k
  simpa only [hback, hi] using hk

section Native

open OpeningInactiveStore (ReleasedRead NativeMaskAction positiveReleasedProject
  positiveReleasedProject_apply signedReleasedProject openingSpectrum
  inactiveLabel inactiveLabel_outside_active)
open ReleasedClockResolution (LateRange physicalReleased lateMask ambientNativeLateRead ambientNativeLateRead_released)
open PhysicalFrozenChart (frozenInputProjection)
open private negativeReleasedProject negativeReleasedProject_absorbed
  positiveReleasedProject_absorbed positiveReleasedProject_onReleased positiveReleasedProject_star signed_apart
  from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningProjector
open private keyEvent_measurable from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction

variable {a : QG.Canonical.BH.Inputs B}
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)

private theorem frozenInput_eq_positiveMask (key : Live B) :
    frozenInputProjection reads key =
      (reads key.val.1 key.property.1.1).spectral.P (PhysicalEmissionAction.keyEvent key) *
        positiveReleasedProject a key.property.1.1 := by
  let j := key.val.1
  let hj : B.clock.s.floor ≤ j := key.property.1.1
  let E := PhysicalEmissionAction.keyEvent key
  have hi : inactiveLabel j ∉ E := inactiveLabel_outside_active key.property univ
  have hZ : negativeReleasedProject a hj * signedLateProjection B true j = 0 := by
    rw [← negativeReleasedProject_absorbed, mul_assoc, signed_apart, mul_zero]
  change (OpeningInstallation.resolution reads j).P E * signedLateProjection B true j = _
  rw [OpeningInstallation.resolution_active reads hj]
  change (((reads j hj).spectral.P E * signedReleasedProject a hj) +
    (if inactiveLabel j ∈ E then 1 - signedReleasedProject a hj else 0)) *
      signedLateProjection B true j = _
  rw [ite_eq_right hi, add_zero, mul_assoc, signedReleasedProject, add_mul,
    positiveReleasedProject_absorbed, hZ, add_zero]
  rfl

private theorem positiveReleased_commutes_of_native {j : ℕ} {hj : B.clock.s.floor ≤ j}
    {T : Op x.H} (N : NativeMaskAction a hj T) (Nadj : NativeMaskAction a hj T.adjoint) :
    Commute (positiveReleasedProject a hj) T := by
  let Q := positiveReleasedProject a hj
  have hinv (D : Op x.H) (N : NativeMaskAction a hj D) : Q * (D * Q) = D * Q := by
    ext v
    change Q (D (Q v)) = D (Q v)
    rw [show Q v = _ from positiveReleasedProject_apply v, N.physical, positiveReleasedProject_onReleased]
  have hQ : star Q = Q := (positiveReleasedProject_star (a := a) (hj := hj)).isSelfAdjoint.star_eq
  have hstar : star T.adjoint = T := ContinuousLinearMap.adjoint_adjoint T
  have h' : (Q * T) * Q = Q * T := by
    simpa only [star_mul, hQ, hstar] using congrArg star (hinv T.adjoint Nadj)
  exact h'.symm.trans ((mul_assoc Q T Q).trans (hinv T N))

/-- A native action and its adjoint reduce the frozen live-key slice.
The key projection has the original positive released projector as its
right factor. -/
theorem frozenInput_commutes_of_native (key : Live B) {T : Op x.H}
    (N : NativeMaskAction a key.property.1.1 T)
    (Nadj : NativeMaskAction a key.property.1.1 T.adjoint) :
    Commute (frozenInputProjection reads key) T := by
  let R := reads key.val.1 key.property.1.1
  let Q := positiveReleasedProject a key.property.1.1
  let E := PhysicalEmissionAction.keyEvent key
  have hE : MeasurableSet E := keyEvent_measurable key
  have hQ := positiveReleased_commutes_of_native N Nadj
  rw [frozenInput_eq_positiveMask]
  ext v
  change R.spectral.P E (Q (T v)) = T (R.spectral.P E (Q v))
  rw [show Q (T v) = T (Q v) from DFunLike.congr_fun hQ.eq v]
  let g : LateRange a key.property.1.1 := ambientNativeLateRead a key.property.1.1 v
  have hg : Q v = physicalReleased g := positiveReleasedProject_apply v
  have hMask (w : LateRange a key.property.1.1) :
      R.spectral.P E (physicalReleased w) = physicalReleased (lateMask hE w) := R.masks E hE w
  rw [hg, N.physical g, hMask, hMask, N.physical (lateMask hE g), N.commutes_mask hE]

end Native

section Installation

open OpeningInactiveStore (ReleasedRead NativeMaskAction)
open PhysicalFrozenChart (frozenInputProjection)
open PhysicalPreplacementAction (SliceIntertwines PlacementActions positive_commutes signed_covariance)
open private positive_hasSum from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedActions
open PhysicalStationaryEnergyInstallation (slicePlacements positiveRead admittedRead energyReads)
open PhysicalStationaryPackedInsertion (SameArmGram)
open PhysicalPolygonResidualSupport (Windows)
open PhysicalPolygonSlotGram (SlotProfile)
open PhysicalPolygonOccupationScreen (Admitted)
open RadialEmissionBank (PhysicalSources FactorInputs)
open private inverse_boost from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation
open private vacancyInverse_rest from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation
open private momentum_adjoint boost_adjoint from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions

variable {a : QG.Canonical.BH.Inputs B} {b : Radius} {p : Body.Calibration b}
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)
  (A : Family B) (G : ∀ key : Live B, Feed p (A.table.atKey key))

private theorem literalColumn_action (key : Live B) (K : PhysicalPolygonReadData (A.table.atKey key))
    (hw : Windows key.val (G key).bodies.C)
    (profiles : ∀ z, SlotProfile K.insertion (Admitted (A.table.atKey key).polygonChart c) z)
    (D : Op x.H) (C : Coefficients (A.table.atKey key) → Coefficients (A.table.atKey key) → Prop)
    (slot : ∀ (z : Slot) (u u' : (K.insertion.space z).E),
      C (K.insertion.read z u) (K.insertion.read z u') →
        D (K.insertion.slotInsertion z u) = K.insertion.slotInsertion z u')
    {u u' y y' : x.H.E} (hy : places (G key) K.read u y) (hy' : places (G key) K.read u' y')
    (hC : ∀ z : Slot, C (registeredStationaryCoefficient A key (G key) z u)
      (registeredStationaryCoefficient A key (G key) z u')) (z : Slot) :
    D (literalColumn A key (G key) u hw z) = literalColumn A key (G key) u' hw z := by
  have h₁ := ((places_iff_part_eq A key (G key) u hw K profiles y).mp hy).2 z
  have h₂ := ((places_iff_part_eq A key (G key) u' hw K profiles y').mp hy').2 z
  rw [← h₁, ← h₂, PhysicalOrderedSlotRealization.part_eq_slotInsertion,
    PhysicalOrderedSlotRealization.part_eq_slotInsertion]
  apply slot
  change C (K.read.view z y) (K.read.view z y')
  rw [((registeredStationaryPlaces_iff A key (G key) K.read u y).mp hy).2 z,
    ((registeredStationaryPlaces_iff A key (G key) K.read u' y').mp hy').2 z]
  exact hC z

private theorem places_action (key : Live B) (K : PhysicalPolygonReadData (A.table.atKey key))
    (hw : Windows key.val (G key).bodies.C)
    (profiles : ∀ z, SlotProfile K.insertion (Admitted (A.table.atKey key).polygonChart c) z)
    (D : Op x.H) {u u' y y' : x.H.E} (hy : places (G key) K.read u y)
    (hy' : places (G key) K.read u' y')
    (h : ∀ z, D (literalColumn A key (G key) u hw z) = literalColumn A key (G key) u' hw z) :
    D y = y' := by
  have hs := (literalColumns_sum_of_places A key (G key) u hw K profiles hy).mapL D
  have hs' := literalColumns_sum_of_places A key (G key) u' hw K profiles hy'
  exact (hs.congr_fun (fun z => (h z).symm)).unique hs'

variable (windows : ∀ key : Live B, Windows key.val (G key).bodies.C)
  (gram : ∀ key : Live B, SameArmGram A key (G key)) {IZ : Iso x.H x.H}
  (copies : ∀ key : Live B, EmissionSpace.Copies p (A.table.atKey key).initial
    (G key).bodies.τ (G key).bodies.C (A.table.atKey key).d (A.table.atKey key).polygonShapes IZ)
  (hDyad : ∀ key : Live B, 8 ≤ key.val.1)
  (hSeparation : ∀ (key : Live B) m, m ≤ (A.table.atKey key).initial →
    IdleLaw.threshold key.val < IdleLaw.mass key.val m →
    LargeBodyReads.Separation key.val (IdleLaw.mass key.val m) (G key).bodies.C)

local notation "K" => slicePlacements reads A G windows gram copies hDyad hSeparation
local notation "P₊" => PhysicalStationaryEnergyInstallation.positiveRead reads A G windows gram
  copies hDyad hSeparation

private abbrev Apart :=
  PhysicalAdmittedSignedGram.separated_foci A
    (fun key => (energyReads A G windows gram key).read)

/-- The row comparisons concern only vectors in the original frozen
slice, and retain every existing slot and the original coefficient law. -/
structure FrozenRowActions : Prop where
  momentum : ∀ (U : Set Space3), MeasurableSet U → ∀ (key : Live B) (v : x.H.E),
    frozenInputProjection reads key v = v → ∀ z : Slot,
      CoefficientMomentum U (registeredStationaryCoefficient A key (G key) z v)
        (registeredStationaryCoefficient A key (G key) z (momentumCut U v))
  scalar : ∀ (key : Live B) (v : x.H.E), frozenInputProjection reads key v = v → ∀ z : Slot,
    CoefficientSign (registeredStationaryCoefficient A key (G key) z v)
      (registeredStationaryCoefficient A key (G key) z (x.θ.boundary.symmetry.sign v))
  rotation : ∀ (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (key : Live B) (v : x.H.E),
    frozenInputProjection reads key v = v → ∀ z : Slot,
      CoefficientRotation L hL (registeredStationaryCoefficient A key (G key) z v)
        (registeredStationaryCoefficient A key (G key) z (x.F.boost L v))

/-- The physical native mask equations are required only on active
dyads, with the original full positive released read. -/
abbrev NativeActions := ∀ j (hj : B.clock.s.floor ≤ j),
  OpeningInactiveStore.NativePhysicalActions a hj

private theorem placementAction_of_rows {T : Op x.H}
    (native : ∀ (key : Live B), NativeMaskAction a key.property.1.1 T)
    (nativeAdj : ∀ (key : Live B), NativeMaskAction a key.property.1.1 T.adjoint)
    (C : ∀ (key : Live B), Coefficients (A.table.atKey key) → Coefficients (A.table.atKey key) → Prop)
    (hC : ∀ (key : Live B) v, frozenInputProjection reads key v = v → ∀ z : Slot,
      C key (registeredStationaryCoefficient A key (G key) z v)
        (registeredStationaryCoefficient A key (G key) z (T v)))
    (slots : ∀ (key : Live B) (z : Slot)
      (u u' : ((energyReads A G windows gram key).insertion.space z).E),
      C key ((energyReads A G windows gram key).insertion.read z u)
        ((energyReads A G windows gram key).insertion.read z u') →
        T ((energyReads A G windows gram key).insertion.slotInsertion z u) =
          (energyReads A G windows gram key).insertion.slotInsertion z u') :
    SliceIntertwines K T := by
  have hSlice (key : Live B) := frozenInput_commutes_of_native reads key (native key) (nativeAdj key)
  refine ⟨hSlice, ?_⟩
  intro key v hv
  have hv' : frozenInputProjection reads key (T v) = T v := by
    rw [show frozenInputProjection reads key (T v) = T (frozenInputProjection reads key v)
      from DFunLike.congr_fun (hSlice key).eq v, hv]
  let read := energyReads A G windows gram key
  have profiles := QG.Scalar.Evaporation.StationaryEnergyRead.energyReadData_profiles A key
    (G key) (windows key) (gram key)
  have hp := (K).read key v hv
  have hp' := (K).read key (T v) hv'
  symm
  apply places_action A G key read (windows key) profiles T hp hp'
  exact literalColumn_action A G key read (windows key) profiles T (C key) (slots key)
    hp hp' (hC key v hv)

/-- The literal key sum already absorbs the positive late projector. -/
theorem positive_operator_eq (j : ℕ) :
    (P₊).operator j = PhysicalAdmittedRead.positive P₊ j := by
  ext v
  exact ((PhysicalPreplacementAction.output_hasSum K (Apart A G windows gram) j v).1).unique
    (positive_hasSum K (Apart A G windows gram) j v)

variable (nativeActions : NativeActions (a := a)) (rowActions : FrozenRowActions reads A G)

include nativeActions rowActions

/-- Native-mask and exact frozen-row comparisons pay the action law for
the identical energy-stable placements. -/
theorem placementActions : PlacementActions K where
  momentum U hU := placementAction_of_rows reads A G windows gram copies hDyad hSeparation
    (fun key => (nativeActions _ key.property.1.1).momentum U hU)
    (fun key => by rw [momentum_adjoint hU]; exact (nativeActions _ key.property.1.1).momentum U hU)
    (fun _ => CoefficientMomentum U) (rowActions.momentum U hU)
    (fun key => PhysicalStationaryInsertionMomentum.slotInsertion_momentum
      (energyReads A G windows gram key) hU)
  scalar := placementAction_of_rows reads A G windows gram copies hDyad hSeparation
    (fun key => (nativeActions _ key.property.1.1).scalar)
    (fun key => by rw [(RowSign.sign_selfAdjoint x.θ.boundary.symmetry).adjoint_eq]
                   exact (nativeActions _ key.property.1.1).scalar)
    (fun _ => CoefficientSign) rowActions.scalar
    (fun key => slotInsertion_sign (energyReads A G windows gram key))
  rotation L hL := placementAction_of_rows reads A G windows gram copies hDyad hSeparation
    (fun key => (nativeActions _ key.property.1.1).rotation L hL)
    (fun key => by rw [boost_adjoint]; exact (nativeActions _ key.property.1.1).rotation _ (vacancyInverse_rest L hL))
    (fun _ => CoefficientRotation L hL) (rowActions.rotation L hL)
    (fun key => slotInsertion_rotation (energyReads A G windows gram key) (opening_rotation A key) L hL)

local notation "actions" => placementActions reads A G windows gram copies hDyad hSeparation nativeActions rowActions

/-- Covariance of the literal positive sum, as an operator on the
ambient Fock space. -/
theorem positive_covariance (j : ℕ) :
    PhysicalClockResolution.AngularActions (PhysicalAdmittedRead.positive P₊ j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    exact ContinuousLinearMap.ext
      (positive_commutes K (Apart A G windows gram) ((actions).momentum U hU) j)
  · exact positive_commutes K (Apart A G windows gram) (actions).scalar j
  · intro L hL
    exact positive_commutes K (Apart A G windows gram) ((actions).rotation L hL) j

/-- The uncompressed operator stored in the energy-stable positive
read has the same physical action laws as its positive column. -/
theorem positive_operator_covariance (j : ℕ) :
    PhysicalClockResolution.AngularActions ((P₊).operator j) := by
  rw [positive_operator_eq]
  exact positive_covariance reads A G windows gram copies hDyad hSeparation nativeActions rowActions j

/-- Covariance of the same signed sum, with the reflected event on the
negative momentum summand. -/
theorem signed_column_covariance (j : ℕ) :
    EmissionCovariance.Data (x := x) (PhysicalAdmittedRead.signed P₊ j) :=
  signed_covariance K (Apart A G windows gram) actions j

/-- The physical second-column square-root completion uses the same
admitted operator, original late projection and original radial reserve. -/
theorem completed_column_covariance
    {S : PhysicalSources x} {E : FactorInputs S}
    {apart : PhysicalAdmittedDepths.Apart copies} {transport : PhysicalAdmittedDepths.Transport copies}
    (source : E.source = PhysicalAdmittedDepths.mixedLevels copies S apart transport)
    (ranges : ∀ j, (S.source (false, j)).space = (lateProjection B.clock j).range)
    (late : ∀ j, PhysicalClockResolution.AngularActions (lateProjection B.clock j))
    (j : ℕ) :
    EmissionCovariance.Data (x := x)
      (PhysicalSecondColumns.defect
        (admittedRead reads A G windows gram copies hDyad hSeparation source)
        (fun k => ⟨(lateProjection_project B.clock k).2, (lateProjection_project B.clock k).1⟩) ranges j).second :=
  PhysicalSecondColumns.second_covariance _ _ ranges j
    ⟨(late j).momentum, (late j).scalar, PhysicalClockResolution.late_commutes_mate B j, (late j).rotation⟩
    (signed_column_covariance reads A G windows gram copies hDyad hSeparation nativeActions rowActions j)

end Installation

section StationaryMomentum

open OpeningInactiveStore (ReleasedRead)
open PhysicalFrozenChart (frozenInputProjection)
open PhysicalStationaryLink (FeedInputs source)
open PhysicalRecoilEventCovariance (nativeRecoilFourier completedFrozenInput
  source_fourierSelection_iff_completed source_coefficient_selection)

variable {a : QG.Canonical.BH.Inputs B} {b : Radius} {p : Body.Calibration b}
  {cal : IncidentCalibration.OnInputs a} {A : Family B}
  [∀ key : Live B, IsSeparable (a.released.placement (r key.val.1)).labelMeasure]
  [∀ key : Live B, SFinite (a.released.placement (r key.val.1)).labelMeasure]
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)
  (inputs : ∀ key : Live B, FeedInputs (p := p) cal A key)

private abbrev labelMeasure (key : Live B) := (a.released.placement (r key.val.1)).labelMeasure

/-- For the original stationary feed, the registered row momentum action
follows from the multiplier on the completed native coefficient before
the labelwise optical operation. -/
theorem frozenRowMomentum_of_completedInput (U : Set Space3) (hU : MeasurableSet U)
    (key : Live B) (v : x.H.E)
    (h : ∀ᵐ q ∂(volume : Measure Four), ∀ᵐ l ∂(labelMeasure (a := a) key),
      nativeRecoilFourier (labelMeasure (a := a) key) (completedFrozenInput key reads (momentumCut U v)) (l,q) =
        if (c.hbar / c.length) • q.2 ∈ U then
          nativeRecoilFourier (labelMeasure (a := a) key) (completedFrozenInput key reads v) (l,q) else 0)
    (z : Slot) :
    CoefficientMomentum U (registeredStationaryCoefficient A key (source reads inputs key) z v)
      (registeredStationaryCoefficient A key (source reads inputs key) z (momentumCut U v)) :=
  source_coefficient_selection reads inputs key hU
    ((source_fourierSelection_iff_completed key reads inputs).mpr h) z

end StationaryMomentum


end QG.Scalar.Microscopic.PhysicalAdmittedColumnActions
