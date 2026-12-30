import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningPhysicalReduction

/-! Install the repaired resolution in the original physical rotation and
clock chart. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition QG.Witness
open scoped Classical ComplexConjugate

namespace QG.Scalar.Microscopic.OpeningInstallation

open ClockAnalysisDilation (ClockLabel)
open OpeningInactiveStore ReleasedClockResolution
open PhysicalClockResolution (AngularActions FullLate)
open RadialEmissionBank (PhysicalSources FactorInputs)
open QG.Canonical.BH.IdleLaw (Table activeKey activated)
open private dormant dormant_cut source_eq from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockResolution
open private late_released_absorbs released_late_commute from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningActions
open private cosAngle sinAngle from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningMultipliers
open private appliedBlockProjection from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves
open private bounded_commutes_of_events from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions
open private negativeReleasedProject mateConjugate_apply from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningProjector

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {S : PhysicalSources x} {E : FactorInputs S}
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)

local notation "P" => lateProjection B.clock

/-- Use the repaired resolution above the floor and the existing dormant
atom below the floor. -/
def resolution (j : ℕ) : Spectral x.H ClockLabel :=
  if hj : B.clock.s.floor ≤ j then openingSpectrum (reads j hj) else dormant j

theorem resolution_active {j : ℕ} (hj : B.clock.s.floor ≤ j) :
    resolution reads j = openingSpectrum (reads j hj) :=
  dite_eq_left hj

theorem resolution_labels (j : ℕ) (v : x.H.E) :
    ∀ᵐ y ∂((resolution reads j).law v), y.1.1 = j := by
  by_cases hj : B.clock.s.floor ≤ j
  · rw [resolution_active reads hj]
    exact openingSpectrum_labels (reads j hj) v
  · rw [resolution, dite_eq_right hj]
    have hm : MeasurableSet {y : ClockLabel | y.1.1 ≠ j} :=
      (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const).compl
    apply ae_iff.mpr ((lawZero (dormant j) hm v).mpr ?_)
    rw [dormant_cut, ite_eq_right (by simp), zero_apply]

variable (C : PhysicalClockFactor.ColumnInputs E f) (T : Table B) (full : FullLate B C)

/-- Use the same repaired spectrum, original source projection and
canonical angle in the physical rotation. -/
def inputs : PhysicalClockFactor.Inputs E f :=
  PhysicalClockFactor.canonicalInputs C T (resolution reads) (fun j _ hU => by
    rw [source_eq B C full j]
    by_cases hj : B.clock.s.floor ≤ j
    · rw [resolution_active reads hj]
      exact openingSpectrum_late (reads j hj) hU
    · rw [lateProjection, ite_eq_right hj]
      exact Commute.zero_left _)

private theorem cosine_eq (j : ℕ) :
    PhysicalClockFactor.cosine (inputs reads C T full) j =
      (resolution reads j).bounded (cosAngle T) * P j := by
  change (resolution reads j).bounded (cosAngle T) * (C.defect j).source = _
  rw [source_eq B C full j]

private theorem sine_eq (j : ℕ) :
    PhysicalClockFactor.sine (inputs reads C T full) j =
      (resolution reads j).bounded (sinAngle T) * P j := by
  change (resolution reads j).bounded (sinAngle T) * (C.defect j).source = _
  rw [source_eq B C full j]

private theorem bounded_split {j : ℕ} (hj : B.clock.s.floor ≤ j) {k : ClockLabel → ℂ}
    (hk : IsBoundedBorel k) :
    (resolution reads j).bounded k * P j =
      (reads j hj).spectral.bounded k * signedReleasedProject a hj + k (inactiveLabel j) • (P j - signedReleasedProject a hj) := by
  have hqp : signedReleasedProject a hj * P j = signedReleasedProject a hj :=
    (released_late_commute (a := a) (hj := hj)).eq.trans late_released_absorbs
  rw [resolution_active reads hj, openingSpectrum_bounded_split _ hk, add_mul, smul_mul_assoc,
    mul_assoc, sub_mul, one_mul, hqp]

/-- The cosine adds the identity on the unused part of the full source. -/
theorem cosine_active {j : ℕ} (hj : B.clock.s.floor ≤ j) :
    PhysicalClockFactor.cosine (inputs reads C T full) j =
      (reads j hj).spectral.bounded (cosAngle T) * signedReleasedProject a hj + (P j - signedReleasedProject a hj) := by
  rw [cosine_eq, bounded_split reads hj (activated_cosine_borel T)]
  simp only [inactiveLabel_activated T j, Real.cos_zero, Complex.ofReal_one, one_smul]

/-- The sine is supported on the original signed released range. -/
theorem sine_active {j : ℕ} (hj : B.clock.s.floor ≤ j) :
    PhysicalClockFactor.sine (inputs reads C T full) j =
      (reads j hj).spectral.bounded (sinAngle T) * signedReleasedProject a hj := by
  rw [sine_eq, bounded_split reads hj (activated_sine_borel T)]
  simp only [inactiveLabel_activated T j, Real.sin_zero, Complex.ofReal_zero, zero_smul, add_zero]

/-- The existing pointwise native actions supply covariance of every
released control when the physical action reduces the signed release.
For momentum the second native action is the reflected cut. -/
theorem releasedControl_commutes {j : ℕ} {hj : B.clock.s.floor ≤ j}
    (D D' : Op x.H) (hQ : Commute D (signedReleasedProject a hj))
    (hMate : Function.Semiconj (QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry) D' D)
    (L L' : NativeAction a hj)
    (hL : ∀ g, D (physicalReleased g) = physicalReleased (L.act g))
    (hL' : ∀ g, D' (physicalReleased g) = physicalReleased (L'.act g))
    {k : ClockLabel → ℂ} (hk : IsBoundedBorel k) :
    Commute D ((reads j hj).spectral.bounded k * signedReleasedProject a hj) := by
  let R := reads j hj
  let Q := signedReleasedProject a hj
  let M := QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry
  have events (U : Set ClockLabel) (hU : MeasurableSet U) :
      Commute D ((openingSpectrum R).P U) := by
    let A := R.spectral.P U
    have hpos (g : LateRange a hj) : D (A (physicalReleased g)) = A (D (physicalReleased g)) := by
      change D (R.spectral.P U (physicalReleased g)) = R.spectral.P U (D (physicalReleased g))
      rw [R.masks U hU, hL, hL, R.masks U hU, L.commutes_mask]
    have hneg (g : LateRange a hj) :
        D (A (M (physicalReleased g))) = A (D (M (physicalReleased g))) := by
      have h' : D' (A (physicalReleased g)) = A (D' (physicalReleased g)) := by
        change D' (R.spectral.P U (physicalReleased g)) = R.spectral.P U (D' (physicalReleased g))
        rw [R.masks U hU, hL', hL', R.masks U hU, L'.commutes_mask]
      have hA (v : x.H.E) : A (M v) = M (A v) := R.mate U hU v
      have hD (v : x.H.E) : D (M v) = M (D' v) := (hMate v).symm
      rw [hA, hD, hD, hA, h']
    have hcut (v : x.H.E) : D (A (Q v)) = A (D (Q v)) := by
      change D (A ((positiveReleasedProject a hj + negativeReleasedProject a hj) v)) =
        A (D ((positiveReleasedProject a hj + negativeReleasedProject a hj) v))
      simp only [add_apply, positiveReleasedProject_apply, mateConjugate_apply, map_add]
      rw [hpos, hneg]
    ext v
    change D ((openingSpectrum R).P U v) = (openingSpectrum R).P U (D v)
    have hDQ : D (Q v) = Q (D v) := DFunLike.congr_fun hQ.eq v
    rw [openingSpectrum, InactiveOpeningSpectrum.projection_apply,
      InactiveOpeningSpectrum.projection_apply, map_add]
    change D (A (Q v)) + D (if inactiveLabel j ∈ U then v - Q v else 0) =
      A (Q (D v)) + (if inactiveLabel j ∈ U then D v - Q (D v) else 0)
    rw [hcut, hDQ]
    by_cases hU' : inactiveLabel j ∈ U
    · rw [ite_eq_left hU', ite_eq_left hU', map_sub, hDQ]
    · rw [ite_eq_right hU', ite_eq_right hU', map_zero]
  have hbounded := bounded_commutes_of_events (openingSpectrum R) D events hk
  have hproj : Q * Q = Q := signedReleasedProject_star.isIdempotentElem.eq
  have hrestrict : (openingSpectrum R).bounded k * Q = R.spectral.bounded k * Q := by
    rw [openingSpectrum_bounded_split R hk, add_mul, smul_mul_assoc, mul_assoc, sub_mul,
      one_mul, hproj, sub_self, smul_zero, add_zero]
  exact hrestrict ▸ hbounded.mul_right hQ

private theorem angular_zero : AngularActions (0 : Op x.H) where
  momentum _ _ := Commute.zero_left _
  scalar v := by simp
  rotation _ _ v := by simp

private theorem angular_add {A D : Op x.H} (hA : AngularActions A) (hD : AngularActions D) :
    AngularActions (A + D) where
  momentum U hU := (hA.momentum U hU).add_left (hD.momentum U hU)
  scalar v := by simp only [add_apply, hA.scalar v, hD.scalar v, map_add]
  rotation R hR v := by
    simp only [add_apply, hA.rotation R hR v, hD.rotation R hR v, map_add]

private theorem angular_sub {A D : Op x.H} (hA : AngularActions A) (hD : AngularActions D) :
    AngularActions (A - D) where
  momentum U hU := (hA.momentum U hU).sub_left (hD.momentum U hU)
  scalar v := by simp only [sub_apply, hA.scalar v, hD.scalar v, map_sub]
  rotation R hR v := by
    simp only [sub_apply, hA.rotation R hR v, hD.rotation R hR v, map_sub]

/-- Once the original put ranges reduce, covariance of the angle on the
original signed released read suffices for both installed controls. -/
theorem angularActions
    (put : ∀ j (hj : B.clock.s.floor ≤ j), OpeningPhysicalReduction.PutActions B hj)
    (releasedCos : ∀ j (hj : B.clock.s.floor ≤ j),
      AngularActions ((reads j hj).spectral.bounded (cosAngle T) * signedReleasedProject a hj))
    (releasedSin : ∀ j (hj : B.clock.s.floor ≤ j),
      AngularActions ((reads j hj).spectral.bounded (sinAngle T) * signedReleasedProject a hj))
    (j : ℕ) :
    AngularActions (PhysicalClockFactor.cosine (inputs reads C T full) j) ∧
      AngularActions (PhysicalClockFactor.sine (inputs reads C T full) j) := by
  by_cases hj : B.clock.s.floor ≤ j
  · obtain ⟨hP, hQ⟩ := OpeningPhysicalReduction.angularActions (a := a) (put j hj)
    rw [cosine_active reads C T full hj, sine_active reads C T full hj]
    exact ⟨angular_add (releasedCos j hj) (angular_sub hP hQ), releasedSin j hj⟩
  · rw [cosine_eq, sine_eq, lateProjection, ite_eq_right hj, mul_zero, mul_zero]
    exact ⟨angular_zero, angular_zero⟩

private theorem supported_mate {j : ℕ} {k : ClockLabel → ℂ} (hk : IsBoundedBorel k)
    (hreal : ∀ y, conj (k y) = k y) :
    Function.Commute ((resolution reads j).bounded k * P j)
      (QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry) := by
  by_cases hj : B.clock.s.floor ≤ j
  · rw [resolution_active reads hj]
    exact openingSpectrum_supported_mate (reads j hj) hk hreal
  · rw [lateProjection, ite_eq_right hj, mul_zero]
    intro v
    simp only [zero_apply, map_zero]

/-- The actual rotation actions use the repaired controls and the
existing second-column and occupied action contracts. -/
theorem actions
    (put : ∀ j (hj : B.clock.s.floor ≤ j), OpeningPhysicalReduction.PutActions B hj)
    (releasedCos : ∀ j (hj : B.clock.s.floor ≤ j),
      AngularActions ((reads j hj).spectral.bounded (cosAngle T) * signedReleasedProject a hj))
    (releasedSin : ∀ j (hj : B.clock.s.floor ≤ j),
      AngularActions ((reads j hj).spectral.bounded (sinAngle T) * signedReleasedProject a hj))
    (second : ∀ j, QG.Canonical.EmissionCovariance.Data (x := x) ((C.defect j).second))
    (occupied : ∀ U : Set Space3, MeasurableSet U →
      Function.Commute f.occupied (x.F.charge.P (Prod.snd ⁻¹' U))) :
    PhysicalClockFactor.Actions (inputs reads C T full) where
  second := second
  occupiedMomentum := occupied
  cosine j := by
    have h := (angularActions reads C T full put releasedCos releasedSin j).1
    refine ⟨h.momentum, h.scalar, ?_, h.rotation⟩
    rw [cosine_eq]
    exact supported_mate reads (activated_cosine_borel T) (fun y => Complex.conj_ofReal _)
  sine j := by
    have h := (angularActions reads C T full put releasedCos releasedSin j).2
    refine ⟨h.momentum, h.scalar, ?_, h.rotation⟩
    rw [sine_eq]
    exact supported_mate reads (activated_sine_borel T) (fun y => Complex.conj_ofReal _)

/-- The canonical angle data uses the actual physical factor's cosine,
sine and resolution. -/
theorem openingAngle :
    QG.Canonical.OpeningAngle.Data a (activeKey B) (activated B T)
      (signedLateProjection B true) (PhysicalClockFactor.cosine (inputs reads C T full))
      (PhysicalClockFactor.sine (inputs reads C T full)) (inputs reads C T full).resolution :=
  openingAngleData T reads (resolution reads) (fun _ => resolution_active reads) _ _
    (cosine_eq reads C T full) (sine_eq reads C T full)

private theorem resolution_positive (j : ℕ) {U : Set ClockLabel} (hU : MeasurableSet U) :
    Commute (signedLateProjection B true j) ((resolution reads j).P U) := by
  by_cases hj : B.clock.s.floor ≤ j
  · rw [resolution_active reads hj]
    exact openingSpectrum_positive (reads j hj) hU
  · rw [signedLateProjection, appliedBlockProjection, ite_eq_right hj]
    exact Commute.zero_left _

/-- The original measured diagonal at date zero passes to the repaired
chart because each initial field lies in the native released range. -/
def chart {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
    (placement : PhysicalClockFactor.PlacementInputs (inputs reads C T full) Y T)
    (h : PhysicalClockFactor.Actions (inputs reads C T full))
    (diagonal : ∀ j (hj : B.clock.s.floor ≤ j) v (U : Set ClockLabel), MeasurableSet U →
      ((reads j hj).spectral.law (initialLateProjection B j (IdleLaw.lateInput f v))).real U =
        (B.Y.μ 0 v).real {l | l.1 = j ∧ (IdleLaw.key l, 0 - shift l) ∈ U}) :
    QG.Canonical.BH.IdleLaw.Chart (PhysicalClockFactor.placement (inputs reads C T full) placement) :=
  PhysicalClockFactor.chart (inputs reads C T full) placement h 0
    (fun j _ hU => resolution_positive reads j hU) (PhysicalClockResolution.negative_eq_mate B)
    (fun j hj v U hU => by
      change ((resolution reads j).law _).real U = _
      rw [resolution_active reads hj, openingSpectrum_law_initial (reads j hj)]
      exact diagonal j hj v U hU)

/-- The coordinate resolution supplies the required reference law when it is the spectral
resolution of the released read. -/
theorem diagonal_of_coordinates (D : PhysicalClockResolution.Coordinates B)
    (same : ∀ j (hj : B.clock.s.floor ≤ j), (reads j hj).spectral =
      ClockAnalysisDilation.resolution B j (D j hj))
    (j : ℕ) (hj : B.clock.s.floor ≤ j) (v : x.H.E) (U : Set ClockLabel)
    (hU : MeasurableSet U) :
    ((reads j hj).spectral.law (initialLateProjection B j (IdleLaw.lateInput f v))).real U =
      (B.Y.μ 0 v).real {l | l.1 = j ∧ (IdleLaw.key l, 0 - shift l) ∈ U} := by
  rw [same j hj, ← PhysicalClockResolution.resolution_active B D hj]
  exact PhysicalClockResolution.resolution_diagonal B D hj 0 v hU

/-- The exact opening-angle field of the eventual link on this chart. -/
theorem chartOpeningAngle {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
    (placement : PhysicalClockFactor.PlacementInputs (inputs reads C T full) Y T)
    (h : PhysicalClockFactor.Actions (inputs reads C T full))
    (diagonal : ∀ j (hj : B.clock.s.floor ≤ j) v (U : Set ClockLabel), MeasurableSet U →
      ((reads j hj).spectral.law (initialLateProjection B j (IdleLaw.lateInput f v))).real U =
        (B.Y.μ 0 v).real {l | l.1 = j ∧ (IdleLaw.key l, 0 - shift l) ∈ U}) :
    let D := PhysicalClockFactor.placement (inputs reads C T full) placement
    let L := chart reads C T full placement h diagonal
    QG.Canonical.OpeningAngle.Data a (activeKey B) (activated B T) L.positive D.cosine D.sine D.sigma :=
  openingAngle reads C T full

/-- Invoke the existing physical factor map using the original source's
low-number and energy band tests. -/
def clockRotation (b : ElementaryBoundary c)
    (h : PhysicalClockFactor.Actions (inputs reads C T full))
    (same : (⟨b.H, b.boundary⟩ : Sigma (BoundaryData c)) = ⟨x.H, x.θ.boundary⟩)
    (low : ∀ j v, QG.Scalar.Binding.BindingChainAssembly.lowNumber x (P j v) = 0)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (source : ∀ j v, x.F.energy.P (Icc (s * r j) (t * r j)) (P j v) = P j v) : FactorMap b :=
  PhysicalClockFactor.factorMapOfSourceBands (inputs reads C T full) b h same
    (fun j v => by
      change QG.Scalar.Binding.BindingChainAssembly.lowNumber x ((C.defect j).source v) = _
      rw [source_eq B C full j]
      exact low j v)
    hs hst (fun j v => by
      change x.F.energy.P (Icc (s * r j) (t * r j)) ((C.defect j).source v) = (C.defect j).source v
      rw [source_eq B C full j]
      exact source j v)

end QG.Scalar.Microscopic.OpeningInstallation
