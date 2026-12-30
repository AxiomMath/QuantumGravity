import QG.Scalar.Dynamics.Radiation.Counting.SharpSelectedReturns
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpGuardAssigned
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListGuardEmission
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeGuardBinding
import QG.Scalar.Integration.Experiments.RegisteredMarkedInstallation
import QG.Scalar.Integration.Charts.RegisteredMarkedCarrier
import QG.Scalar.Integration.ClockLines.RegisteredCarrierShell
import QG.Scalar.Integration.Splitting.RegisteredOuterGraphs
import QG.Scalar.Integration.Emission.RegisteredPolygonSlots

/-! The two strict obstructions on the restricted marked realizations. -/

noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation Fields QG.Spectral
open QG.Canonical.BindingRanges
open QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredEnergyOrigin (Probe Grants operating)
open QG.Scalar.Geometry (CalibrationFit)
open private placement_smallGraphLoss from QG.Scalar.Dynamics.Radiation.Counting.SharpRegisteredReturns
open private loss from QG.Scalar.Integration.Calibration.RegisteredCalibrationComparison

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {collision : CollisionData} (S : RadialRegistration.Selection c collision)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (rad : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V I : FactorMap (elementaryBoundary c))
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N}
    {O : RegisteredReserveInputs (.marked T)} (A : Marked.Opening O) (H : A.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)
    {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)

set_option quotPrecheck false in
local notation "E₀" => (elementaryBoundary c).boundary.fock.energy

private def annularPacket {c : Constants} (x : Realized c) (δ N : ℝ) (v : x.H.E) : Prop :=
  ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
    N ≤ (n:ℝ) ∧ (∃ j, δ ≤ frequency c (k j)) ∧
    (∀ j, frequency c (k j) ≤ 1) ∧ 20*c.mass < (freeTotal c.hbar k).1

private theorem sharpReturns_of_late_guards
    (clock occupied emission : FactorMap (elementaryBoundary c))
    {edge K : ℝ} (bands : RegisteredSplitting.OuterBands c edge K Q.map)
    (reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E₀ V.map.symm univ (t+η) t)
    (late :
      let P := calibratedPrincipal S cal rad (Z.regular Q) V
      let F := P.extend (QG.Scalar.Binding.PrivateBinding.bind T) clock occupied emission
      let p := (registeredPlans F m k).1
      let o := operating S F ps G .final
      let x := D.final F p o
      let f := D.factors F p o
      ∀ _R : Canonical.RadialProduct.Data
          (RadialRegistration.atCut F p o S.core.fullSignedPackets) collision (registeredFactors F p o),
        ∃ (b : Radius) (calBody : Body.Calibration b) (_M : Body.Assignment f calBody),
          ∀ δ > (0:ℝ), ∃ N₀ : ℝ, ∀ v : x.H.E, annularPacket x δ N₀ v →
            f.binding v = v ∧ f.occupied v = v ∧ f.clockRotation.symm v = v ∧ f.emission v = v) :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend (QG.Scalar.Binding.PrivateBinding.bind T) clock occupied emission
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    Canonical.SharpReturns (D.field F p o) (D.background F p o) := by
  intro P F p o
  let x := D.final F p o
  let f := D.factors F p o
  have assigned : Assigned x f := (F.finalLaws.registeredAssignment p o
    (registeredFactors F p o) rfl rfl).1.2.2
  have hCal := RegisteredOpeningColumns.calibratedAt S cal rad F p (registeredPlans F m k).2
    ps G rfl rfl
  obtain ⟨R, _⟩ := hCal.radial
  obtain ⟨⟨hPart, hPartInv⟩, hRad, hRadInv⟩ := RegisteredCalibration.factors cal F p o rfl hCal
  obtain ⟨hForward, hInverse⟩ := sharpReturn_energyMap_smallLoss assigned hPart hPartInv hRad hRadInv
  have nonneg := (freeOrbit x.F c.quantum).positive
  have hRegular : SmallGraphLoss x.F.energy f.regular.symm :=
    loss nonneg fun t ht => (Z.regularPowers Q (le_max_left 1 K) (le_max_left 1 K)
      bands.affine bands.inverse.affine t ht).2
  have hPlace : SmallGraphLoss x.F.energy f.placement.symm := placement_smallGraphLoss nonneg reverse
  let U := (f.placement.trans f.regular).trans f.radial
  have hPrincipal : SmallGraphLoss x.F.energy U.symm :=
    sharpReturn_principalInverse_smallLoss (f := f) hRadInv hRegular hPlace
  obtain ⟨_, _, M, hLate⟩ := late R
  refine sharpReturns_of_assigned_guard (D.field F p o) (D.background F p o) completedSectors
    (lateShear c) whiteBasis rfl U hPrincipal assigned.2.2.2.1 hInverse hForward
    M ?_
  intro δ hδ
  obtain ⟨N₀, hN⟩ := hLate δ hδ
  refine ⟨N₀, ?_⟩
  intro v hv
  obtain ⟨hb, ho, hr, he⟩ := hN v hv
  change x.energyMap (x.J v) = U v
  rw [assigned.1, assigned.2.1]
  simp only [Factors.finalMap, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]
  rw [he, ho, hr, hb]
  rfl

/-- The compressed rows and both annular companions on the marked table. The assignment and
the moving chains are constructed before choosing the clock system. The polygon support
uses the actual mounted source waves. -/
theorem sharpReturns_of_mounted
    {edge K : ℝ} (bands : RegisteredSplitting.OuterBands c edge K Q.map)
    (regular : RegisteredHead.OnStrips (base c) N (Z.regular Q).map)
    (strips : RegisteredHead.OnStrips (base c) N V.map)
    (reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E₀ V.map.symm univ (t+η) t)
    {blocks : RegisteredClockBlocks} (carrier : blocks.OnCarrier V)
    (head : O.Q = blocks.Q V.map)
    {C : ℝ} (tuples : RegisteredEmission.PhysicalTuples (elementaryInputs c).witness
      C N A.generators.generators) :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := A.family H P
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    Canonical.SharpReturns (D.field F p o) (D.background F p o) := by
  refine sharpReturns_of_late_guards S cal rad Z Q V m k ps G D
    (T := T) (A.rotation H (calibratedPrincipal S cal rad (Z.regular Q) V))
    O.occupied (A.emission H) bands reverse ?_
  intro P F p o x f R
  obtain ⟨_, _, _, K₁, _, bind, _⟩ :=
    Marked.restrictedBinding T F p o R rfl (A.fixed H P) strips regular D.positive D.chart
  let move := QG.Scalar.Binding.MovingInstallation.moving
    (O.markedCarrierInstallation F p o D.positive D.chart rfl K₁)
  refine ⟨_, _, QG.Scalar.Binding.FixedCompression.assignment _ K₁, ?_⟩
  intro δ hδ
  obtain ⟨N₀, hN⟩ := sharp_guard_binding bind move O.heads.project O.heads.apart
    (carrier.hard head) δ hδ
  refine ⟨N₀, ?_⟩
  intro v hv
  obtain ⟨count, late, hb, ho⟩ := hN v hv
  have hf (n : ℕ) : ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
      ∀ j, frequency c (k j) ≤ 1 :=
    (hv n).mono fun _ h σ hn => (h σ hn).2.2.1
  obtain ⟨he, hr⟩ := sharp_guard_emission A H P tuples count hf late
  change f.emission v = v at he
  change f.clockRotation.symm v = v at hr
  change f.binding v = v at hb
  change f.occupied v = v at ho
  exact ⟨hb, ho, hr, he⟩

section BindingOnly

variable (T)

/-- The same sharp returns hold on the marked table with binding as the only late action. -/
theorem sharpReturns_of_binding_only
    (hI : I.map = LinearIsometryEquiv.refl ℂ completedHilbert.E)
    {edge K : ℝ} (bands : RegisteredSplitting.OuterBands c edge K Q.map)
    (regular : RegisteredHead.OnStrips (base c) N (Z.regular Q).map) :
    let P := calibratedPrincipal S cal rad (Z.regular Q) I
    let F := P.extend (QG.Scalar.Binding.PrivateBinding.bind T) I I I
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    Canonical.SharpReturns (D.field F p o) (D.background F p o) := by
  have hId (v : completedHilbert.E) : I.map v = v := congrArg (fun U => U v) hI
  have hInv (v : completedHilbert.E) : I.map.symm v = v := congrArg (fun U => U.symm v) hI
  have strips : RegisteredHead.OnStrips (base c) N I.map := fun _ _ _ v _ => hId v
  have reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E₀ I.map.symm univ (t+η) t := by
    intro t η _ hη
    refine ⟨1, zero_le_one, fun v _ z hz => ?_⟩
    simpa only [hInv, one_mul] using
      powerMono (elementaryBoundary c).free.positive (le_add_of_nonneg_right hη.le) hz
  refine sharpReturns_of_late_guards S cal rad Z Q I m k ps G D
    (T := T) I I I bands reverse ?_
  intro P F p o x f R
  have hFixed (v : completedHilbert.E) :
      F.occupied.map (T.fixed.fixed v) = T.fixed.fixed v ∧
      F.clockRotation.map (T.fixed.fixed v) = T.fixed.fixed v ∧
      F.emission.map (T.fixed.fixed v) = T.fixed.fixed v :=
    ⟨hId _, hId _, hId _⟩
  obtain ⟨_, _, _, K₁, _, bind, _⟩ :=
    Marked.restrictedBinding T F p o R rfl hFixed strips regular D.positive D.chart
  let M := QG.Scalar.Binding.FixedCompression.assignment _ K₁
  refine ⟨_, _, M, ?_⟩
  intro δ hδ
  obtain ⟨N₀, hTable⟩ := sharpReturn_annularTable_annihilation M (e := 1) hδ
  refine ⟨max N₀ 7, ?_⟩
  intro v hv
  have hCount : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → 6 < n := by
    intro n
    filter_upwards [hv n] with k hk σ hσ
    have hSeven : (7 : ℝ) ≤ n := (le_max_right _ _).trans (hk σ hσ).1
    have hSevenNat : 7 ≤ n := by exact_mod_cast hSeven
    exact hSevenNat
  have hP : ∀ side, M.P side v = 0 := by
    apply hTable
    intro n
    filter_upwards [hv n] with k hk σ hσ
    obtain ⟨hLarge, ⟨i, hi⟩, hUpper, _⟩ := hk σ hσ
    exact ⟨(le_max_left _ _).trans hLarge, ⟨i, hi, hUpper i⟩⟩
  have hVacancy {J : Set ℝ} {Y : Vacancy x J} {u : x.H.E} (hu : Y.reads u) :
      ⟪v,u⟫_ℂ = 0 :=
    inner_eq_zero_of_vacancy_count hCount hu
  exact ⟨(binding_fixed_of_table_vacancy bind hP hVacancy).1, hId v, hInv v, hId v⟩

end BindingOnly

end QG.Scalar.Dynamics.Radiation
