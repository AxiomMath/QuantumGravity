import QG.Scalar.Integration.Experiments.RegisteredMarkedSelection

/-! Product orders and both registered cut orders from the marked clock blocks. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.Marked.Opening

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields
open QG.Scalar.Geometry (CalibrationFit)
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredEnergyOrigin (Probe Grants operating)
open RegisteredHead (OnStrips)
open RegisteredEmission (PolygonCopies AllDepths)
open QG.Scalar.Binding.GlobalTableSpectrum (floor)
open QG.Scalar.Binding.MovingShiftGraph (HeadBand kineticBand)
open private spectral_orders from QG.Scalar.Integration.Placement.RegisteredProductOrders
open private family_number_of_parts from QG.Scalar.Integration.Propagation.RegisteredFamilyPowers

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

private def placedBand_of_put {c : Constants} (Zb : RegisteredClockBlocks)
    (V : FactorMap (elementaryBoundary c)) {Q : ℕ → Op completedHilbert}
    (head : Q = Zb.Q V.map)
    (putBand : ∀ j ≥ Zb.s.floor, ∀ u,
      (base c).F.energy.P (kineticBand c (1/4) 4 (r j)) (Zb.put j u) = Zb.put j u) :
    HeadBand (base c) (fun j v => V.map (Q j v)) r where
  lower := 1/4
  upper := 4
  lower_pos := by norm_num
  lower_le_upper := by norm_num
  fixes j v := by
    rw [head]
    let U : Unitary completedHilbert completedHilbert := V.map
    let E : Op completedHilbert := (base c).F.energy.P (kineticBand c (1/4) 4 (r j))
    apply Zb.on_Q U (p := fun w => E (U w) = U w) (by rw [map_zero, map_zero]) _ v
    intro hj u
    change E (U (U.symm (Zb.put j (Zb.cut j u)))) = U (U.symm (Zb.put j (Zb.cut j u)))
    rw [U.apply_symm_apply]
    exact putBand j hj (Zb.cut j u)

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V : FactorMap (elementaryBoundary c))
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N}
    {O : RegisteredReserveInputs (.marked T)} (L : Marked.Opening O) (H : L.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)

local notation "P" => calibratedPrincipal S cal b (Z.regular Q) V
local notation "F" => L.family H P
local notation "p" => Prod.fst (registeredPlans F m k)
local notation "q" => Prod.snd (registeredPlans F m k)
local notation "o" => operating S F ps G
local notation "X" => finalCut F p (o CalibrationFit.final)
local notation "Y" => stoppedCut F q (o CalibrationFit.stopped)
set_option quotPrecheck false in
local notation "E" => (elementaryBoundary c).boundary.fock.energy
local notation "π₀" => completedSectors.fock c.hbar

/-- The carrier count and placed band on the original blocks give the
full product orders and the forward and sharp inverse orders on both cuts. -/
theorem blockOrders {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    {C₀ K : ℝ} (hK : 17 ≤ K) (depths : AllDepths C₀ K N)
    (hn : 5 * ((floor N : ℝ) + 1/2)^4 ≤ r N)
    (copies : PolygonCopies L.generators C₀ N)
    (Zb : RegisteredClockBlocks) (carrier : Zb.OnCarrier V) (head : O.Q = Zb.Q V.map)
    (putBand : ∀ j ≥ Zb.s.floor, ∀ u,
      (base c).F.energy.P (kineticBand c (1/4) 4 (r j)) (Zb.put j u) = Zb.put j u)
    (strips : OnStrips (base c) N V.map)
    (radial : ∀ j v, (QG.Scalar.Microscopic.EmissionBanks.depthPatch (base c) (true,j) 0).reads v → V.map v = v)
    (hQ : JointOrders π₀ Q.map) (hV : JointOrders π₀ V.map)
    {A₀ A₁ : ℝ} (ha : 1 ≤ A₀) (hb : 1 ≤ A₁)
    (forward : ∀ t ≥ (0:ℝ), ∀ v, boundedEnergy (base c) t v →
      boundedEnergy (base c) (A₀ * (1+t)) (Q.map v))
    (inverse : ∀ t ≥ (0:ℝ), ∀ v, boundedEnergy (base c) t v →
      boundedEnergy (base c) (A₁ * (1+t)) (Q.map.symm v))
    (place : ∀ t, 0 < t → PowerOrderOn E V.map univ t t)
    (reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E V.map.symm univ (t+η) t) :
    RegisteredProductOrders F ∧ RegisteredCutOrders (D.final F p (o .final)) ∧
      RegisteredCutOrders (D.stopped F q (o .stopped)) := by
  have hw := RegisteredOpeningColumns.calibratedAt S cal b F p q ps G rfl rfl
  have hr := RegisteredOpeningColumns.openingFloor hn (le_refl N)
  obtain ⟨shift, adj⟩ := copies.shiftCuts ((by norm_num : (9:ℝ) ≤ 12).trans hr) depths
  obtain ⟨growth, completed⟩ := L.lateGrowth H P hK depths copies.tuples shift adj
  obtain ⟨price, priceNonneg, count⟩ := carrier.number head
  have fixed := L.count_budget H P priceNonneg count copies.tuples depths
  have regularNumbers := Z.numberGraphs Q hQ
  have product : RegisteredProductOrders F := by
    refine ⟨?_, fun _ ht => growth.relative_powers ht, ?_⟩
    · have late := growth.late_number_of_fixed (l := 3) fixed
      apply family_number_of_parts F hw.particle ⟨hw.powers, hw.inverse⟩ regularNumbers hV
      · exact late (F).binding.map List.mem_cons_self
      · exact late (F).clockRotation.map
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact late (F).occupied.map (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact late (F).emission.map
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · intro t ht
      have late := growth.joint_of_fixed (l := 3) fixed ht
      norm_num [show max 5 3 = (5 : ℕ) from rfl] at late
      exact late
  obtain ⟨finalSpectral, stoppedSpectral⟩ := spectral_orders product
  obtain ⟨R, hR⟩ := hw.radial
  have radialPowers (t : ℝ) (ht : 0 ≤ t) :=
    registeredRadialProduct_power F p (o .final) R (hR false) ht
  have regularPowers := Z.regularPowers Q ha hb forward inverse
  have placementPowers := RegisteredSplitting.placementPowers V place reverse
  have band := placedBand_of_put Zb V head putBand
  have hf (t : ℝ) (ht : 0 ≤ t) :=
    growth.forward p q (o .final) (o .stopped) ht
      (radialPowers _ ht).1 (regularPowers _ ht).1 (placementPowers _ ht).1
  have hi (t : ℝ) (ht : 0 ≤ t) :=
    L.sharpInverse H P p q (o .final) (o .stopped) strips band radial completed ht
      (radialPowers _ (by unfold lateInverseOrder; positivity)).2
      (regularPowers _ (by unfold lateInverseOrder; positivity)).2 (placementPowers _ ht).2
  have finalOrders : RegisteredCutOrders X :=
    ⟨fun t ht => (hf t ht).1, fun t ht => (hi t ht).1, finalSpectral⟩
  have stoppedOrders : RegisteredCutOrders Y :=
    ⟨fun t ht => (hf t ht).2, fun t ht => (hi t ht).2, stoppedSpectral⟩
  exact ⟨product, D.cutOrders finalOrders stoppedOrders⟩

end QG.Scalar.Integration.Marked.Opening
