import QG.Scalar.Fields.Newton.Cubic.NewtonSelectedKicks
import QG.Scalar.Integration.Experiments.RegisteredPaidProfiles
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEntanglement

/-! Select the paid word for the local experiment before its late
extension. A single lower bound on each distance covers the compact
modes, the fitted trial and both signed profiles. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH ScalarModel.Paths Witness Boson QG.Approximation Fields QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration
open RegisteredSplitting RegisteredSplitting.ColourSeries RegisteredNearby RegisteredContinuation
open ScalarModel.BH.IdleLaw

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000


/-- The operator tests hold before selecting the particle calibration,
the upper frame, the remaining factors, the cut or its operating record.
This applies also to cuts chosen by a subsequent joint installation. -/
def NewtonReadingsOnWord {c : Constants} {r₀ limit horizon : ℝ} (D : RegisteredSlab c r₀ limit horizon)
    {A : CollisionData} {S : RadialRegistration.Selection c A}
    {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
    (trial : ChosenTrial S.fit completedSectors b widths C)
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (word : PhysicalWord S Y motion s first d d' shell) : Prop :=
  ∀ {σ : ℝ} {T : Table c}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower T)
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (hU : U.fit = S.fit)
    (F : FactorFamily (elementaryBoundary c)),
    F.particle = cal.particle →
    F.radial = RadialRegistration.factor S.core (S.bounds U hU) →
    F.regular = Z.regular (outerWord word.U₀ word.Ug word.Sa word.Ss word.R) →
    ∀ {axes : WeightedAxes} {m : ℕ → ℕ}
      (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert),
      RegisteredCutOrders (D.final F p o) →
      NewtonLowSquare (D.factors F p o) completedSectors
        (Barriers.threshold c (D.e.bound * D.e.small)) →
      U.fit.flat = trial.trial.joint ∧
      NewtonKicks (D.field F p o) (D.background F p o) ∧
      NewtonPathReadings (D.field F p o) (D.background F p o) completedSectors

/-- Choose the collision and price before the windows, then one shell
for all schedules, delays and test precisions. The chart shrink for
affine kicks preserves the background and the threshold. -/
theorem newton_select_word (c : Constants) {r₀ limit horizon : ℝ}
    (D₀ : RegisteredSlab c r₀ limit horizon)
    (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1) (hcap : 0 < cap)
    (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hC : 0 < C)
    (aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : ScheduleInputs) (widths cost : ℕ → ℝ)
    (hL : Tendsto widths atTop atTop) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : δ ∈ Ioo 0 1)
    (fast layer : ℕ) (highFloor floor : ℝ) :
    ∃ (A : CollisionData) (ρ : ℝ) (collision : SmoothMixedCollision c A ρ),
      A.adjust = 0 ∧ A.Rs ≤ 1/2 ∧ (∀ j, A.R j < budget j) ∧
      max (A.R 5) A.Rs < cap ∧ ρ < T₀ ∧
      OrderedChargeEquation c (adjusted A collision.adjustment) ∧
    ∃ (b : ℕ → ℕ) (n j₀ visible : ℕ) (cube : WickVertexCubeFamily n)
      (motion : Bool → NewtonLocalGroup c) (shell : ℕ → Op completedHilbert),
      Tendsto b atTop atTop ∧ (∀ᶠ j in atTop, b j ≤ j) ∧
      (∀ᶠ k in atTop, SlowPhysical cube c (lateShear c).cut k (shell k)) ∧
    ∀ delay R : ℕ → ℝ, (∀ j : ℕ, delay j ∈ Ioc (0 : ℝ) ((2 : ℝ)^(-(j : ℝ)))) →
      (∀ j : ℕ, (2 : ℝ)^(4*j) ≤ R j) →
    ∃ (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
      (Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows)
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a)
      (trial : ChosenTrial S.fit completedSectors b widths C),
      S.design.d = delay ∧ S.design.D = R ∧ S.blocks.a ≤ min aCap 1 ∧
      S.mesh.B < massFloor ∧ S.mesh.B < S.design.windows.high ∧
      (2:ℝ)^(layer+1) ≤ S.design.windows.high ∧
      WindowTests E (newtonWindowCost cost (newtonSignedRate c C widths S.blocks.a b))
        S.design.windows S.blocks.trialPower ∧
      FittedFieldAction S.fit ∧ NewtonLocalRotation Z motion ∧
      (∀ σ, Nonempty (Calibration c S.design.windows S.fit.region.carrierStart σ
        S.blocks.trialPower (einsteinTable c ℓ hℓ))) ∧
    let D := newtonKickSlab D₀ S.fit.region.a_pos
    ∀ s : Schedule, ∀ᶠ first : ℕ in atTop,
      (∀ j ≥ first, r visible < r j / 128 ∧ j₀ + 2 ≤ S.design.windows.stage (r j)) ∧
    ∀ modes : ℕ → Set HitLeg, (∀ j, IsCompact (modes j)) →
    ∀ (dim : ℕ → ℕ) (tol : ℕ → ℝ), (∀ j, 0 < tol j) →
    ∃ space species : ℕ → ℝ, (∀ j, r j ^ 1000 ≤ space j ∧ r j ^ 210 ≤ species j) ∧
    ∀ d d' : ℕ → ℝ, space ≤ d → species ≤ d' →
    (∀ j, Captures c (nearBand_measurable c j) (nearTest c S.design.g d j)
        (modes j) (dim j) (r j) (tol j) ∧
      Captures c (speciesBand_measurable c j) (speciesTest c S.design.g d' j)
        (modes j) (dim j) (r j) (tol j)) ∧
    ∃ word : PhysicalWord S Y motion s first d d' shell,
      Ultrasoft (outerWord word.U₀ word.Ug word.Sa word.Ss word.R) ∧
      NewtonProfileArcs c s visible (fun j => S.design.windows.stage (r j))
        Y.K (Y.A true) (nearTest c S.design.g d) ∧
      NewtonReadingsOnWord D trial word := by
  obtain ⟨a₀, ha₀, t7⟩ := newton_physical_entanglement c
  obtain ⟨_, _, _, A, _, _, _, _, _, hAdj, _, sizes, reserve, hs, ρ, hρ, collision,
    charge, _, b, _, tends, _, slow, n, cube, _, _, rows⟩ :=
    Marked.paid_profiles_at c T₀ cap hT₀ hcap budget hb μ contact g C hμ hg hC
      (min aCap a₀) massFloor (lt_min ha ha₀) hm tariff E widths cost
      (newtonSignedRate c C widths) hL ℓ hℓ hε hη hδ fast layer highFloor floor D₀
  have slow₀ := slow.mono fun _ h => h.1
  obtain ⟨shell, kernel, rays⟩ := physical_rays c cube
  obtain ⟨visible, ⟨E₀, _, select⟩, positions, signed, opening⟩ :=
    (rows.and (rays.and ((t7 cube).and (newton_selected_kicks c cube)))).exists
  obtain ⟨start, W, power, a, bound, _, _, _, layerStart, onsets, _, _, rates, _, stages⟩ :=
    select E₀ le_rfl
  obtain ⟨j₀, ⟨_, _, motion, _, _, _, _, _, profiles⟩, finish, kick⟩ :=
    (stages.and (signed.and opening)).exists
  refine ⟨A, ρ, collision, hAdj, hs, sizes, reserve, hρ, charge, b, n, j₀, visible, cube,
    motion, shell, tends, slow₀, kernel, ?_⟩
  intro delay R hd hR
  obtain ⟨S, hB, hh, _, hw, delayEq, scaleEq, ha', hf, _, _, _, carrier, _, _, act, calibrate,
    Z, Y, trial, _, _, rotation, arcs, _⟩ := profiles delay R hd hR
  subst W power a E₀
  obtain ⟨caps, small⟩ := le_min_iff.mp bound.2
  obtain ⟨own, appliedCap⟩ := le_min_iff.mp caps
  refine ⟨S, Z, Y, trial, delayEq, scaleEq, le_min own small, hB, hh, layerStart, rates,
    act, rotation, calibrate, ?_⟩
  intro D s
  obtain ⟨D₁, placeArc⟩ := arcs s
  filter_upwards [positions S Y rotation s onsets start, eventually_ultrasoft S,
    finish D S trial Y hη.le hδ.1 appliedCap slow₀ rates rotation s,
    kick D₀ S trial Y hδ.1 rates rotation s] with first ready soft readings launch
  obtain ⟨starts, _, _, _, selectWord⟩ := ready
  refine ⟨starts, ?_⟩
  intro modes compact dim tol positive
  obtain ⟨space, species, floors, placeWord⟩ := selectWord modes compact dim tol positive
  refine ⟨space ⊔ D₁, species,
    fun j => ⟨(floors j).1.trans (le_sup_left (b := D₁) j), (floors j).2⟩, ?_⟩
  intro d d' hd hd'
  obtain ⟨captures, ⟨word⟩⟩ := placeWord d d' (le_sup_left.trans hd) hd'
  have hArcs : NewtonProfileArcs c s visible (fun j => S.design.windows.stage (r j))
      Y.K (Y.A true) (nearTest c S.design.g d) := placeArc d (le_sup_right.trans hd)
  refine ⟨fun j => ⟨(captures j).1, (captures j).2.1⟩, word, soft word, hArcs, ?_⟩
  intro σ T cal U hU F hp hr hz axes m p o orders low
  obtain ⟨flat, result⟩ := readings word hArcs cal (S.bounds U hU) hU F hp hr hz p o orders low
  exact ⟨flat, launch word hArcs (S.bounds U hU) hU F hr hz p o orders low, result⟩

end QG.Scalar.Laboratory
