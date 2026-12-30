import QG.Scalar.Integration.Emission.RegisteredMarkedApart
import QG.Scalar.Integration.Emission.RegisteredMarkedAuxiliary
import QG.Scalar.Integration.Emission.RegisteredMarkedGuard
import QG.Scalar.Integration.Emission.RegisteredMarkedLab
import QG.Scalar.Integration.ClockLines.RegisteredMarkedRadial
import QG.Scalar.Integration.Experiments.RegisteredMarkedShifts

/-! `sp:V:placement`, before the upper frame is chosen. Increase the two reserve thresholds
once and the common dyad floor once, for all subsequent guard bases, clock puts and
laboratory choices. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation
open RegisteredPrincipalVacancies RegisteredEmission
open Scattering.RadialRegistration (base)
open QG.Scalar.Measurements.Laboratory (ElementaryPlan Bins JointPrice)
open QG.Scalar.Microscopic.PhysicalClockFactor (Actions ShiftInputs admitted)

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {t b : ℝ} {width : ℕ → ℝ}

private theorem generator_lower {M M₀ C : ℝ} {start start₀ : ℕ}
    (hM : M₀ ≤ M) (hs : start₀ ≤ start) {v : (base c).H.E}
    (h : ReserveGenerator (base c) M C t b width start v) :
    ReserveGenerator (base c) M₀ C t b width start₀ v := by
  rcases h with bin | ⟨I, a, high, read⟩ | tag
  · left
    intro n
    filter_upwards [bin n] with k hk σ hn
    exact ⟨(hk σ hn).1, hM.trans (hk σ hn).2.1, (hk σ hn).2.2⟩
  · exact Or.inr (Or.inl ⟨I, a, high.trans (Ici_subset_Ici.mpr hM), read⟩)
  · right; right
    intro n
    filter_upwards [tag n] with k hk σ hn
    obtain ⟨j, hj, support⟩ := hk σ hn
    exact ⟨j, hs.trans hj, support⟩

namespace Marked.Opening

variable {N : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S N} {O : RegisteredReserveInputs (.marked T)}

/-- The two original supports and the hard head are tested before
either plan. The last field concerns the full admitted column. -/
structure Depths (L : Opening O) (V : FactorMap (elementaryBoundary c)) : Prop where
  polygon : ∀ d i u, u ∈ L.generators.generators d i → V.map u = u
  radial : ∀ out i d v, (QG.Scalar.Microscopic.EmissionBanks.depthPatch (base c) (out,i) d).reads v → V.map v = v
  apart : ∀ j d i u, u ∈ L.generators.generators d i → O.Q j u = 0
  allowed : ∀ j v, IdleLaw.allowed (base c) (r j) (L.read.column j v)

/-- Both registered shifts, all angular actions and the admitted
support law at the actual physical column. -/
theorem Depths.registered {L : Opening O} (H : L.Bounds) (P : PrincipalFactors c)
    (d : L.Depths P.placement) {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan (L.family H P).finalLaws axes m) (o : OperatingData completedHilbert) :
    let F := L.family H P
    let A := registeredPhysicalClock (L.clock P) F p o rfl
    Actions A ∧ ShiftInputs A ∧
      ∀ j v, IdleLaw.allowed (finalCut F p o) (r j) (admitted A j v) :=
  ⟨L.installedActions H P p o, L.shifts H P p o d.polygon d.radial d.apart, d.allowed⟩

end Marked.Opening

/-- The chosen thresholds still satisfy the original extension request.
All tests are uniform in the choice of marked table, opening and clock. -/
theorem Marked.exists_depths (c : Constants) (J : ℝ)
    (ht : t ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) (1/20))
    (C : ℝ) (hw : subpower atTop r width 0) (M₀ : ℝ) (start₀ : ℕ)
    {τ : ℝ} (S : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ) :
    ∃ (M : ℝ) (start : ℕ), ∀ᶠ N : ℕ in atTop,
    ∀ (Z : RegisteredClockBlocks) (V₀ : FactorMap (elementaryBoundary c))
      (g : Guard.Cut (base c) Z.s J) (aux : Set completedHilbert.E), 4 ≤ Z.s.floor →
      Z.OriginalPlacement V₀ g aux M C t b width start →
      Z.OriginalPlacement V₀ g aux M₀ C t b width start₀ ∧
    ∀ {P₁ P₂ : ℕ → JointPrice} (lab : ElementaryPlan c P₁ P₂)
      {mesh : Canonical.RadialDelay.UpperMesh} (G : ∀ j, lab.start ≤ j → Bins mesh j)
      {R : ℝ}, Z.LaboratoryPlacement V₀ lab G R →
    ∀ {T : QG.Scalar.Binding.PrivateBinding.Table S N} (O : RegisteredReserveInputs (.marked T)),
      O.Q = Z.Q V₀.map →
    ∀ {IZ : Iso completedHilbert completedHilbert} (D : RawCopies (base c) IZ (max 22 S.C) N)
      (L : Marked.Opening O), L.generators.generators = D.waves →
      L.Depths (V₀.trans (lab.factor G)) := by
  obtain ⟨M, ready, hM⟩ := ((eventually_reserve c J ht hb).and (eventually_ge_atTop M₀)).exists
  obtain ⟨beginAt, waves⟩ := reserve_generators c M C t hb.2 hw
  refine ⟨M, max beginAt start₀, ?_⟩
  let C₁ := max 22 S.C
  filter_upwards [eventually_markedGuard C₁, eventually_markedAuxiliary C₁ hb.1,
    eventually_markedLab C₁, eventually_markedWavesApart C₁, eventually_ge_atTop 100]
    with N guard exclude motion apart hN
  intro Z V₀ g aux floor old
  have support (v) (hv : v ∈ aux) : ReserveWave (base c) M t b v :=
    waves (generator_lower le_rfl (le_max_left _ _) (old.support v hv))
  refine ⟨{ old with
    support := fun v hv => generator_lower hM (le_max_right _ _) (old.support v hv) }, ?_⟩
  intro P₁ P₂ lab mesh G R place T O head IZ D L generators
  have spare := fun v hv => (ready g v (support v hv)).2.2.2
  have hard := place.carrier.hard (head.trans place.head.symm)
  refine ⟨?_, old.radial floor spare lab G, ?_, ?_⟩
  · rw [generators]
    intro d i u hu
    change lab.motion G (V₀.map u) = u
    rw [old.rest u (guard D g d i u hu) (exclude D aux support d i u hu)]
    exact motion D lab G d i u hu
  · rw [generators]
    exact fun j => apart D (O.heads.project j).1 (hard j)
  · intro j v
    refine allowed_closure (G := L.generators.generators 0 j) ?_ (L.read.read j v)
    rw [generators]
    exact fun _ hu => D.waves_allowed hN hu

end QG.Scalar.Integration
