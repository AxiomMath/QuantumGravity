import QG.Scalar.Integration.ClockLines.RegisteredCarrierPairs
import QG.Scalar.Integration.ClockLines.RegisteredPutSupports
import QG.Scalar.Integration.Placement.RegisteredReserveGenerators
import QG.Scalar.Measurements.Laboratory.MarkedReadExtension
import QG.Scalar.Measurements.Laboratory.MotionEscape
import QG.Scalar.Measurements.Laboratory.MotionFactor
import QG.Scalar.Laboratory.Communication.Controllers.SpareExtensionGuard

/-! Insert the laboratory exchange on the original clock blocks, before
choosing the marked opening, the signed lists or the upper frame. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Binding.BindingChainAssembly (lowNumber)
open QG.Scalar.Binding.MovingShiftGraph (kineticBand)
open RegisteredPrincipalVacancies QG.Scalar.Measurements.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {J₀ t b : ℝ} {width : ℕ → ℝ}

/-- Tests of the earlier placement on its own split products. -/
structure OriginalPlacement (Z : RegisteredClockBlocks) (V₀ : FactorMap (elementaryBoundary c))
    (g : Guard.Cut (base c) Z.s J₀) (aux : Set completedHilbert.E)
    (M C t b : ℝ) (width : ℕ → ℝ) (start : ℕ) : Prop where
  support : ∀ v ∈ aux, ReserveGenerator (base c) M C t b width start v
  modes : ∀ n (l : Spins n), ReserveModes (base c) aux l
  rest : ∀ v, g.Pg v = 0 → auxiliaryProjection (H := completedHilbert) aux v = 0 → V₀.map v = v
  puts : ∀ j ≥ Z.s.floor, ∀ v y,
    let u := Z.put j ((Z.join j).pair v y)
    u ∈ closure (Submodule.span ℂ aux : Set completedHilbert.E) ∧
      Canonical.BodyPlacement.Supported (base c) u (fun _ k _ =>
        ((1/4 : ℝ) * r j ≤ Body.energy c k ∧ Body.energy c k ≤ 4 * r j) ∧
          ‖Body.momentum c k‖ ≤ r j / 50)
  pairs : ∀ j ≥ Z.s.floor, ∀ v y, Canonical.BodyPlacement.Supported (base c)
    (Z.inversePlaced V₀.map j ((Z.join j).pair v y)) (fun _ k _ => CarrierLegs c j k)
  joint : JointOrders (base c).F V₀.map
  forward : ∀ t, 0 < t → PowerOrderOn (base c).F.energy V₀.map univ t t
  inverse : ∀ t ζ, 0 < t → 0 < ζ → PowerOrderOn (base c).F.energy V₀.map.symm univ (t+ζ) t

variable (Z : RegisteredClockBlocks) (V₀ : FactorMap (elementaryBoundary c))
    {P₁ P₂ : ℕ → JointPrice} (lab : ElementaryPlan c P₁ P₂)
    {mesh : Canonical.RadialDelay.UpperMesh} (G : ∀ j, lab.start ≤ j → Bins mesh j)

local notation "V" => V₀.trans (lab.factor G)

/-- All tests on the extended placement use the same cuts and embeddings. -/
structure LaboratoryPlacement (R : ℝ) : Prop where
  leave : ∀ j v, V₀.map (lab.cut j v) = lab.cut j v
  puts : ∀ j ≥ Z.s.floor, ∀ u, (lab.factor G).map (Z.put j u) = Z.put j u
  head : Z.Q (V).map = Z.Q V₀.map
  carrier : Z.OnCarrier V
  recoil : ∀ j ≥ Z.s.floor, ∀ u,
    QG.Scalar.Binding.RowMomentum.cut (base c) (Metric.closedBall 0 (r j / 50)) (Z.put j u) = Z.put j u
  band : ∀ j ≥ Z.s.floor, ∀ u,
    (base c).F.energy.P (kineticBand c (1/4) 4 (r j)) (Z.put j u) = Z.put j u
  strips : ∀ N, RegisteredHead.OnStrips (base c) N (V).map
  radial : ∀ j v, (QG.Scalar.Microscopic.EmissionBanks.depthPatch (base c) (true,j) 0).reads v → (V).map v = v
  low : ∀ v, finiteCount (base c) 2 v → (V).map v = v
  square : ∀ v, SquareCap (base c) R v → (V).map v = v
  escape : FieldCutAction (base c) (unitaryOp (H := completedHilbert) (V).map - (1 : Op completedHilbert))
  auxiliary : ∃ A : Op completedHilbert, FieldCutAction (base c) A ∧
    ∀ j ≥ Z.s.floor, ∀ u, A (Z.put j u) = Z.put j u
  joint : JointOrders (base c).F (V).map
  forward : ∀ t, 0 < t → PowerOrderOn (base c).F.energy (V).map univ t t
  inverse : ∀ t ζ, 0 < t → 0 < ζ → PowerOrderOn (base c).F.energy (V).map.symm univ (t+ζ) t

/-- One generating threshold works for every subsequent choice of
calendar and bins fixing the small square. The span controls both
directions of separation of the exchange from the original clock. -/
theorem exists_labPlacement (c : Constants) (hJ : 0 < J₀)
    (ht : t ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) (1/20))
    (C : ℝ) (hw : subpower atTop r width 0) :
    ∃ (M : ℝ) (start : ℕ),
    ∀ (Z : RegisteredClockBlocks) (V₀ : FactorMap (elementaryBoundary c))
      (g : Guard.Cut (base c) Z.s J₀) (aux : Set completedHilbert.E), 4 ≤ Z.s.floor →
      Z.OriginalPlacement V₀ g aux M C t b width start →
    ∀ {P₁ P₂ : ℕ → JointPrice} (lab : ElementaryPlan c P₁ P₂)
      {mesh : Canonical.RadialDelay.UpperMesh} (G : ∀ j, lab.start ≤ j → Bins mesh j),
      (∀ v, SquareCap (base c) (Real.sqrt (J₀/2)) v → (lab.factor G).map v = v) →
      Z.LaboratoryPlacement V₀ lab G (Real.sqrt (J₀/2)) := by
  obtain ⟨M, span⟩ := (reserve_span c hJ ht hb).exists
  obtain ⟨start, waves⟩ := reserve_generators c M C t hb.2 hw
  refine ⟨M, start, ?_⟩
  intro Z V₀ g aux floor old P₁ P₂ lab mesh G square
  let A := auxiliaryProjection (H := completedHilbert) aux
  obtain ⟨project, _, range, fixed, action, off, spare, guards⟩ :=
    span g floor aux (fun v hv => waves (old.support v hv)) old.modes
  obtain ⟨escape, low, small, strips, radial⟩ := guards V₀.map old.rest
  have data := fun j hj => Z.put_of_pairs (c := c) aux j (old.puts j hj)
  have puts : ∀ j ≥ Z.s.floor, ∀ u, (lab.factor G).map (Z.put j u) = Z.put j u :=
    fun j hj u => lab.motion_spare_span G aux off spare _ (data j hj u).1
  obtain ⟨_, _, head, carrier⟩ := clock_extension Z V₀ (lab.factor G) puts
  obtain ⟨joint, forward, inverse⟩ :=
    (lab.motion_swap G).placementOrders old.joint old.forward old.inverse
  refine ⟨lab.old_fixes g A project.1 aux old.rest range off, puts, head,
    carrier.mpr (OnCarrier.of_pairs old.pairs), fun j hj u => (data j hj u).2.1,
    fun j hj u => (data j hj u).2.2, fun N => (strips N).trans (lab.motion_strips G N),
    ?_, ?_, ?_, lab.placed_escape G escape, ⟨A, action, fun j hj u => fixed _ (data j hj u).1⟩,
    joint, forward, inverse⟩
  · intro j v hv
    exact (congrArg (lab.motion G) (radial j v hv)).trans (lab.motion_emission G (true,j) 0 v hv)
  · intro v hv
    have he : lowNumber (base c) v = v := by
      unfold lowNumber
      simpa only [finiteCount, Nat.cast_ofNat] using hv
    exact (congrArg (lab.motion G) ((low v hv).trans he.symm)).trans ((lab.motion_low G v).trans he)
  · intro v hv
    exact (congrArg (lab.motion G) (small v hv)).trans (square v hv)

end QG.Scalar.Integration.RegisteredClockBlocks
