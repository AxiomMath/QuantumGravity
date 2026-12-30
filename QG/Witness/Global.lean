import QG.Witness.Effects
import QG.Witness.Stock
import QG.Cutoffs.Trial

/-! The concrete global operations of Volume I on the installed witness. Preparations,
physical waits, spectral effects and charge records. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace ENNReal
namespace QG.Witness
open ScalarModel Recognition Construction

variable {H K : Hilbert} {X : Type} [MeasurableSpace X] [StandardBorelSpace X]

def noOutput (H K : Hilbert) : Operation H K :=
  twoBranch 0 0 (fun _ => by simp)

def channelFamily (P : X → Channel H K)
    (hm : ∀ ρ : State H, ∀ T, Measurable fun x => ρ.read ((P x).pull T)) :
    Instrument H K X Unit where
  event x D := if () ∈ D then (P x).toOperation else noOutput H K
  total _ := by simp [Channel.total]
  countable x D _ hp ρ T := by
    have hz : ρ.read ((noOutput H K).pull T) = 0 := by
      simp [noOutput, twoBranch, add_apply, sandwichZero, Density.read]
    by_cases h : () ∈ ⋃ i, D i
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      have h' : (if () ∈ ⋃ j, D j then (P x).toOperation else noOutput H K) =
          (if () ∈ D i then (P x).toOperation else noOutput H K) := by
        rw [ite_eq_left h, ite_eq_left hi]
      rw [h']
      refine hasSum_single i fun j hji => ?_
      rw [ite_eq_right (Set.disjoint_left.mp (hp hji.symm) hi),hz]
    have he (j) : () ∉ D j := fun hj => h (Set.mem_iUnion.mpr ⟨j,hj⟩)
    simp only [ite_eq_right h, ite_eq_right (he _), hz]
    exact hasSum_zero
  settings D _ ρ T := by
    by_cases h : () ∈ D
    · simp only [ite_eq_left h]
      exact hm ρ T
    simp only [ite_eq_right h]
    exact measurable_const

theorem channelPull (P : X → Channel H K) (hm) (s : X) (T : Op K) :
    ((channelFamily P hm).event s Set.univ).pull T = (P s).pull T := by
  simp only [channelFamily, Set.mem_univ, ite_true]

def preparations (σ : X → State K) (h : ∀ T, Measurable fun s => (σ s).read T)
    (H : Hilbert) : Instrument H K X Unit :=
  channelFamily (fun s => prepare H (σ s)) fun ρ T => by
    change Measurable fun s => ρ.read ((σ s).read T • (1 : Op H))
    simp only [readScale, readOne, mul_one]
    exact h T

def rotation (U : Unitary H H) : Channel H H :=
  inclusionChannel U.toLinearIsometry

theorem rotationPull (U : Unitary H H) (T : Op H) :
    (rotation U).pull T = pullOp U T := by
  change (sandwich (unitaryOp U) + sandwich (0 : Op H)) T = _
  rw [add_apply, sandwichZero, add_zero]
  have h : (unitaryOp U).adjoint = unitaryOp U.symm := U.adjoint_eq_symm
  change (unitaryOp U).adjoint.comp (T.comp (unitaryOp U)) = _
  rw [h]
  rfl

theorem rotationInner (U : Unitary H H) (T : Op H) (v w : H.E) :
    ⟪v,(rotation U).pull T w⟫_ℂ = ⟪U v,T (U w)⟫_ℂ := by
  change ⟪v,(sandwich (unitaryOp U) + sandwich (0 : Op H)) T w⟫_ℂ = _
  rw [add_apply, sandwichZero, add_zero]
  exact sandwichEntry _ _ _ _

variable {c : Constants} (x : Realized c)

def waiting : Instrument x.H x.H ℝ Unit :=
  channelFamily (fun t => rotation (x.wait t)) fun ρ T => by
    have he (v) : Continuous fun t => x.wait t v := by
      simp only [Realized.wait, ← x.C.time]
      exact (x.C.stronglyContinuous v).comp (by fun_prop)
    apply measurableRead (σ := fun _ : ℝ => ρ) (fun _ => measurable_const)
    intro v w
    simp only [rotationInner]
    exact ((he v).inner (T.continuous.comp (he w))).measurable

theorem waitingPull (t : ℝ) (T : Op x.H) :
    ((waiting x).event t Set.univ).pull T = waitMap x t T :=
  (channelPull _ _ _ _).trans (rotationPull _ _)

def displacedVacuum (z : Label) : State x.H :=
  Density.pure (x.kick z x.o) ((x.kick z).norm_map x.o |>.trans (Cutoffs.vacuumNorm x.D))

theorem displacedRead (z : Label) (T : Op x.H) :
    (displacedVacuum x z).read T = ⟪x.kick z x.o, T (x.kick z x.o)⟫_ℂ :=
  pureRead _ _ _

def cutPreparations [TopologicalSpace X] [BorelSpace X] (z : X → Label) (hz : Continuous z) :
    Instrument x.H x.H X Unit :=
  preparations (fun s => displacedVacuum x (z s)) (fun T => by
    have hv : Continuous (fun s => x.kick (z s) x.o) := (x.C.strong x.o).comp hz
    simp only [displacedRead]
    exact (hv.inner (T.continuous.comp hv)).measurable) x.H

theorem energyMarginal (ρ : State x.H) :
    (stateLaw ρ x.C.charge).map Prod.fst = stateLaw ρ x.D.energy := by
  apply Measure.ext
  intro D hd
  rw [Measure.map_apply measurable_fst hd]
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply Complex.ofReal_injective
  rw [← readProjection ρ _ (measurable_fst hd), ← readProjection ρ _ hd, x.C.energy _ hd]

theorem trueCharges (ρ : State x.H) (f : Four → ℝ) :
    scatterLaw x ρ f = ∫⁻ p, ENNReal.ofReal (f p) ∂stateLaw ρ x.C.charge :=
  (lintegral_sum_measure _ _).symm

end QG.Witness
