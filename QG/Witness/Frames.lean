import QG.Witness.Global
import QG.Witness.Continuum
import QG.ScalarModel.Transport

/-! Volume V · Transporting the experiment. Conjugate the whole operation on each event,
retaining the conditional and spectral laws. -/

noncomputable section
open MeasureTheory
namespace QG.Witness
open ScalarModel Recognition

variable {H K : Hilbert} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def inFrame (U : Unitary H H) (ρ : State H) : State H where
  vec := U ∘ ρ.vec
  trace_one := by simp only [Function.comp_apply, U.norm_map]; exact ρ.trace_one

theorem pushed (U : Unitary H H) (ρ : State H) : Transport.push U ρ (inFrame U ρ) := by
  intro T
  rw [← rotationPull]
  exact tsum_congr fun i => (rotationInner U T (ρ.vec i) (ρ.vec i)).symm

theorem cancelPull (U : Unitary H H) (T : Op H) :
    pullOp U (pullOp U.symm T) = T := by
  apply ContinuousLinearMap.ext
  intro v
  change U.symm (U (T (U.symm (U v)))) = T v
  rw [U.symm_apply_apply, U.symm_apply_apply]

theorem priceLaw {A B : ScalarModel.Spectral H X} {U : Unitary H H} {ρ σ : State H}
    (h : Transported A B U) (hp : Transport.push U ρ σ) :
    stateLaw ρ A = stateLaw σ B := by
  apply finiteMeasureExt
  intro D hd
  have he : pullOp U (B.P D) = A.P D := by
    apply ContinuousLinearMap.ext
    intro v
    change U.symm (B.P D (U v)) = A.P D v
    rw [U.symm_apply_eq]
    exact (h D hd v).symm
  apply Complex.ofReal_injective
  rw [← readProjection _ _ hd, ← readProjection _ _ hd, hp, he]

theorem priceTransport (U : Unitary H H) (A : Spectrum H) :
    Transport.transportedPrice U A (carriedPVM U A).spectral := by
  have he := carried U A
  refine ⟨he, Spectral.transportGraph he Complex.measurable_ofReal, fun ρ σ hp => ?_⟩
  rw [trueMean, trueMean, priceLaw he hp]

variable (U : Unitary H H) (V : Unitary K K)

def rotateEvent (M : Operation H K) : Operation H K where
  pull := (rotation U.symm).pull.comp (M.pull.comp (rotation V).pull)
  cp n T h := (rotation U.symm).cp _ _ (M.cp _ _ ((rotation V).cp n T h))
  normal ρ := by
    obtain ⟨v,hs,hb,he⟩ := M.normal (inFrame U.symm ρ)
    refine ⟨V ∘ v,?_,?_,fun T => ?_⟩
    · simpa only [Function.comp_apply, V.norm_map] using hs
    · simpa only [Function.comp_apply, V.norm_map] using hb
    change ρ.read ((rotation U.symm).pull (M.pull ((rotation V).pull T))) = _
    rw [rotationPull, ← pushed U.symm ρ _, he]
    exact tsum_congr fun _ => rotationInner _ _ _ _

theorem rotatedPull (M : Operation H K) (T : Op K) :
    (rotateEvent U V M).pull T = Transport.pulled U V M.pull T := by
  change (rotation U.symm).pull (M.pull ((rotation V).pull T)) = _
  rw [rotationPull, rotationPull]
  rfl

theorem rotatedRead {ρ σ : State H} (hp : Transport.push U ρ σ) (M : Operation H K) (T : Op K) :
    σ.read ((rotateEvent U V M).pull T) = ρ.read (M.pull (pullOp V T)) := by
  rw [rotatedPull, hp, Transport.pulled, Function.comp_apply, cancelPull]
  rfl

theorem unitPull : pullOp U 1 = 1 := (rotationPull _ _).symm.trans (rotation U).total

theorem rotatedMass {ρ σ : State H} (hp : Transport.push U ρ σ) (M : Operation H K) :
    M.probability ρ = (rotateEvent U V M).probability σ := by
  rw [Operation.probability, Operation.probability, rotatedRead U V hp, unitPull]

variable [StandardBorelSpace X] [StandardBorelSpace Y]

def reframe (I : Instrument H K X Y) : Instrument H K X Y where
  event s D := rotateEvent U V (I.event s D)
  total s := by
    rw [rotatedPull]
    change pullOp U.symm ((I.event s Set.univ).pull (pullOp V 1)) = _
    rw [unitPull, I.total, unitPull]
  countable s D hd ha ρ T := by
    simp only [rotatedPull, Transport.pulled, Function.comp_apply, ← pushed U.symm ρ _]
    exact I.countable s D hd ha _ _
  settings D hd ρ T := by
    simp only [rotatedPull, Transport.pulled, Function.comp_apply, ← pushed U.symm ρ _]
    exact I.settings D hd _ _

theorem normalExperiments : Transport.normalExperiments U := by
  refine ⟨fun A => ⟨_,priceTransport U A⟩, fun ρ => ⟨_,pushed U ρ,?_⟩⟩
  intro K W S Z _ _ _ _ I
  refine ⟨reframe U W I, fun s D _ => ⟨rotatedPull _ _ _,rotatedMass _ _ (pushed U ρ) _,
    fun τ ht => ⟨_,pushed W τ,?_⟩⟩⟩
  change (rotateEvent U W (I.event s D)).conditionalState _ _
  rw [Operation.conditionalState, ← rotatedMass U W (pushed U ρ)]
  refine ⟨ht.1, fun T => ?_⟩
  rw [rotatedRead U W (pushed U ρ), ht.2, pushed W τ _]

end QG.Witness
