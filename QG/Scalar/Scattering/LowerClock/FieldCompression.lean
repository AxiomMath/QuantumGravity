import QG.Scalar.Scattering.Products.FieldClockLift
import QG.Scalar.Scattering.LowerClock.LowerClockBareReconstruction
import QG.Scalar.Scattering.Collision.Generators.FullTruncatedCore

/-! Positive-phase transport on the exact energy and number compression
of a collision lift. The same slot test works for the one-step part and
each finite valence restriction of the ordinary part. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical

open private LowerClockSlotAbsoluteBound lowerClock_slotMeasure
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_cutKernel lowerClock_zeroSlot_bound
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private lowerClock_liftElement_activeSum from QG.Scalar.Scattering.LowerClock.LowerClockBareReconstruction
open private lowerClock_ordinarySlots from QG.Scalar.Scattering.LowerClock.LowerClockBandSlots
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

theorem fieldFamilies_energy (x : Realized c) {Z : Set ℝ} (hZ : MeasurableSet Z) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (x.F.energy.P Z) := by
  classical
  apply fieldFamilies_diagonal
  intro n
  refine ⟨fun z => if (freeTotal c.hbar z).1 ∈ Z then 1 else 0, fun v => ?_⟩
  filter_upwards [energy_wave x hZ n v] with z hz
  rw [hz]
  split_ifs <;> simp

theorem fieldFamilies_compression (x : Realized c) (D : ℝ) (N : ℕ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (collisionCompressionCut x D N) :=
  (fieldFamilies_energy x measurableSet_Iic out).mul (fieldFamilies_number x N out)

/-- Only finite bounds on individual matrix slots are used here. -/
def FieldSlotBounds (p : Packets x) (K : BlockLaw) (D : ℝ) : Prop :=
  ∀ m l n : ℕ, ∃ C : Spins (2+m) → Spins (2+l) → ℝ,
    ∀ i j, LowerClockSlotAbsoluteBound p
      (lowerClock_cutKernel D (K (2+m) (2+l))) n i j (C i j)

theorem fieldOrdinarySlots (hrows : LowerOrdinaryRows p A) (S : Set ℕ)
    {D : ℝ} (hD : 0 ≤ D) : FieldSlotBounds p (higherOrdinaryBlock A c S) D := by
  intro m l n
  by_cases hs : 2+m+(2+l) ∈ S
  · have he : higherOrdinaryBlock A c S (2+m) (2+l) =
        ActiveBands.ordinary A c (2+m) (2+l) := by
      funext u v i j
      by_cases h : 5 ≤ 2+m+(2+l) <;> simp [higherOrdinaryBlock, ActiveBands.ordinary, hs, h]
    rw [he]
    obtain ⟨C,_,h⟩ := lowerClock_ordinarySlots p A hrows D hD m l n
    exact ⟨fun _ _ => C,h⟩
  · rw [show higherOrdinaryBlock A c S (2+m) (2+l) = 0 by simp [higherOrdinaryBlock, hs]]
    exact ⟨fun _ _ => 0, lowerClock_zeroSlot_bound p m l n D⟩

private theorem fieldCompression_support (p : Packets x) (m l n N : ℕ) (D : ℝ)
    (u : x.H.E) (a : Spins n) :
    ∀ᵐ z ∂lowerClock_slotMeasure p m l n, D < (total z.2.1).1 →
      spectator x (collisionCompressionCut x D N u) z.1 a z.2.1 = (0 : Spins (2+m) → ℂ) := by
  let P := p.coarea (2+m) (2+l) (by omega) (by omega)
  let := conservation_sigmaFinite P
  obtain ⟨hL,_⟩ := ae_shell_projections P (local_marginals P)
  let L := QuasiMeasurePreserving.prodMap
    (MeasurePreserving.id (volume : Measure (Shell n))).quasiMeasurePreserving hL
  have h := ae_all_iff.mpr (fun i : Spins (2+m) =>
    L.ae (wave_append_activeEnergy_support (x := x) (r := 2+m) (n := n) _
      (Fin.append i a) (compressionInput_energy D N u)))
  filter_upwards [h] with z hz hD
  funext i
  have e := hz i hD
  change x.F.wave (2+m+n) (collisionCompressionCut x D N u)
    (Fin.append (c.hbar⁻¹ • z.2.1) z.1) (Fin.append i a) = 0 at e
  simp only [spectator, invariant, e, mul_zero, Pi.zero_apply]

theorem FieldSlotBounds.lift {K : BlockLaw} {D : ℝ} (h : FieldSlotBounds p K D)
    (ϑ : LogMass.Cutoff) (N : ℕ) (out : Bool) :
    FieldForm x out (fun u v => liftElement p K N (collisionCompressionCut x D N u)
      (collisionCompressionCut x D N v)) := by
  simp_rw [lowerClock_liftElement_activeSum]
  apply FieldForm.sum
  intro r _
  apply FieldForm.sum
  intro s _
  apply FieldForm.sum
  intro n hn
  have hn' := Finset.mem_range.mp hn
  rw [show r-n = 2+(r-n-2) by omega, show s-n = 2+(s-n-2) by omega]
  obtain ⟨C,hC⟩ := h (r-n-2) (s-n-2) n
  exact fieldForm_bare p ϑ _ n D C hC _ out (fieldFamilies_compression x D N out)
    (collisionCompressionCut_selfAdjoint x D N).adjoint_eq
    (fieldCompression_support p (r-n-2) (s-n-2) n N D)

theorem FieldSlotBounds.core {K : BlockLaw} {D : ℝ} (h : FieldSlotBounds p K D)
    (ϑ : LogMass.Cutoff) (N : ℕ) (out : Bool) :
    FieldForm x out (fun u v => collisionCoreElement p K (compressionInput x D N u)
      (compressionInput x D N v)) :=
  (h.lift ϑ N out).congr fun u v =>
    (collisionCoreElement_eq p K _ _ (compressionInput_count D N u)
      (compressionInput_count D N v)).symm

end QG.Scalar.Scattering
