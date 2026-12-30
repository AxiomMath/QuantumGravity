import QG.Scalar.Fields.Transfers.MovingHardSpectatorEnergyTransfer

/-! Ordered collision terms assembled from the two literal orientations
of each measured coefficient. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion Canonical.RadialDelay
open private movingOrderedWait_collisionRegion_measurable movingOrderedWait_collisionRegion_perm
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionProjection
open private collisionTaper_borel from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSandwich

namespace MixedCollisionRow

variable {j : ℕ} (A : MixedCollisionRow j)

/-- Exchange the two active lists and their hard groups, conjugating the
same measured matrix entry. The spectator measure is retained. -/
def reverse : MixedCollisionRow j where
  m := A.n
  n := A.m
  l := A.l
  inputHard := A.outputHard
  outputHard := A.inputHard
  inputNonempty := A.outputNonempty
  outputNonempty := A.inputNonempty
  inputBound := A.outputBound
  outputBound := A.inputBound
  radius := A.radius
  bound := A.bound
  radius_nonneg := A.radius_nonneg
  spectatorEnergy := A.spectatorEnergy
  energy_measurable := A.energy_measurable
  kernel := trialReverseSpinKernel A.kernel
  kernel_measurable d e :=
    Complex.continuous_conj.measurable.comp ((A.kernel_measurable e d).comp measurable_swap)
  kernel_bound d e z := by
    simpa only [trialReverseSpinKernel, trialReverseKernel, Complex.norm_conj] using
      A.kernel_bound e d (z.2,z.1)
  kernel_support d e z hz := by
    have hh := A.kernel_support e d (z := (z.2,z.1)) (fun he => hz (by
      simp [trialReverseSpinKernel, trialReverseKernel, he]))
    exact ⟨hh.2, hh.1⟩

variable {H : Hilbert} {c : Constants} (G : Fock H c.hbar)

theorem operator_reverse (r : ℝ) : star (A.operator G r) = A.reverse.operator G r :=
  hardMixedCollisionBlock_reverse c A.energy_measurable A.radius_nonneg A.kernel_measurable
    A.kernel_bound A.kernel_support A.reverse.kernel_measurable A.reverse.kernel_bound
    A.reverse.kernel_support G r A.inputHard A.outputHard

end MixedCollisionRow

variable {c : Constants} {H : Hilbert} {ι : Type*} {j : ℕ}
variable (G : Fock H c.hbar) (s : Finset ι) (A : ι → MixedCollisionRow j)

/-- A finite list of prescribed orientations, with the opposite
orientations taken from their literal adjoint coefficients. -/
def movingHardCollisionPairedSum (r : ℝ) : Op H :=
  movingHardCollisionSum G s A r + movingHardCollisionSum G s (fun i => (A i).reverse) r

theorem movingHardCollisionPairedSum_selfAdjoint (r : ℝ) :
    IsSelfAdjoint (movingHardCollisionPairedSum G s A r) := by
  have he : star (movingHardCollisionSum G s A r) =
      movingHardCollisionSum G s (fun i => (A i).reverse) r := by
    simp only [movingHardCollisionSum, star_sum]
    exact Finset.sum_congr rfl fun i _ => (A i).operator_reverse G r
  change star (movingHardCollisionPairedSum G s A r) = _
  simp only [movingHardCollisionPairedSum, ← he, star_add, star_star, add_comm]

theorem movingHardCollisionPairedSum_transfer {r C : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hRadius : C ^ 2 ≤ r)
    (hRows : ∀ i ∈ s, c.hbar * max ((A i).m+2 : ℕ) ((A i).n+2 : ℕ) * (A i).radius +
      8 * |c.hbar| * (A i).l ≤ C) :
    TrialTransferUp G.energy (movingHardCollisionPairedSum G s A r) (Real.sqrt r) := by
  have hForward := movingHardCollisionSum_sqrt_transfer G s A hr hC hRadius fun i hi => by
    refine le_trans (add_le_add_left ?_ _) (hRows i hi)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast le_max_left ((A i).m+2) ((A i).n+2)) c.quantum.le) (A i).radius_nonneg
  have hReverse := movingHardCollisionSum_sqrt_transfer G s (fun i => (A i).reverse) hr hC hRadius
    fun i hi => by
      change c.hbar * ((A i).n+2 : ℕ) * (A i).radius + 8 * |c.hbar| * (A i).l ≤ C
      refine le_trans (add_le_add_left ?_ _) (hRows i hi)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by exact_mod_cast le_max_right ((A i).m+2) ((A i).n+2)) c.quantum.le) (A i).radius_nonneg
  intro b
  simp only [movingHardCollisionPairedSum, mul_add, add_mul, hForward b, hReverse b]

theorem movingHardCollisionPairedSum_momentum (r : ℝ) {B : Set Space3} (hB : MeasurableSet B) :
    Commute (movingHardCollisionPairedSum G s A r) (G.charge.P (Prod.snd ⁻¹' B)) :=
  (movingHardCollisionSum_momentum G s A r hB).add_left
    (movingHardCollisionSum_momentum G s (fun i => (A i).reverse) r hB)

theorem movingHardCollisionPairedSum_decay (r : ℝ) (ϑ : Canonical.LogMass.Cutoff) (v : H.E) :
    Tendsto (fun t => movingHardCollisionPairedSum G s A r (G.free t v)) (cocompact ℝ) (𝓝 0) := by
  have h := (movingHardCollisionSum_decay G s A r ϑ v).add
    (movingHardCollisionSum_decay G s (fun i => (A i).reverse) r ϑ v)
  simpa only [movingHardCollisionPairedSum, add_apply, Pi.add_apply, add_zero] using h

variable {M : UpperMesh} (x : Realized c) (d : Design c M) (F : Profiles) (a start : ℝ) (i : ℕ)

/-- The full physical charge commutes with the exterior collision cut.
In particular the hard-count and dyadic exclusions preserve momentum. -/
theorem movingOrderedWait_collisionProjection_charge {D : Set Four} (hD : MeasurableSet D) :
    Commute (movingOrderedWait_collisionProjection x d F a start i) (x.F.charge.P D) :=
  shellSetProjection_charge x _ (movingOrderedWait_collisionRegion_measurable d F a start i)
    (movingOrderedWait_collisionRegion_perm d F a start i) hD

private theorem movingOrderedWait_energyBound_charge {D : Set Four} (hD : MeasurableSet D)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    Commute (x.F.energy.bounded f) (x.F.charge.P D) := by
  apply ContinuousLinearMap.ext
  intro v
  change x.F.energy.bounded f (x.F.charge.P D v) = x.F.charge.P D (x.F.energy.bounded f v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [x.F.particles D hD n (x.F.energy.bounded f v), x.F.particles D hD n v,
    fock_energy_bounded_wave x.F hf n v,
    fock_energy_bounded_wave x.F hf n (x.F.charge.P D v)] with k h₁ h₂ h₃ h₄
  by_cases hk : freeTotal c.hbar k ∈ D
  · simp only [h₁, h₂, h₃, h₄, hk, ite_true]
  · simp only [h₁, h₂, h₄, hk, ite_false, smul_zero]

/-- The exterior factors preserve the middle operator's physical spatial
charge identity, on every Borel momentum event. -/
theorem movingOrderedWait_collisionSandwich_momentum {χ : ℝ → ℝ}
    (hχ : Measurable χ) {C : ℝ} (hC : ∀ e, |χ e| ≤ C) {V : Op x.H}
    {B : Set Space3} (hB : MeasurableSet B)
    (hV : Commute V (x.F.charge.P (Prod.snd ⁻¹' B))) :
    Commute (movingOrderedWait_collisionSandwich x d F a start i χ V)
      (x.F.charge.P (Prod.snd ⁻¹' B)) := by
  have hP := movingOrderedWait_collisionProjection_charge x d F a start i (measurable_snd hB)
  have hW := movingOrderedWait_energyBound_charge x (measurable_snd hB) (collisionTaper_borel i hχ hC)
  exact ((hP.mul_left hW).mul_left hV).mul_left (hW.mul_left hP)

end QG.Scalar.Fields
