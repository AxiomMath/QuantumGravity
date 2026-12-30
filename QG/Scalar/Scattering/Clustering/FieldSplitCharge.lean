import QG.Scalar.Scattering.Clustering.FieldSplit
import QG.Scalar.Scattering.Radial.OccupationRadialPhase
import QG.Scalar.Scattering.Products.PoleSingleTest

/-! Bounded charge multipliers and inverse free flight for split outputs. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel
open private fock_charge_bounded_wave from QG.Scalar.Scattering.Products.PoleSingleTest

/-- A bounded Borel charge test acts on each split coefficient by the same
Cartesian wave multiplier, preserving its occupation and partition support. -/
theorem SplitOutput.charge {c : Constants} {x : Realized c} {u : ℝ → x.H.E}
    (hu : SplitOutput x u) {A : Four → ℂ} (hA : IsBoundedBorel A) :
    SplitOutput x (fun t => x.F.charge.bounded A (u t)) := by
  obtain ⟨N, hN, h⟩ := hu
  refine ⟨N, ?_, ?_⟩
  · intro n hn t
    filter_upwards [fock_charge_bounded_wave x.F hA (u t) n, hN n hn t] with k hCharge hZero
    change x.F.wave n (u t) k = 0 at hZero
    rw [hCharge, hZero, smul_zero]
    rfl
  · intro n
    obtain ⟨f, hf, hWave⟩ := h n
    let a (k : Shell n) : ℂ := A (freeTotal c.hbar k)
    let g (p : SignedPhasePartition n) : Sector n := fun k i => a k * f p k i
    refine ⟨g, ⟨?_, ?_⟩, ?_⟩
    · intro p i
      have ha : IsBoundedBorel a :=
        Boson.bb_comp hA ((Boson.ShellObservable.charge c.hbar).measurable n)
      exact Recognition.bbTimes ha (hf.finite p i)
    · intro p hp
      funext k i
      simp only [g, hf.split p hp, Pi.zero_apply, mul_zero]
    · intro t
      filter_upwards [fock_charge_bounded_wave x.F hA (u t) n, hWave t] with k hCharge hk
      rw [hCharge, hk]
      funext i
      simp only [splitSector, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, g, a]
      exact Finset.sum_congr rfl fun p _ => mul_left_comm _ _ _

private theorem inverse_free_signed_phase (c : Constants) {n : ℕ} (p : SignedPhasePartition n)
    (t : ℝ) (k : Shell n) :
    forward c.hbar (-t) (freeTotal c.hbar k).1 * signedPhaseFactor c p t k =
      cis (t * splitGap c p k) := by
  unfold forward signedPhaseFactor cis splitGap
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Undoing free flight turns each signed phase into its split-gap phase,
with the same coefficients and finite occupation cutoff. -/
theorem splitOutput_of_signed {c : Constants} (x : Realized c) (u : ℝ → x.H.E) (N : ℕ)
    (hN : ∀ n, N < n → ∀ t, x.F.wave n (u t) =ᵐ[volume] 0)
    (h : ∀ n, ∃ f : SignedPhasePartition n → Sector n, SplitCoefficients f ∧
      ∀ t, x.F.wave n (u t) =ᵐ[volume] signedPhaseSector c t f) :
    SplitOutput x (fun t => x.F.free (-t) (u t)) := by
  refine ⟨N, ?_, ?_⟩
  · intro n hn t
    filter_upwards [fock_energy_bounded_wave x.F (Recognition.forwardBB c.hbar (-t)) n (u t),
      hN n hn t] with k hFree hZero
    change x.F.wave n (u t) k = 0 at hZero
    change x.F.wave n (x.F.energy.bounded (forward c.hbar (-t)) (u t)) k = _
    rw [hFree, hZero, smul_zero]
    rfl
  · intro n
    obtain ⟨f, hf, hWave⟩ := h n
    refine ⟨f, hf, fun t => ?_⟩
    filter_upwards [fock_energy_bounded_wave x.F (Recognition.forwardBB c.hbar (-t)) n (u t),
      hWave t] with k hFree hk
    change x.F.wave n (x.F.energy.bounded (forward c.hbar (-t)) (u t)) k = _
    rw [hFree, hk]
    funext i
    simp only [signedPhaseSector, splitSector, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_assoc, inverse_free_signed_phase]

end QG.Scalar.Scattering
