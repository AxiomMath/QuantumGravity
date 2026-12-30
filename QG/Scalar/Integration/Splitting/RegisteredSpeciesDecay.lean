import QG.Scalar.Integration.Splitting.RegisteredSpeciesCompression
import QG.Scalar.Scattering.Shifts.HardShiftPowers

/-! Free decay for the finite species compression and its bounded exponential. -/

noncomputable section

open Filter MeasureTheory NormedSpace
open scoped Classical Topology

namespace QG.Scalar.Integration.RegisteredSpeciesCompression

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open Canonical.CellFrame (decaysOnFree)
open RegisteredConversionGate RegisteredConversionRow RegisteredConversionWindow RegisteredSplitting
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 500000

private theorem decay_mul_left {c : Constants} {x : Realized c} {D : Op x.H}
    (B : Op x.H) (hD : decaysOnFree x D) : decaysOnFree x (B * D) := by
  intro out v
  have h := (B.continuous.tendsto 0).comp (hD out v)
  rw [map_zero] at h
  exact h

private theorem decay_mul_right {c : Constants} {x : Realized c} {D B : Op x.H}
    (hD : decaysOnFree x D) (hB : ∀ t, Commute B (x.F.free t)) :
    decaysOnFree x (D * B) := by
  intro out v
  exact (hD out (B v)).congr fun t =>
    congrArg D (DFunLike.congr_fun (hB t).eq v).symm

private theorem energyMultiplier_commutes_free {c : Constants} (x : Realized c)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) (t : ℝ) :
    Commute (x.F.energy.bounded f) (x.F.free t) := by
  apply ContinuousLinearMap.ext
  intro v
  change x.F.energy.bounded f (x.F.free t v) = x.F.free t (x.F.energy.bounded f v)
  rw [Fock.free, boundedMul x.F.energy hf (forwardBB _ _),
    boundedMul x.F.energy (forwardBB _ _) hf, mul_comm]

private theorem gate_commutes_free (c : Constants) (B price t : ℝ) :
    Commute (gate c B price) ((base c).F.free t : Op completedHilbert) := by
  apply ContinuousLinearMap.ext
  intro v
  change gate c B price ((base c).F.free t v) = (base c).F.free t (gate c B price v)
  apply completedSectors.ext
  intro n
  filter_upwards [gate_wave c B price n v, gate_wave c B price n ((base c).F.free t v),
    fock_energy_bounded_wave (base c).F (forwardBB c.hbar t) n v,
    fock_energy_bounded_wave (base c).F (forwardBB c.hbar t) n (gate c B price v)]
    with k hg₁ hg₂ he₁ he₂
  change (base c).F.wave n (gate c B price ((base c).F.free t v)) k =
    (base c).F.wave n ((base c).F.free t (gate c B price v)) k
  change (base c).F.wave n ((base c).F.free t v) k = _ at he₁
  change (base c).F.wave n ((base c).F.free t (gate c B price v)) k = _ at he₂
  change (base c).F.wave n (gate c B price v) k =
    (if eligible c B price k then (base c).F.wave n v k else 0) at hg₁
  change (base c).F.wave n (gate c B price ((base c).F.free t v)) k =
    (if eligible c B price k then (base c).F.wave n ((base c).F.free t v) k else 0) at hg₂
  rw [hg₂, he₁, he₂, hg₁]
  split_ifs <;> simp

private theorem row_decay (c : Constants) (s : Schedule) (stage : ℕ → ℕ) (j : ℕ)
    (L K : Op completedHilbert) (hL : decaysOnFree (base c) L) :
    decaysOnFree (base c) (row c s stage j L K) := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
  let W := E.bounded (wide c j)
  let P := gate c (r j) ((stage j : ℝ) ^ (-(3 / 4) : ℝ))
  let T := RegisteredConversionRow.sandwich c stage j L K
  have hP : ∀ t, Commute P ((base c).F.free t) := gate_commutes_free c _ _
  have hT : decaysOnFree (base c) T := by
    change decaysOnFree (base c) (P * L * K * L * P)
    exact decay_mul_right (x := base c) (D := P * L * K * L) (B := P)
      (decay_mul_left (x := base c) (P * L * K) hL) hP
  have hN : ∀ t, Commute N ((base c).F.free t) :=
    energyMultiplier_commutes_free (base c) (bbMul (narrow_borel c s j) (narrow_borel c s j))
  have hW : ∀ t, Commute W ((base c).F.free t) :=
    energyMultiplier_commutes_free (base c) (wide_borel c j)
  have hNW := decay_mul_right (x := base c) (D := N * T) (B := W)
    (decay_mul_left (x := base c) N hT) hW
  have hWN := decay_mul_right (x := base c) (D := W * T) (B := N)
    (decay_mul_left (x := base c) W hT) hN
  intro out v
  have hLimit := ((hNW out v).add (hWN out v)).const_smul (1 / 2 : ℂ)
  rw [add_zero, smul_zero] at hLimit
  exact hLimit.congr fun t => (row_apply c s stage j L K ((base c).F.free t v)).symm

/-- The rightmost near test pays decay in both placements of the original
conversion row. Every other right factor commutes with free evolution. -/
theorem decay_free (D : PairDyads) (c : Constants) (s : Schedule) (stage : ℕ → ℕ)
    {a : ℝ} (ha : 0 < a) (L : ℕ → Op completedHilbert)
    {A : Set ℝ} (hA : MeasurableSet A) (first last : ℕ)
    (hL : ∀ j ≥ first, decaysOnFree (base c) (L j)) :
    decaysOnFree (base c) (compression D c s stage ha L A first last) := by
  let P : Op completedHilbert := (base c).F.energy.P A
  have hP (t : ℝ) : Commute P ((base c).F.free t) :=
    ContinuousLinearMap.ext (delayFreeCommutation_of_energyProjection (base c) hA t)
  let S : Op completedHilbert := ∑ j ∈ Finset.Ico first last, speciesRow D c s stage ha L j
  have hSum : decaysOnFree (base c) S := by
    intro out v
    have hTerm (j : ℕ) (hj : j ∈ Finset.Ico first last) :
        decaysOnFree (base c) (speciesRow D c s stage ha L j) :=
      row_decay c s stage j (L j) _ (hL j (Finset.mem_Ico.mp hj).1)
    have hLimit := tendsto_finsetSum (Finset.Ico first last) fun j hj => hTerm j hj out v
    rw [Finset.sum_const_zero] at hLimit
    refine hLimit.congr fun t => ?_
    let w : completedHilbert.E := (base c).F.free t v
    change (∑ j ∈ Finset.Ico first last, speciesRow D c s stage ha L j w) =
      (∑ j ∈ Finset.Ico first last, speciesRow D c s stage ha L j) w
    rw [_root_.sum_apply]
  change decaysOnFree (base c) (P * S * P)
  exact decay_mul_right (x := base c) (D := P * S) (B := P)
    (decay_mul_left (x := base c) P hSum) hP

/-- A bounded exponential displacement has the same two free zero limits as
its generator. The shifted power series provides a bounded left factor. -/
theorem decaysOnFree_exp {c : Constants} {x : Realized c} {K : Op x.H}
    (hK : decaysOnFree x K) (t : ℝ) :
    decaysOnFree x (NormedSpace.exp (t • (Complex.I • K)) - 1) := by
  let X : Op x.H := t • (Complex.I • K)
  obtain ⟨Y, hY⟩ := exp_displacement_factor (star X)
  have he : exp X - 1 = star Y * X := by
    simpa only [star_sub, NormedSpace.star_exp, star_star, star_one, star_mul] using congrArg star hY
  change decaysOnFree x (exp X - 1)
  rw [he]
  apply decay_mul_left
  intro out v
  simpa only [X, smul_apply, smul_zero] using ((hK out v).const_smul Complex.I).const_smul t

end QG.Scalar.Integration.RegisteredSpeciesCompression
