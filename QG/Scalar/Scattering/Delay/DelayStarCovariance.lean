import QG.Scalar.Scattering.Delay.DelayStarForms

/-! Cancellation of the common physical free phase on the cut measure. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay Canonical.LogMass

variable {c : Constants} {x : Realized c}

open private pairSlotTerm from QG.Scalar.Scattering.Delay.DelayStarSchur
open private pairSlotMeasure pairSlot_coords_quasi AllActiveColumns activeCutQuartic_apply from QG.Scalar.Scattering.Delay.DelayStarQuartic
open private originalActiveCutQuartic rawActiveColumns rawActiveColumns_ae starActiveColumns
  starActiveColumns_ae from QG.Scalar.Scattering.Delay.DelayStarForms
open private PairWithSpectators activeCartesianVolume spectatorRestReturn spectatorRestReturnLp
  spectatorRestReturn_memLp maskedStarRestEvolution maskedStarRestEvolution_screen from QG.Scalar.Scattering.Delay.DelayStarReturn
open private maskedStarRestEvolution_return from QG.Scalar.Scattering.Delay.DelayStarCartesian
open private maskedSpectator from QG.Scalar.Scattering.Delay.DelayStarSections
open private leftCartesian rightCartesian shellEnergySet from QG.Scalar.Scattering.LowerClock.LiftIntegrability
open private delay_forward_unit from QG.Scalar.Scattering.Delay.DelayQuarticFree

open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private freeTotal_append_active_spectators from QG.Scalar.Scattering.Delay.DelayStarPhase

private def activePhysicalPhase (c : Constants) (n : ℕ) (t : ℝ)
    (z : PairWithSpectators n) : ℂ :=
  forward c.hbar t (total (c.hbar • z.2) + freeTotal c.hbar z.1).1

private theorem delay_forward_cancel (hbar t e : ℝ) :
    forward hbar t e * forward hbar (-t) e = 1 := by
  have h : forward hbar t * forward hbar (-t) = (1 : ℝ → ℂ) := by
    simp only [forwardWave, ← waveAdd]
    rw [show -t / hbar + -(-t) / hbar = 0 by ring, waveZero]
  exact congrFun h e

private theorem originalActiveCutQuartic_phase (p : Packets x) (A : CollisionData)
    (D : ℝ) (n : ℕ) (t : ℝ) (U V U' V' : AllActiveColumns n)
    (hU : ∀ a i, U' a i =ᵐ[activeCartesianVolume n]
      fun z => activePhysicalPhase c n t z * U a i z)
    (hV : ∀ a i, V' a i =ᵐ[activeCartesianVolume n]
      fun z => activePhysicalPhase c n t z * V a i z) :
    originalActiveCutQuartic p A D n U' V' = originalActiveCutQuartic p A D n U V := by
  let ρ := pairSlotMeasure p D n
  let ν : Measure (Shell n) := volume
  let μ := p.measure 2 2
  have hμ := p.coarea 2 2 (by decide) (by decide)
  let := conservation_sigmaFinite hμ
  obtain ⟨hL, hR⟩ := pairSlot_coords_quasi p D n
  have hc := (quasiMeasurePreserving_snd (μ := ν) (ν := μ.restrict (shellEnergySet 2 2 D))).ae
    (ae_mono Measure.restrict_le_self hμ.1)
  simp only [originalActiveCutQuartic, activeCutQuartic_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards [hc, hL.ae (hU a i), hR.ae (hV a j)] with z hz hu hv
  unfold pairSlotTerm
  rw [hu, hv]
  have he : activePhysicalPhase c n t (z.1, leftCartesian c z.2) =
      activePhysicalPhase c n t (z.1, rightCartesian c z.2) := by
    simp only [activePhysicalPhase, leftCartesian, rightCartesian, smul_inv_smul₀ c.quantum.ne', hz.2.2]
  rw [he]
  let η := activePhysicalPhase c n t (z.1, rightCartesian c z.2)
  have hη : conj η * η = 1 := delay_forward_unit c.hbar t _
  simp only [map_mul]
  linear_combination
    (conj (jac c z.2.2 : ℂ) * conj (V a j (z.1, rightCartesian c z.2)) *
      pairKernel A c false z.2.1 z.2.2 i j *
      (jac c z.2.1 : ℂ) * U a i (z.1, leftCartesian c z.2)) * hη

private theorem rawActiveColumns_free (W : Windows) (n : ℕ) (u : x.H.E) (t : ℝ)
    (a : Spins n) (i : Spins 2) :
    rawActiveColumns W n (x.F.free t u) a i =ᵐ[activeCartesianVolume n]
      fun z => activePhysicalPhase c n t z * rawActiveColumns W n u a i z := by
  have hw := (append_swap_volume_preserving 2 n).quasiMeasurePreserving.ae
    (fock_energy_bounded_wave x.F (forwardBB c.hbar t) (2+n) u)
  filter_upwards [hw, rawActiveColumns_ae W n (x.F.free t u) a i, rawActiveColumns_ae W n u a i]
    with z hz h₁ h₂
  let q := c.hbar • z.2
  have he : freeTotal c.hbar (Fin.append z.2 z.1) = total q + freeTotal c.hbar z.1 := by
    simpa only [q, inv_smul_smul₀ c.quantum.ne'] using
      freeTotal_append_active_spectators c q z.1
  have h := congrFun hz (Fin.append i a)
  change x.F.wave (2+n) (x.F.free t u) (Fin.append z.2 z.1) (Fin.append i a) = _ at h
  rw [h₁, h₂]
  by_cases hq : Q₂ c W (2+n) q
  · simp only [cartesian, maskedSpectator, restrictPair, show Q₂ c W (2+n) (c.hbar • z.2) from hq,
      ite_true, spectator, invariant, inv_smul_smul₀ c.quantum.ne', h, he, Pi.smul_apply,
      smul_eq_mul, activePhysicalPhase, q]
    ring
  · simp only [cartesian, maskedSpectator, restrictPair, show ¬ Q₂ c W (2+n) (c.hbar • z.2) from hq,
      ite_false, zero_div, mul_zero]

private def starConjugateActiveColumns (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (u : x.H.E) (t : ℝ) : AllActiveColumns n :=
  fun a i => spectatorRestReturnLp c ϑ n (maskedStarRestEvolution ϑ W n u a t)
    (maskedStarRestEvolution_screen ϑ W n u a t) i

private theorem starActiveColumns_free (ϑ : Cutoff) (W : Windows) (n : ℕ) (u : x.H.E)
    (t : ℝ) (a : Spins n) (i : Spins 2) :
    starActiveColumns ϑ W n (x.F.free t u) a i =ᵐ[activeCartesianVolume n]
      fun z => activePhysicalPhase c n t z * starConjugateActiveColumns ϑ W n u t a i z := by
  filter_upwards [starActiveColumns_ae ϑ W n (x.F.free t u) a i,
    (spectatorRestReturn_memLp c ϑ n _ (maskedStarRestEvolution_screen ϑ W n u a t) i).coeFn_toLp,
    maskedStarRestEvolution_return ϑ W n u a t] with z hu ht hz
  rw [hu, show starConjugateActiveColumns ϑ W n u t a i z = _ from ht]
  simp only [spectatorRestReturn, hz, Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← mul_assoc,
    activePhysicalPhase, delay_forward_cancel, one_mul, cartesian]

end QG.Scalar.Scattering
