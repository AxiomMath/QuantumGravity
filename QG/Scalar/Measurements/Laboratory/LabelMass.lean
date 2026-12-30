import QG.ScalarModel.LabFrame
import QG.Scalar.Scattering.Radial.FockRadialAssembly
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrability of the actual labelled Fock read from its joint sector rows. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open Scattering (sectorInner_diag_re fock_sector_diagonal_hasSum)

set_option autoImplicit false

variable {c : Constants}

private theorem highSupport_in_closedBall (c : Constants) (j : ℕ) :
    ∃ R : ℝ, ∀ p : Forty, highSupport c j p → p ∈ Metric.closedBall (0 : Forty) R := by
  have hLen : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let b (i : Fin 40) := (bandSlot j i + (j : ℝ) ^ (-3 : ℤ)) / c.length
  obtain ⟨R, hR⟩ := (finite_range b).bddAbove
  refine ⟨max 0 R, fun p hp => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_left _ _)]
  intro i
  refine le_trans (b := b i) ?_ ((hR (mem_range_self i)).trans (le_max_right _ _))
  rw [show b i = _ from rfl, le_div_iff₀' hLen]
  linarith [(abs_lt.mp (hp i)).2]

private theorem diagonal_eq_zero {m : ℕ} {g : Sector m}
    (h : g =ᵐ[volume] 0) : (sectorInner g g).re = 0 := by
  rw [Boson.sectorInner_congr h h]
  simp [sectorInner]

/-- The finite occupation cutoff gives a square-integrable read. Bounded
support in the head momenta then gives integrability. -/
theorem splitHigh_mass {x : Realized c} {j : ℕ} (v : x.H.E) (u : Forty → x.H.E)
    (hread : ∀ m, ∀ᵐ p : Forty ∂volume, x.F.wave m (u p) =ᵐ[volume] splitHigh x j v p m)
    (hjoint : ∀ m (a : Spins m),
      MemLp (fun y : Forty × Shell m => splitHigh x j v y.1 m y.2 a) 2 (volume.prod volume))
    (hzero : ∀ m, j^2 < m → ∀ᵐ p : Forty ∂volume, splitHigh x j v p m =ᵐ[volume] 0)
    (hmeas : AEStronglyMeasurable u volume) : Integrable u ∧ MemLp u 2 volume := by
  let q (m : ℕ) (p : Forty) := (sectorInner (x.F.wave m (u p)) (x.F.wave m (u p))).re
  let g (m : ℕ) (y : Forty × Shell m) := ∑ a, ‖splitHigh x j v y.1 m y.2 a‖ ^ 2
  have hInt (m : ℕ) : Integrable (q m) volume := by
    have hg : Integrable (g m) (volume.prod volume) :=
      integrable_finsetSum _ fun a _ => (hjoint m a).integrable_norm_pow (by decide)
    refine hg.integral_prod_left.congr ?_
    filter_upwards [hread m] with p hp
    change (∫ k : Shell m, g m (p,k)) = (sectorInner (x.F.wave m (u p)) (x.F.wave m (u p))).re
    rw [Boson.sectorInner_congr hp hp, sectorInner_diag_re]
  have hTail : ∀ᵐ p : Forty ∂volume, ∀ m, j^2 < m → q m p = 0 := by
    apply ae_all_iff.mpr
    intro m
    by_cases hm : j^2 < m
    · filter_upwards [hread m, hzero m hm] with p hp hz _
      exact diagonal_eq_zero (hp.trans hz)
    · exact ae_of_all _ fun _ h => (hm h).elim
  have hPartial : (fun p : Forty => ∑ m ∈ Finset.range (j^2 + 1), q m p) =ᵐ[volume]
      fun p => ‖u p‖ ^ 2 := by
    filter_upwards [hTail] with p hp
    rw [← (fock_sector_diagonal_hasSum x.F (u p)).tsum_eq]
    symm
    refine tsum_eq_sum (s := Finset.range (j^2 + 1)) fun m hm => hp m ?_
    simp only [Finset.mem_range, not_lt] at hm
    omega
  have hSq : Integrable (fun p => ‖u p‖ ^ 2) volume :=
    (integrable_finsetSum _ fun m _ => hInt m).congr hPartial
  have hLp : MemLp u 2 volume := (memLp_two_iff_integrable_sq_norm hmeas).mpr hSq
  have hOff : ∀ᵐ p : Forty ∂volume, ¬ highSupport c j p → u p = 0 := by
    filter_upwards [ae_all_iff.mpr hread] with p hp hbad
    have hz (m : ℕ) : (sectorInner (x.F.wave m (u p)) (x.F.wave m (u p))).re = 0 := by
      apply diagonal_eq_zero ((hp m).trans ?_)
      exact ae_of_all _ fun k => funext fun a => by simp [splitHigh, hbad]
    have hs : ‖u p‖ ^ 2 = 0 := by
      rw [← (fock_sector_diagonal_hasSum x.F (u p)).tsum_eq]
      simp only [hz, tsum_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
  obtain ⟨R, hR⟩ := highSupport_in_closedBall c j
  let D := Metric.closedBall (0 : Forty) R
  have hD : MeasurableSet D := measurableSet_closedBall
  have hVol : (volume : Measure Forty) D ≠ ⊤ :=
    ((isCompact_closedBall (0 : Forty) R).measure_lt_top (μ := volume)).ne
  have hCut := hLp.indicator hD.nullMeasurableSet
  have hOne := hCut.mono_exponent_of_measure_support_ne_top
    (fun _ hp => indicator_of_notMem hp _) hVol (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine ⟨(memLp_one_iff_integrable.mp hOne).congr ?_, hLp⟩
  filter_upwards [hOff] with p hp
  by_cases hmem : p ∈ D
  · exact indicator_of_mem hmem _
  · rw [indicator_of_notMem hmem, hp (fun hs => hmem (hR p hs))]

end QG.Scalar.Measurements.Laboratory
