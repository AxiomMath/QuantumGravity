import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow
import QG.Scalar.Measurements.Stations.Waves.StationWaveSignedLists
import QG.Scalar.Measurements.Stations.Waves.StationWaveRadialPair
import QG.Scalar.Measurements.Stations.Waves.StationWavePolynomial
import QG.Scalar.Measurements.Stations.Waves.StationWavePolynomialRep
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Smooth finite-list inputs and their two real rectangular costs. -/

open MeasureTheory Set QG.ScalarModel.Null
open scoped Classical ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWardPolynomial {T h b : ℝ} (ht : 0 < T) (htb : T < b) (hh : h < b)
    {ψ : ℝ × ℝ → ℝ} (cut : StationWaveWindow 0 T h ψ)
    (S : Finset (ModeIndex × ℤ)) (x : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ))
    (hx : ∀ i, StationWaveAnnular (x i)) :
    ∃ w : ModeIndex → ℝ × ℝ → ℂ,
      (∀ j, ContDiff ℝ ∞ (w j) ∧ (∀ t, (t,(0:ℝ)) ∉ tsupport (w j)) ∧
        ∀ t, ⇑(stationWavePolynomial T (stationWaveFrequencies S j)
          (fun n => x (j,n)) t) =ᵐ[volume] fun r => w j (t,r)) ∧
      (∀ j, j ∉ S.image Prod.fst → w j = 0) ∧
      ∀ P ∈ ({Complex.re, Complex.im} : Set (ℂ → ℝ)),
        (∑ j ∈ S.image Prod.fst, ∫ t in (0:ℝ)..b, ∫ r in (0:ℝ)..b,
          (stationWaveLoad ψ (P ∘ w j) (t,r))^2) ≤ ∑ i ∈ S, ‖x i‖^2 := by
  classical
  let F (j : ModeIndex) := stationWavePolynomial T (stationWaveFrequencies S j) (fun n => x (j,n))
  have reps (j : ModeIndex) : ∃ w : ℝ × ℝ → ℂ,
      ContDiff ℝ ∞ w ∧ (∀ t, (t,(0:ℝ)) ∉ tsupport w) ∧
        (∀ t, ⇑(F j t) =ᵐ[volume] fun r => w (t,r)) ∧ (j ∉ S.image Prod.fst → w = 0) := by
    by_cases hj : j ∈ S.image Prod.fst
    · obtain ⟨w, hSmooth, hAxis, hRep⟩ :=
        stationWavePolynomialRep ht (stationWaveFrequencies S j) (fun n => x (j,n))
          (fun n => hx (j,n))
      exact ⟨w, hSmooth, hAxis, hRep, fun h => (h hj).elim⟩
    · have hEmpty : stationWaveFrequencies S j = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        simp only [stationWaveFrequencies, Finset.mem_image, Finset.mem_filter] at hn
        obtain ⟨i, ⟨hi, he⟩, _⟩ := hn
        exact hj (he ▸ Finset.mem_image_of_mem Prod.fst hi)
      refine ⟨0, contDiff_const, by simp, ?_, fun _ => rfl⟩
      intro t
      simp only [F, hEmpty, stationWavePolynomial, Finset.sum_empty]
      refine (Lp.coeFn_smul _ _).trans ?_
      exact ((Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).const_smul (Real.sqrt T)⁻¹).trans
        (ae_of_all _ fun r => by simp)
  choose w hw hAxis hRep hInactive using reps
  refine ⟨w, fun j => ⟨hw j, hAxis j, hRep j⟩, hInactive, ?_⟩
  have hFlat :
      (∑ j ∈ S.image Prod.fst, ∑ n ∈ stationWaveFrequencies S j, ‖x (j,n)‖^2) =
        ∑ i ∈ S, ‖x i‖^2 := by
    have hMap : ∀ i ∈ S, Prod.fst i ∈ S.image Prod.fst := fun i hi => Finset.mem_image_of_mem _ hi
    rw [← Finset.sum_fiberwise_of_maps_to hMap (fun i => ‖x i‖^2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hInj : Set.InjOn (Prod.snd : ModeIndex × ℤ → ℤ) ↑(S.filter fun i => i.1 = j) := by
      intro i hi k hk h
      exact Prod.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hk).2.symm) h
    rw [stationWaveFrequencies, Finset.sum_image hInj]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← (Finset.mem_filter.mp hi).2]
  intro P hP
  have hCases : P = Complex.re ∨ P = Complex.im := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hP
  have hP0 : P 0 = 0 := by rcases hCases with rfl | rfl <;> simp
  have hPDiff : ContDiff ℝ ∞ P := by
    rcases hCases with rfl | rfl
    · exact Complex.reCLM.contDiff
    · exact Complex.imCLM.contDiff
  rw [← hFlat]
  apply Finset.sum_le_sum
  intro j _
  let A := stationWaveLoad ψ (P ∘ w j)
  let G (t : ℝ) := ∫ r in (0:ℝ)..b, (A (t,r))^2
  have hA : Continuous A :=
    (cut.load (hPDiff.comp (hw j))
      (fun t h => hAxis j t (tsupport_comp_subset hP0 _ h))).1.continuous
  have hG : Continuous G := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t r => (A (t,r))^2) ?_ 0 b
    change Continuous (fun p : ℝ × ℝ => (A p)^2)
    exact hA.pow 2
  have hF : Continuous (F j) := by
    unfold F stationWavePolynomial
    exact continuous_const.smul (continuous_finsetSum _ fun n _ =>
      (((map_continuous (fourier n)).comp (AddCircle.continuous_mk' _)).smul continuous_const))
  have hRadial (t : ℝ) : G t ≤ ‖F j t‖^2 := by
    have hOff (r : ℝ) (hr : b ≤ r) : ψ (t,r) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => by
        obtain ⟨ht, _, hrim⟩ := cut.support (t,r) h
        dsimp at ht hrim
        linarith only [ht, hrim, hh, hr]
    have hZero : ⇑(0 : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] fun r : ℝ =>
        if 0 < r then ψ (t,r) • (((0:ℝ):ℂ) + Complex.I * ((0:ℝ):ℂ)) else 0 := by
      exact (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).trans (ae_of_all _ fun r => by simp)
    have hPair := stationWaveRadialPair (ht.trans htb) (fun _ => 0) (fun _ => 0)
      (fun r => ψ (t,r)) (fun r => cut.bound (t,r)) hOff (fun r => w j (t,r))
      (cut.smooth.continuous.comp (continuous_const.prodMk continuous_id))
      ((hw j).continuous.comp (continuous_const.prodMk continuous_id)) hZero (hRep j t)
    rcases hCases with rfl | rfl
    · exact hPair.2.1
    · exact hPair.2.2
  have hTail : (∫ t in T..b, G t) = 0 := by
    calc
      (∫ t in T..b, G t) = ∫ t in T..b, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht'
        have htT : T ≤ t := (show t ∈ Icc T b by simpa only [uIcc_of_le htb.le] using ht').1
        have hOff (r : ℝ) : ψ (t,r) = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => (cut.support (t,r) h).2.1.not_ge htT
        simp [G, A, stationWaveLoad, hOff]
      _ = 0 := by simp
  have hTime : (∫ t in (0:ℝ)..b, G t) = ∫ t in (0:ℝ)..T, G t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hG.intervalIntegrable 0 T) (hG.intervalIntegrable T b), hTail, add_zero]
  change (∫ t in (0:ℝ)..b, G t) ≤ _
  rw [hTime]
  calc
    (∫ t in (0:ℝ)..T, G t) ≤ ∫ t in (0:ℝ)..T, ‖F j t‖^2 :=
      intervalIntegral.integral_mono_on ht.le (hG.intervalIntegrable 0 T)
        ((hF.norm.pow 2).intervalIntegrable 0 T) (fun t _ => hRadial t)
    _ = ∑ n ∈ stationWaveFrequencies S j, ‖x (j,n)‖^2 := by
      simpa only [sub_zero, F] using
        stationWavePolynomial_norm ht (stationWaveFrequencies S j) (fun n => x (j,n))

end QG.Scalar.Measurements.Stations
