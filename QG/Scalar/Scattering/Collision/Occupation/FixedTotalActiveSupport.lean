import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorSchur
import QG.Scalar.Scattering.PairComparison.PairBandSupport

/-! Almost-everywhere active support passes through every shared spectator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Canonical.ActiveBands

open private occupationFibreMeasure_finite from QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorMeasure
open private measurable_pairFraction ae_pairFraction_pos from QG.Scalar.Scattering.PairComparison.PairBandSupport

/-- A measurable support property on the two active shells that holds in
every positive timelike fibre also holds after any number of shared removals. -/
theorem ae_fixedTotalSpectatorMeasure_of_active (a b n : ℕ) (P : Four)
    {B : Set (Shell (2+a) × Shell (2+b))} (hB : MeasurableSet B)
    (h : ∀ Q ∈ futureCone,
      ∀ᵐ z ∂(occupationFibreMeasure a Q).prod (occupationFibreMeasure b Q), z ∈ B) :
    ∀ᵐ z ∂fixedTotalSpectatorMeasure a b n P,
      (spectatorActiveShell a n z.1, spectatorActiveShell b n z.2) ∈ B := by
  let cut (n : ℕ) (z : SpectatorShells a b n) :=
    (spectatorActiveShell a n z.1, spectatorActiveShell b n z.2)
  have mcut (n : ℕ) : Measurable (cut n) :=
    ((measurable_spectatorActiveShell a n).comp measurable_fst).prodMk
      ((measurable_spectatorActiveShell b n).comp measurable_snd)
  let F := Bᶜ.indicator (1 : Shell (2+a) × Shell (2+b) → ℝ≥0∞)
  have hF : Measurable F := measurable_one.indicator hB.compl
  have hz (k : ℕ) (Q : Four) : fixedTotalSpectatorIntegral a b k Q (F ∘ cut k) = 0 := by
    induction k generalizing Q with
    | zero =>
      have he : F ∘ cut 0 = F := rfl
      rw [he, ← lintegral_fixedTotalSpectatorMeasure a b 0 Q hF]
      by_cases hQ : Q ∈ futureCone
      · have ha := h Q hQ
        change (∫⁻ z, F z ∂(occupationFibreMeasure a Q).prod (occupationFibreMeasure b Q)) = 0
        rw [← lintegral_zero]
        apply lintegral_congr_ae
        filter_upwards [ha] with z hz
        exact indicator_of_notMem (show z ∉ Bᶜ from fun hn => hn hz) _
      · let := occupationFibreMeasure_finite a Q
        let := occupationFibreMeasure_finite b Q
        change (∫⁻ z, F z ∂(occupationFibreMeasure a Q).prod (occupationFibreMeasure b Q)) = 0
        rw [lintegral_prod _ hF.aemeasurable]
        let g (p : Shell (2+a)) := ∫⁻ q, F (p,q) ∂occupationFibreMeasure b Q
        have hg : Measurable g := hF.lintegral_prod_right'
        exact (lintegral_occupationFibreMeasure a Q hg).trans
          (occupationFibreIntegral_eq_zero_outside a hQ g)
    | succ k ih =>
      rw [fixedTotalSpectatorIntegral, ← lintegral_zero (μ := occupationLegMeasure)]
      apply lintegral_congr
      intro p
      have he : (fun z => (F ∘ cut (k+1)) (snocSharedSpectator a b k z p)) = F ∘ cut k := by
        funext z
        simp only [Function.comp_apply, cut, snocSharedSpectator, spectatorActiveShell_snoc]
      rw [he, ih]
  rw [ae_iff]
  have hm : MeasurableSet ((cut n) ⁻¹' Bᶜ) := hB.compl.preimage (mcut n)
  change fixedTotalSpectatorMeasure a b n P ((cut n) ⁻¹' Bᶜ) = 0
  rw [← lintegral_indicator_one hm]
  have he : ((cut n) ⁻¹' Bᶜ).indicator (1 : SpectatorShells a b n → ℝ≥0∞) = F ∘ cut n := by
    funext z
    rfl
  rw [he, lintegral_fixedTotalSpectatorMeasure a b n P (hF.comp (mcut n)), hz]

/-- The remaining active total is future timelike for almost every
configuration of the exact conserving measure. -/
theorem ae_fixedTotalSpectatorMeasure_active_future (a b n : ℕ) (P : Four) :
    ∀ᵐ z ∂fixedTotalSpectatorMeasure a b n P,
      total (spectatorActiveShell a n z.1) ∈ futureCone := by
  let B : Set (Shell (2+a) × Shell (2+b)) := {z | total z.1 ∈ futureCone}
  have m : Measurable (fun z : Shell (2+a) × Shell (2+b) => total z.1) := by
    unfold total nullVec
    fun_prop
  have hm : MeasurableSet B := isOpen_futureCone.measurableSet.preimage m
  apply ae_fixedTotalSpectatorMeasure_of_active a b n P hm
  intro Q hQ
  let := occupationFibreMeasure_finite a Q
  let := occupationFibreMeasure_finite b Q
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards [ae_occupationFibreMeasure_total a Q] with p hp
  exact Eventually.of_forall fun q => show total p ∈ futureCone from hp.symm ▸ hQ

/-- The active two-body chart avoids the forward and backward pair poles
almost everywhere at every spectator count. -/
theorem ae_fixedTotalSpectatorMeasure_pair_offPoles (n : ℕ) (P : Four) :
    ∀ᵐ z ∂fixedTotalSpectatorMeasure 0 0 n P,
      OffPairPoles 2 2 (spectatorActiveShell 0 n z.1) (spectatorActiveShell 0 n z.2) := by
  let B : Set (Shell 2 × Shell 2) := {z | ∀ i j, 0 < pairDistance z.1 z.2 i j}
  have hm : MeasurableSet B := by
    change MeasurableSet {z : Shell 2 × Shell 2 | ∀ i j, 0 < pairDistance z.1 z.2 i j}
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    have hdist : Measurable (fun z : Shell 2 × Shell 2 => pairDistance z.1 z.2 i j) :=
      measurable_const.sub ((measurable_pairCos i j).pow_const 2)
    exact measurableSet_lt measurable_const hdist
  apply ae_fixedTotalSpectatorMeasure_of_active 0 0 n P hm
  intro Q hQ
  have hq : Measurable (boostedRestPair Q) := measurable_boostedRestPair.of_uncurry_left
  have hangle : ∀ᵐ z : Angle × Angle ∂phaseTwo.prod phaseTwo, 0 < pairFraction z.1 z.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_pairFraction)).mpr
      (Eventually.of_forall ae_pairFraction_pos)
  rw [occupationFibreMeasure, ite_eq_left hQ, Measure.map_prod_map _ _ hq hq]
  apply (ae_map_iff (hq.prodMap hq).aemeasurable hm).mpr
  filter_upwards [hangle] with z hz
  intro i j
  change 0 < pairDistance (boostedRestPair Q z.1) (boostedRestPair Q z.2) i j
  rw [pairDistance_boostedRestPair Q hQ]
  positivity

end QG.Scalar.Scattering
