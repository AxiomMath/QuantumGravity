import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkGapChart
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkContinuity
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedRows

/-! Almost-everywhere regularity of the original mark on the conserving
measure, including every choice of marked slot and spectator occupation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private markMeasurable_null markMeasurable_total markMeasurable_rest
  markMeasurable_direction markMeasurable_mass markMeasurable_boost
  from QG.Scalar.Scattering.SoftLimits.Packets.MarkMeasurable
open private occupationFibreMeasure_finite from QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorMeasure

private def originalMarkGap (P : Four) (n k : Space3) (i : Fin 2) : ℝ :=
  let v := boostTo P (nullVec (opposite (invariantMass P) n i))
  v.1 - ⟪v.2, unitDirection k⟫_ℝ

/-- The domain on which both original-mark soft sums have continuous entries. -/
def originalMarkRegular (a : Fin 3) (z : Shell 2 × Shell 3) : Prop :=
  let P := total z.1
  let k := z.2 a
  let B := rest P (P - nullVec k)
  let n := unitDirection (rest P (nullVec (z.1 0))).2
  let n' := unitDirection (rest B (rest P (nullVec (z.2 (a+1))))).2
  P ∈ futureCone ∧ P - nullVec k ∈ futureCone ∧
    z.1 0 ≠ 0 ∧ k ≠ 0 ∧ z.2 (a+1) ≠ 0 ∧
    (∀ i, originalMarkGap P n k i ≠ 0) ∧
    (∀ i, originalMarkGap P n' k i ≠ 0)

private theorem measurable_originalMarkGap {X : Type} [MeasurableSpace X]
    {P : X → Four} {n k : X → Space3} (hP : Measurable P) (hn : Measurable n)
    (hk : Measurable k) (i : Fin 2) :
    Measurable (fun x => originalMarkGap (P x) (n x) (k x) i) := by
  have hm := markMeasurable_mass hP
  have ho : Measurable (fun x => opposite (invariantMass (P x)) (n x) i) := by
    fin_cases i
    · exact (hm.div_const 2).smul hn
    · exact (hm.neg.div_const 2).smul hn
  have hv := markMeasurable_boost hP (markMeasurable_null ho)
  exact hv.fst.sub (hv.snd.inner (markMeasurable_direction hk))

private theorem measurableSet_ne_fun' {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableEq Y] {f g : X → Y} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | f x ≠ g x} :=
  (measurableSet_eq_fun hf hg).compl

theorem measurableSet_originalMarkRegular (a : Fin 3) :
    MeasurableSet {z | originalMarkRegular a z} := by
  let P (z : Shell 2 × Shell 3) := total z.1
  let k (z : Shell 2 × Shell 3) := z.2 a
  let B (z : Shell 2 × Shell 3) := rest (P z) (P z - nullVec (k z))
  have hP : Measurable P := markMeasurable_total measurable_fst
  have hk : Measurable k := (measurable_pi_apply a).comp measurable_snd
  have hp : Measurable (fun z : Shell 2 × Shell 3 => z.1 0) :=
    (measurable_pi_apply 0).comp measurable_fst
  have hq : Measurable (fun z : Shell 2 × Shell 3 => z.2 (a+1)) :=
    (measurable_pi_apply (a+1)).comp measurable_snd
  have hH : Measurable (fun z => P z - nullVec (k z)) := hP.sub (markMeasurable_null hk)
  have hB : Measurable B := markMeasurable_rest hP hH
  have hn := markMeasurable_direction (markMeasurable_rest hP (markMeasurable_null hp)).snd
  have hn' := markMeasurable_direction
    (markMeasurable_rest hB (markMeasurable_rest hP (markMeasurable_null hq))).snd
  have hfuture : MeasurableSet futureCone := measurableSet_lt measurable_snd.norm measurable_fst
  have hgap {n : Shell 2 × Shell 3 → Space3} (h : Measurable n) :
      MeasurableSet {z | ∀ i, originalMarkGap (P z) (n z) (k z) i ≠ 0} := by
    rw [show {z | ∀ i, originalMarkGap (P z) (n z) (k z) i ≠ 0} =
        ⋂ i : Fin 2, {z | originalMarkGap (P z) (n z) (k z) i ≠ 0} by
      ext z; simp only [mem_iInter, mem_ofPred_eq]]
    exact MeasurableSet.iInter fun i =>
      measurableSet_ne_fun' (measurable_originalMarkGap hP h hk i) measurable_const
  exact (hfuture.preimage hP).inter ((hfuture.preimage hH).inter
    ((measurableSet_ne_fun' hp measurable_const).inter
    ((measurableSet_ne_fun' hk measurable_const).inter
    ((measurableSet_ne_fun' hq measurable_const).inter
    ((hgap hn).inter (hgap hn'))))))

private theorem zeroLeg_not_future (p : Shell 2) (h : p 0 = 0) : total p ∉ futureCone := by
  rw [show total p = nullVec (p 1) from by simp [total, Fin.sum_univ_two, h, nullVec]]
  exact lt_irrefl ‖p 1‖

private theorem originalMarkRegular_perm (a : Fin 3) (p : Shell 2) (q : Shell 3) :
    originalMarkRegular 2 (p, q ∘ markedOutputPermutation a) ↔ originalMarkRegular a (p,q) := by
  simp only [originalMarkRegular, Function.comp_apply, markedOutputPermutation_two,
    show (2 : Fin 3) + 1 = 0 by decide, markedOutputPermutation_zero]

private theorem originalMarkRegular_zeroIntegral_last (P : Four) :
    fixedTotalSpectatorIntegral 0 1 0 P ({z | originalMarkRegular 2 z}ᶜ.indicator 1) = 0 := by
  let F : Shell 2 × Shell 3 → ℝ≥0∞ := {z | originalMarkRegular 2 z}ᶜ.indicator 1
  have hF : Measurable F := measurable_one.indicator (measurableSet_originalMarkRegular 2).compl
  by_cases hP : P ∈ futureCone
  · let : IsFiniteMeasure (occupationFibreMeasure 0 P) := occupationFibreMeasure_finite 0 P
    let : IsFiniteMeasure (occupationFibreMeasure 1 P) := occupationFibreMeasure_finite 1 P
    change (∫⁻ p, ∫⁻ q, F (p,q) ∂occupationFibreMeasure 1 P
      ∂occupationFibreMeasure 0 P) = 0
    rw [lintegral_lintegral_swap (f := fun p q => F (p,q)) hF.aemeasurable]
    let G (q : Shell 3) := ∫⁻ p, F (p,q) ∂occupationFibreMeasure 0 P
    have hG : Measurable G := (hF.comp measurable_swap).lintegral_prod_right'
    change (∫⁻ q, G q ∂occupationFibreMeasure 1 P) = 0
    rw [lintegral_occupationFibreMeasure_one P hG,
      ← lintegral_zero (μ := volume.restrict (threeBodySoftDomain P))]
    apply lintegral_congr_ae
    have hkne : ∀ᵐ k : Space3 ∂volume.restrict (threeBodySoftDomain P), k ≠ 0 :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [ae_restrict_mem (measurableSet_threeBodySoftDomain P), hkne] with k hk hk₀
    rw [← lintegral_zero (μ := phaseTwo)]
    apply lintegral_congr_ae
    filter_upwards [ae_originalMark_outgoingGaps hP hk₀ hk] with v hv
    suffices G (markedTripleAtTotal P k v) = 0 by rw [this, mul_zero]
    have hpair : Measurable (boostedRestPair P) :=
      (show Measurable (Function.uncurry boostedRestPair) from measurable_boostedRestPair).of_uncurry_left
    let H (p : Shell 2) := F (p, markedTripleAtTotal P k v)
    have hH : Measurable H := hF.comp (measurable_prodMk_right (y := markedTripleAtTotal P k v))
    change (∫⁻ p, H p ∂occupationFibreMeasure 0 P) = 0
    rw [occupationFibreMeasure, ite_eq_left hP, lintegral_map hH hpair,
      ← lintegral_zero (μ := phaseTwo)]
    apply lintegral_congr_ae
    filter_upwards [ae_originalMark_incomingGaps hP hk₀] with u hu
    apply indicator_of_notMem
    simp only [mem_compl_iff, mem_ofPred_eq, not_not]
    have hu₀ := total_boostedRestPair P hP u
    have hv₀ : total (boostedRestPair (P - nullVec k) v) ∈ futureCone := by
      rw [total_boostedRestPair _ hk]
      exact hk
    have hq₂ : markedTripleAtTotal P k v 2 = k := rfl
    have hq₀ : markedTripleAtTotal P k v ((2 : Fin 3)+1) =
        boostedRestPair (P - nullVec k) v 0 := rfl
    simpa only [originalMarkRegular, hu₀, hq₂, hq₀] using
      (show P ∈ futureCone ∧ P - nullVec k ∈ futureCone ∧
        boostedRestPair P u 0 ≠ 0 ∧ k ≠ 0 ∧ boostedRestPair (P - nullVec k) v 0 ≠ 0 ∧
        (∀ i, originalMarkGap P (unitDirection (rest P (nullVec (boostedRestPair P u 0))).2) k i ≠ 0) ∧
        (∀ i, originalMarkGap P (unitDirection (rest (rest P (P - nullVec k))
          (rest P (nullVec (boostedRestPair (P - nullVec k) v 0)))).2) k i ≠ 0) from
        ⟨hP, hk, fun he => zeroLeg_not_future _ he (hu₀.symm ▸ hP), hk₀,
          fun he => zeroLeg_not_future _ he hv₀, hu, hv⟩)
  · simp [fixedTotalSpectatorIntegral, occupationFibreMeasure, hP]

private theorem originalMarkRegular_zeroIntegral_base (a : Fin 3) (P : Four) :
    fixedTotalSpectatorIntegral 0 1 0 P ({z | originalMarkRegular a z}ᶜ.indicator 1) = 0 := by
  by_cases hP : P ∈ futureCone
  · rw [← originalMarkRegular_zeroIntegral_last P]
    apply lintegral_congr
    intro p
    let F : Shell 3 → ℝ≥0∞ := {q | originalMarkRegular 2 (p,q)}ᶜ.indicator 1
    have hF : Measurable F := measurable_one.indicator
      (((measurableSet_originalMarkRegular 2).preimage (measurable_prodMk_left (x := p))).compl)
    change _ = ∫⁻ q, F q ∂occupationFibreMeasure 1 P
    rw [← lintegral_occupationFibreMeasure_comp_perm (n := 1) hP (markedOutputPermutation a) hF]
    apply lintegral_congr
    intro q
    simp only [F, indicator, Pi.one_apply]
    congr 1
    · exact propext ((originalMarkRegular_perm a p q).not.symm)
  · simp [fixedTotalSpectatorIntegral, occupationFibreMeasure, hP]

theorem ae_fixedTotalSpectatorMeasure_originalMarkRegular (a : Fin 3) (n : ℕ) (P : Four) :
    ∀ᵐ z ∂fixedTotalSpectatorMeasure 0 1 n P,
      originalMarkRegular a (spectatorActiveShell 0 n z.1, spectatorActiveShell 1 n z.2) := by
  let B (n : ℕ) : Set (SpectatorShells 0 1 n) :=
    {z | originalMarkRegular a (spectatorActiveShell 0 n z.1, spectatorActiveShell 1 n z.2)}
  have hB (n : ℕ) : MeasurableSet (B n) := (measurableSet_originalMarkRegular a).preimage
    (((measurable_spectatorActiveShell 0 n).comp measurable_fst).prodMk
      ((measurable_spectatorActiveShell 1 n).comp measurable_snd))
  have hzero (n : ℕ) (P : Four) :
      fixedTotalSpectatorIntegral 0 1 n P ((B n)ᶜ.indicator 1) = 0 := by
    induction n generalizing P with
    | zero => exact originalMarkRegular_zeroIntegral_base a P
    | succ n ih =>
      have he (k : Space3) (z : SpectatorShells 0 1 n) :
          ((B (n+1))ᶜ.indicator (1 : SpectatorShells 0 1 (n+1) → ℝ≥0∞))
              (snocSharedSpectator 0 1 n z k) = (B n)ᶜ.indicator 1 z := by
        have hiff : snocSharedSpectator 0 1 n z k ∈ B (n+1) ↔ z ∈ B n := by
          simp only [B, mem_ofPred_eq, snocSharedSpectator, spectatorActiveShell_snoc]
        by_cases hz : z ∈ B n
        · simp [indicator_of_notMem, show snocSharedSpectator 0 1 n z k ∉ (B (n+1))ᶜ from
            fun h => h (hiff.mpr hz), show z ∉ (B n)ᶜ from fun h => h hz]
        · rw [indicator_of_mem (show snocSharedSpectator 0 1 n z k ∈ (B (n+1))ᶜ from
            fun h => hz (hiff.mp h)), indicator_of_mem hz]
          rfl
      simp only [fixedTotalSpectatorIntegral, he, ih, lintegral_zero]
  rw [ae_iff]
  change fixedTotalSpectatorMeasure 0 1 n P (B n)ᶜ = 0
  rw [← lintegral_indicator_one (hB n).compl,
    lintegral_fixedTotalSpectatorMeasure 0 1 n P (measurable_one.indicator (hB n).compl), hzero]

end QG.Scalar.Scattering
