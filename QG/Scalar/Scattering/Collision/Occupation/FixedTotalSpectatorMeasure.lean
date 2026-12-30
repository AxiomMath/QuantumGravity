import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorCoarea
import QG.Scalar.Scattering.Collision.Generators.OrdinaryWeightedFibre

/-! Kernel measures for the exact fixed-total collision blocks. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private instance occupationFibreMeasure_finite (n : ℕ) (P : Four) :
    IsFiniteMeasure (occupationFibreMeasure n P) := ⟨by
  by_cases h : P ∈ futureCone
  · rw [occupationFibreMeasure_univ_eq n h]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  · rw [← lintegral_one, lintegral_occupationFibreMeasure n P measurable_const,
      occupationFibreIntegral_eq_zero_outside n h]
    exact ENNReal.zero_lt_top⟩

/-- The full incoming and outgoing shells carry the same spectator momenta.
The active measures at the remaining total are independent at each step. -/
def fixedTotalSpectatorMeasure (a b : ℕ) : (n : ℕ) → Four → Measure (SpectatorShells a b n)
  | 0, P => (occupationFibreMeasure a P).prod (occupationFibreMeasure b P)
  | n+1, P => occupationLegMeasure.bind fun k =>
      (fixedTotalSpectatorMeasure a b n (P - nullVec k)).map (fun z => snocSharedSpectator a b n z k)

theorem lintegral_fixedTotalSpectatorMeasure (a b n : ℕ) (P : Four)
    {F : SpectatorShells a b n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂fixedTotalSpectatorMeasure a b n P) = fixedTotalSpectatorIntegral a b n P F := by
  induction n generalizing P with
  | zero => exact lintegral_prod F hF.aemeasurable
  | succ n ih =>
    let R (k : Space3) := P - nullVec k
    let S (k : Space3) (z : SpectatorShells a b n) := snocSharedSpectator a b n z k
    let K (k : Space3) := (fixedTotalSpectatorMeasure a b n (R k)).map (S k)
    have hR : Measurable R := by unfold R nullVec; fun_prop
    have hS (k : Space3) : Measurable (S k) :=
      (measurable_snocSharedSpectator a b n).comp (measurable_id.prodMk measurable_const)
    have hK : Measurable K := by
      refine Measure.measurable_of_measurable_coe K fun B hB => ?_
      let G : SpectatorShells a b (n+1) → ℝ≥0∞ := B.indicator 1
      have hG : Measurable G := measurable_one.indicator hB
      have hGS : Measurable (fun z : Space3 × SpectatorShells a b n => G (S z.1 z.2)) :=
        hG.comp ((measurable_snocSharedSpectator a b n).comp measurable_swap)
      have he : Measurable (fun k => fixedTotalSpectatorIntegral a b n (R k) (fun z => G (S k z))) :=
        measurable_fixedTotalSpectatorIntegral_param a b n hR hGS
      convert he using 1
      funext k
      calc
        K k B = ∫⁻ z, G z ∂K k := (lintegral_indicator_one hB).symm
        _ = ∫⁻ z, G (S k z) ∂fixedTotalSpectatorMeasure a b n (R k) := lintegral_map hG (hS k)
        _ = _ := ih _ (hG.comp (hS k))
    change (∫⁻ z, F z ∂occupationLegMeasure.bind K) = _
    rw [Measure.lintegral_bind hK.aemeasurable hF.aemeasurable]
    exact lintegral_congr fun k => (lintegral_map hF (hS k)).trans (ih _ (hF.comp (hS k)))

theorem measurable_fixedTotalSpectatorMeasure (a b n : ℕ) :
    Measurable (fixedTotalSpectatorMeasure a b n) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  let G : SpectatorShells a b n → ℝ≥0∞ := B.indicator 1
  have hG : Measurable G := measurable_one.indicator hB
  have h := measurable_fixedTotalSpectatorIntegral_param a b n measurable_id (hG.comp measurable_snd)
  convert h using 1
  funext P
  exact (lintegral_indicator_one hB).symm.trans (lintegral_fixedTotalSpectatorMeasure a b n P hG)

private theorem fixedTotalSpectatorIntegral_zero_of_totals (a b n : ℕ) (P : Four)
    {F : SpectatorShells a b n → ℝ≥0∞}
    (hF : ∀ z, total z.1 = P → total z.2 = P → F z = 0) :
    fixedTotalSpectatorIntegral a b n P F = 0 := by
  induction n generalizing P with
  | zero =>
    rw [fixedTotalSpectatorIntegral, ← lintegral_zero (μ := occupationFibreMeasure a P)]
    apply lintegral_congr_ae
    filter_upwards [ae_occupationFibreMeasure_total a P] with u hu
    rw [← lintegral_zero (μ := occupationFibreMeasure b P)]
    apply lintegral_congr_ae
    filter_upwards [ae_occupationFibreMeasure_total b P] with v hv
    exact hF (u,v) hu hv
  | succ n ih =>
    rw [fixedTotalSpectatorIntegral, ← lintegral_zero (μ := occupationLegMeasure)]
    refine lintegral_congr fun k => ih (P - nullVec k) ?_
    intro z hu hv
    exact hF _ (by change total (Fin.snoc z.1 k) = P; simp [hu])
      (by change total (Fin.snoc z.2 k) = P; simp [hv])

/-- The fixed-total conditioning holds on both full physical configurations,
including all spectators. -/
theorem ae_fixedTotalSpectatorMeasure_total (a b n : ℕ) (P : Four) :
    ∀ᵐ z ∂fixedTotalSpectatorMeasure a b n P, total z.1 = P ∧ total z.2 = P := by
  let B : Set (SpectatorShells a b n) := {z | total z.1 = P ∧ total z.2 = P}
  have ht (m : ℕ) : Measurable (total (n := m)) := by unfold total nullVec; fun_prop
  have hB : MeasurableSet B :=
    (measurableSet_eq_fun ((ht _).comp measurable_fst) measurable_const).inter
      (measurableSet_eq_fun ((ht _).comp measurable_snd) measurable_const)
  rw [ae_iff]
  change fixedTotalSpectatorMeasure a b n P Bᶜ = 0
  rw [← lintegral_indicator_one hB.compl,
    lintegral_fixedTotalSpectatorMeasure a b n P (measurable_one.indicator hB.compl)]
  exact fixedTotalSpectatorIntegral_zero_of_totals a b n P
    (fun z hu hv => indicator_of_notMem (show z ∉ Bᶜ from fun h => h ⟨hu, hv⟩) _)

end QG.Scalar.Scattering
