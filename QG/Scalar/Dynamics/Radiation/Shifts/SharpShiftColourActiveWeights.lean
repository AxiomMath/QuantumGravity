import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpPrefix

/-! Uniform overlap of annular half-counts, normalized by active energy. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private impulseActiveObservable impulseActiveWeight from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
open private wickVertexDyadic_overlapSymbol_sq_le from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicOverlapNorm
open private wickVertexDyadic_energyReturn_scalar wickVertexDyadic_energyReturnSymbol_borel
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyNormalization

variable {H : Hilbert}

def colourActiveWeight (S : Sectors H) (ħ r ℓ : ℝ) {V : Set Space3} (hV : MeasurableSet V) : Op H :=
  ((wickVertexDyadic_countAndCharge r ℓ (impulseActiveObservable ħ hV)).spectral S).bounded
    (wickVertexDyadic_overlapSymbol ((ħ/(24*r*ℓ))/ℓ))

private theorem colour_annulus_activeEnergy_sum (d : ℕ) (ℓ : ℕ → ℝ) (hℓ : ∀ n, 0 < ℓ n)
    (ħ : ℝ) (hħ : 0 ≤ ħ) (s : Finset ℕ) {V : Set Space3} (hV : MeasurableSet V)
    (hAnn : ∀ n ∈ s, wickVertexDyadic_annulus ((2 : ℝ)^(d+n)) (ℓ n) ⊆ V)
    (m : ℕ) (k : Shell m) :
    ∑ n ∈ s, (ħ / (24*(2 : ℝ)^(d+n)*ℓ n)) *
      (relativeEntry_countBandNumber (wickVertexDyadic_annulus ((2 : ℝ)^(d+n)) (ℓ n))
        (wickVertexDyadic_annulus_measurable _ _)).value m k / ℓ n ≤
      288 * (impulseActiveObservable ħ hV).value m k := by
  let r (n : ℕ) := (2 : ℝ)^(d+n)
  change (∑ n ∈ s, (ħ / (24*r n*ℓ n)) *
    (∑ i : Fin m, if k i ∈ wickVertexDyadic_annulus (r n) (ℓ n) then (1 : ℝ) else 0) / ℓ n) ≤
    288 * ∑ i : Fin m, impulseActiveWeight ħ V (k i)
  simp only [Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ∑ n ∈ s, impulseActiveWeight ħ V (k i) *
      (if k i ∈ wickVertexDyadic_annulus (r n) (ℓ n) then 1 / ℓ n else 0) := by
      apply Finset.sum_le_sum
      intro n hn
      by_cases hi : k i ∈ wickVertexDyadic_annulus (r n) (ℓ n)
      · have hb : 1 / (24*r n*ℓ n) ≤ ‖k i‖ := hi.1
        have hLeg : ħ / (24*r n*ℓ n) ≤ ħ * ‖k i‖ := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hb hħ
        simp only [ite_eq_left hi, mul_one, impulseActiveWeight, indicator_of_mem (hAnn n hn hi)]
        simpa only [mul_one_div] using
          mul_le_mul_of_nonneg_right hLeg (one_div_nonneg.mpr (hℓ n).le)
      · simp [hi]
    _ ≤ 288 * impulseActiveWeight ħ V (k i) := by
      have hpos : 0 ≤ impulseActiveWeight ħ V (k i) :=
        indicator_nonneg (fun p _ => mul_nonneg hħ (norm_nonneg p)) _
      rw [← Finset.mul_sum, mul_comm (288 : ℝ)]
      exact mul_le_mul_of_nonneg_left (wickVertexDyadic_annulus_overlap d ℓ hℓ s (k i)) hpos

theorem colour_activeWeight_bessel (S : Sectors H) (d : ℕ) (ℓ : ℕ → ℝ) (hℓ : ∀ n, 0 < ℓ n)
    (ħ : ℝ) (hħ : 0 ≤ ħ) (s : Finset ℕ) {V : Set Space3} (hV : MeasurableSet V)
    (hAnn : ∀ n ∈ s, wickVertexDyadic_annulus ((2 : ℝ)^(d+n)) (ℓ n) ⊆ V) (u : H.E) :
    ∑ n ∈ s, ‖colourActiveWeight S ħ ((2 : ℝ)^(d+n)) (ℓ n) hV u‖^2 ≤ 288 * ‖u‖^2 := by
  let r (n : ℕ) := (2 : ℝ)^(d+n)
  let E := impulseActiveObservable ħ hV
  apply wickVertexDyadic_fockBessel S s (fun n => wickVertexDyadic_countAndCharge (r n) (ℓ n) E)
    (fun _ => wickVertexDyadic_overlapSymbol_borel _) _ u
  intro m k
  let N (n : ℕ) := relativeEntry_countBandNumber (wickVertexDyadic_annulus (r n) (ℓ n))
    (wickVertexDyadic_annulus_measurable _ _)
  let B (n : ℕ) := (ħ / (24*r n*ℓ n)) * (N n).value m k / ℓ n
  have hE : 0 ≤ E.value m k := by
    change 0 ≤ ∑ i : Fin m, impulseActiveWeight ħ V (k i)
    exact Finset.sum_nonneg fun i _ =>
      indicator_nonneg (fun p _ => mul_nonneg hħ (norm_nonneg p)) _
  have hB (n : ℕ) : 0 ≤ B n := by
    have hN : 0 ≤ (N n).value m k := by
      simp only [N, relativeEntry_countBandNumber]
      exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
    have hr : 0 < r n := by dsimp [r]; positivity
    have hDen : 0 ≤ 24*r n*ℓ n := by positivity [(hℓ n)]
    exact div_nonneg (mul_nonneg (div_nonneg hħ hDen) hN) (hℓ n).le
  calc
    _ ≤ ∑ n ∈ s, B n / E.value m k := by
      apply Finset.sum_le_sum
      intro n _
      have heq : (ħ / (24*r n*ℓ n) / ℓ n) * (N n).value m k = B n := by
        dsimp only [B]
        rw [div_mul_eq_mul_div]
      exact wickVertexDyadic_overlapSymbol_sq_le _ _ (by
        change 0 ≤ ((ħ / (24*r n*ℓ n) / ℓ n) * (N n).value m k) / E.value m k
        rw [heq]
        exact div_nonneg (hB n) hE) |>.trans_eq (by
          change ((ħ / (24*r n*ℓ n) / ℓ n) * (N n).value m k) / E.value m k = _
          rw [heq])
    _ ≤ 288 := by
      rw [← Finset.sum_div]
      rcases hE.eq_or_lt with h | h
      · rw [← h, div_zero]
        norm_num
      · exact (div_le_iff₀ h).mpr (colour_annulus_activeEnergy_sum d ℓ hℓ ħ hħ s hV hAnn m k)

private theorem colour_activeEnergy_le_total {ħ : ℝ} (hħ : 0 ≤ ħ)
    {V : Set Space3} (hV : MeasurableSet V) (m : ℕ) (k : Shell m) :
    (impulseActiveObservable ħ hV).value m k ≤ (freeTotal ħ k).1 := by
  rw [freeTotal_time]
  change (∑ i : Fin m, impulseActiveWeight ħ V (k i)) ≤ _
  apply Finset.sum_le_sum
  intro i _
  change impulseActiveWeight ħ V (k i) ≤ ħ * ‖k i‖
  by_cases hi : k i ∈ V
  · simp [impulseActiveWeight, hi]
  · simpa [impulseActiveWeight, hi] using mul_nonneg hħ (norm_nonneg (k i))

private theorem colour_annulus_count_le_active {ħ r ℓ : ℝ} (hħ : 0 ≤ ħ) {V : Set Space3}
    (hV : MeasurableSet V) (hAnn : wickVertexDyadic_annulus r ℓ ⊆ V)
    (m : ℕ) (k : Shell m) :
    (ħ/(24*r*ℓ)) * (relativeEntry_countBandNumber (wickVertexDyadic_annulus r ℓ)
      (wickVertexDyadic_annulus_measurable _ _)).value m k ≤
      (impulseActiveObservable ħ hV).value m k := by
  change (ħ/(24*r*ℓ)) *
    (∑ i : Fin m, if k i ∈ wickVertexDyadic_annulus r ℓ then (1 : ℝ) else 0) ≤
      ∑ i : Fin m, impulseActiveWeight ħ V (k i)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : k i ∈ wickVertexDyadic_annulus r ℓ
  · have hb : 1/(24*r*ℓ) ≤ ‖k i‖ := hi.1
    simp only [ite_eq_left hi, mul_one, impulseActiveWeight, indicator_of_mem (hAnn hi)]
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hb hħ
  · simp only [ite_eq_right hi, mul_zero]
    exact indicator_nonneg (fun p _ => mul_nonneg hħ (norm_nonneg p)) _

open private wickVertexDyadic_energyReturnSymbol from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyNormalization

/-- The literal count clip keeps total energy. Its half-energy factor is
the active energy when the annular modes are contained in the chosen band. -/
theorem colour_activeWeight_factor (S : Sectors H) {ħ r ℓ D : ℝ}
    (hħ : 0 < ħ) (hr : 0 < r) (hℓ : 1 ≤ ℓ) {V : Set Space3} (hV : MeasurableSet V)
    (hAnn : wickVertexDyadic_annulus r ℓ ⊆ V) (u : H.E) :
    let E := impulseActiveEnergy S ħ hV
    let Q := (S.fock ħ).energy.P (Iic D)
    let e := ħ/(24*r*ℓ)
    wickVertexDyadic_clippedCountWeight S ħ r ℓ D u =
      (Real.sqrt (ℓ/e) : ℂ) • colourActiveWeight S ħ r ℓ hV
        (Q (E.bounded (closingColourHalfEnergySymbol D) u)) := by
  intro E Q e
  let ann := wickVertexDyadic_annulus r ℓ
  let A := relativeEntry_countBandNumber ann (wickVertexDyadic_annulus_measurable _ _)
  let L := impulseActiveObservable ħ hV
  let C := wickVertexDyadic_countAndCharge r ℓ L
  let F := E.bounded (closingColourHalfEnergySymbol D)
  let g := wickVertexDyadic_overlapSymbol (e/ℓ)
  let f := wickVertexDyadic_annularWeightSymbol (D/e)
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have he : 0 < e := by dsimp only [e]; positivity
  have hComm := wickVertexDyadic_energyShell_commute S ħ L
    (closingColourHalfEnergySymbol_borel D) (indBB (measurableSet_Iic (a := D))) u
  rw [boundedInd _ measurableSet_Iic] at hComm
  have hComm' : F (Q u) = Q (F u) := hComm
  rw [← hComm']
  change (A.spectral S).bounded f (Q u) =
    (Real.sqrt (ℓ/e) : ℂ) • (C.spectral S).bounded g (F (Q u))
  apply S.ext
  intro m
  have hQ := (ShellObservable.charge ħ).spectral_event S (Prod.fst ⁻¹' Iic D)
    (measurable_fst measurableSet_Iic) m u
  filter_upwards [A.spectral_bounded S (wickVertexDyadic_annularWeightSymbol_borel _) m (Q u),
    C.spectral_bounded S (wickVertexDyadic_overlapSymbol_borel (e/ℓ)) m (F (Q u)),
    L.spectral_bounded S (closingColourHalfEnergySymbol_borel D) m (Q u),
    S.wave_smul m (Real.sqrt (ℓ/e) : ℂ) ((C.spectral S).bounded g (F (Q u))), hQ]
    with k hA hC hF hS hk
  change S.wave m (Q u) k = (if (freeTotal ħ k).1 ≤ D then S.wave m u k else 0) at hk
  change S.wave m ((C.spectral S).bounded g (F (Q u))) k =
    g (C.value m k) • S.wave m (F (Q u)) k at hC
  change S.wave m (F (Q u)) k = closingColourHalfEnergySymbol D (L.value m k) •
    S.wave m (Q u) k at hF
  rw [hA, hS, Pi.smul_apply, hC, hF, smul_smul, smul_smul]
  by_cases hD : (freeTotal ħ k).1 ≤ D
  · have hCount : 0 ≤ A.value m k := by
      simp only [A, relativeEntry_countBandNumber]
      exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
    have hEq := wickVertexDyadic_energyReturn_scalar he hℓ hCount
      (colour_annulus_count_le_active hħ.le hV hAnn m k)
      ((colour_activeEnergy_le_total hħ.le hV m k).trans hD)
    change f (A.value m k) = wickVertexDyadic_energyReturnSymbol e ℓ D (L.value m k) *
      g (C.value m k) at hEq
    have hFactor : wickVertexDyadic_energyReturnSymbol e ℓ D (L.value m k) =
        (Real.sqrt (ℓ/e) : ℂ) * closingColourHalfEnergySymbol D (L.value m k) := by
      simp only [wickVertexDyadic_energyReturnSymbol, closingColourHalfEnergySymbol,
        Real.sqrt_mul (div_nonneg hℓ₀.le he.le), Complex.ofReal_mul]
    change f (A.value m k) • S.wave m (Q u) k = _
    rw [hEq, hFactor]
    congr 1
    ring
  · simp [hk, hD]

end QG.Scalar.Dynamics.Radiation
