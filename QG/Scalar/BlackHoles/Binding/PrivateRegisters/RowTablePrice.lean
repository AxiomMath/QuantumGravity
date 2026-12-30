import QG.Scalar.BlackHoles.Binding.PrivateRegisters.MarkerRows

/-! The canonical price filter is multiplication by a measurable function of
all labelled momenta, on every section at the specified fourth-power scale. -/

noncomputable section
open MeasureTheory
open scoped Classical BigOperators
open QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges (scale)
open QG.Scalar.Binding.MarkerRows (marker_not_residual residualFrequencies sectionWave_witness)

namespace QG.Scalar.Binding.RowTablePrice

variable {radius : Radius} (p : Body.Calibration radius) (c : Constants)

/-- The price on the full tuple. Hardness is read from the presence of a hard leg. -/
def tablePrice (m : ℕ) {n : ℕ} (w : Shell n) : ℝ :=
  Body.price p c (scale m) (decide (0 < Body.num c w (Body.hardBand (scale m)))) w

private theorem num_eq_sum {n : ℕ} (w : Shell n) (I : Set ℝ) :
    Body.num c w I = ∑ i, if frequency c (w i) ∈ I then (1 : ℕ) else 0 := by
  unfold Body.num
  simpa only [Nat.cast_id] using
    (Finset.sum_boole (R := ℕ) (fun i => frequency c (w i) ∈ I) Finset.univ).symm

private theorem sum_without_markers {n : ℕ} {A : Type} [AddCommMonoid A]
    (τ : Equiv.Perm (Fin (n + 3))) (f : Fin (n + 3) → A)
    (h : ∀ i : Fin 3, f (τ (Fin.natAdd n i)) = 0) :
    (∑ i, f i) = ∑ i : Fin n, f (τ (Fin.castAdd 3 i)) := by
  rw [← Equiv.sum_comp τ f, Fin.sum_univ_add (fun i => f (τ i))]
  simp only [h, Finset.sum_const_zero, add_zero]

/-- On every admissible permutation with nonzero marker factors, the full
price equals the price of its residual tuple. -/
theorem tablePrice_eq_residual {m n : ℕ} (hm : 1024 ≤ m) {copy hard : Bool}
    {w : Shell (n + 3)} {σ : Spins (n + 3)} (τ : Equiv.Perm (Fin (n + 3)))
    (hmarker : ∀ i : Fin 3,
      Body.marker (scale m) copy (frequency c (w (τ (Fin.natAdd n i)))) ≠ 0)
    (hrow : Body.row p c (scale m) copy hard (c.length • ∑ i : Fin 3, w (τ (Fin.natAdd n i)))
      (w ∘ (fun i : Fin n => τ (Fin.castAdd 3 i))) (σ ∘ (fun i : Fin n => τ (Fin.castAdd 3 i)))) :
    tablePrice p c m w = Body.price p c (scale m) hard (w ∘ (fun i : Fin n => τ (Fin.castAdd 3 i))) := by
  let k := w ∘ (fun i : Fin n => τ (Fin.castAdd 3 i))
  have hout (i : Fin 3) : frequency c (w (τ (Fin.natAdd n i))) ∉ residualFrequencies (scale m) :=
    marker_not_residual hm hm (by omega) (by omega) (hmarker i)
  have hband (I : Set ℝ) (hI : I ⊆ residualFrequencies (scale m)) :
      Body.bandSum c w I = Body.bandSum c k I := by
    unfold Body.bandSum
    exact sum_without_markers τ _ fun i => ite_eq_right (fun hi => hout i (hI hi))
  have hlow := hband (Body.low (scale m)) (fun _ hi => Or.inl hi)
  have hfill := hband (Body.filling (scale m)) (fun _ hi => Or.inr (Or.inl hi))
  have hnum : Body.num c w (Body.hardBand (scale m)) = Body.num c k (Body.hardBand (scale m)) := by
    rw [num_eq_sum, num_eq_sum]
    exact sum_without_markers τ _ fun i => ite_eq_right (fun hi => hout i (Or.inr (Or.inr (Or.inl hi))))
  have hhard := hrow.2.2.2.2.2.2
  have hflag : decide (0 < Body.num c w (Body.hardBand (scale m))) = hard := by
    rw [hnum]
    cases hard with
    | false =>
        have hz : Body.num c k (Body.hardBand (scale m)) = 0 := hhard.2.1
        simp [hz]
    | true =>
        have hp : Body.num c k (Body.hardBand (scale m)) = 8 ∨
            Body.num c k (Body.hardBand (scale m)) = 9 := hhard.1
        rcases hp with h | h <;> simp [h]
  change tablePrice p c m w = Body.price p c (scale m) hard k
  simp only [tablePrice, hflag, Body.price, hlow, hfill]

/-- Momentum relabelling leaves the full price invariant. -/
theorem tablePrice_perm (m : ℕ) {n : ℕ} (w : Shell n) (τ : Equiv.Perm (Fin n)) :
    tablePrice p c m (w ∘ τ) = tablePrice p c m w := by
  have hnum (I : Set ℝ) : Body.num c (w ∘ τ) I = Body.num c w I := by
    rw [num_eq_sum, num_eq_sum]
    exact Equiv.sum_comp τ (fun i => if frequency c (w i) ∈ I then (1 : ℕ) else 0)
  have hband (I : Set ℝ) : Body.bandSum c (w ∘ τ) I = Body.bandSum c w I :=
    Equiv.sum_comp τ (fun i => if frequency c (w i) ∈ I then frequency c (w i) else 0)
  simp only [tablePrice, hnum, Body.price, hband]

/-- A nonzero filtered section has full-tuple price in the filtering set. -/
theorem sectionWave_price_mem {x : Realized c} {m n : ℕ} (hm : 1024 ≤ m)
    {copy hard : Bool} {U : Set ℝ} {g : Space3 → Sector n}
    {w : Shell (n + 3)} {σ : Spins (n + 3)}
    (h : Body.sectionWave p x (scale m) copy hard U g w σ ≠ 0) :
    tablePrice p c m w ∈ U := by
  obtain ⟨τ, hmarker, hrow, hprice⟩ := sectionWave_witness p h
  rw [tablePrice_eq_residual p c hm τ (fun i => (hmarker i).2) hrow]
  exact hprice

/-- The price set cuts each section by the same full-tuple multiplier,
uniformly in the residual amplitude, hard flag and spin label. -/
theorem sectionWave_eq_cut {x : Realized c} {m n : ℕ} (hm : 1024 ≤ m) (copy hard : Bool)
    (U : Set ℝ) (g : Space3 → Sector n) (w : Shell (n + 3)) (σ : Spins (n + 3)) :
    Body.sectionWave p x (scale m) copy hard U g w σ =
      if tablePrice p c m w ∈ U then Body.sectionWave p x (scale m) copy hard Set.univ g w σ else 0 := by
  let y (τ : Equiv.Perm (Fin (n + 3))) (i : Fin 3) := τ (Fin.natAdd n i)
  let z (τ : Equiv.Perm (Fin (n + 3))) (i : Fin n) := τ (Fin.castAdd 3 i)
  let q τ := c.length • ∑ i, w (y τ i)
  let allowed τ := (∀ i, σ (y τ i) = sc) ∧ Body.row p c (scale m) copy hard (q τ) (w ∘ z τ) (σ ∘ z τ)
  let coeff τ : ℂ := (∏ i, Body.marker (scale m) copy (frequency c (w (y τ i)))) *
    g (q τ) (w ∘ z τ) (σ ∘ z τ)
  calc
    Body.sectionWave p x (scale m) copy hard U g w σ =
        ∑ τ, if tablePrice p c m w ∈ U then (if allowed τ then coeff τ else 0) else 0 := by
      change (∑ τ, if ((∀ i, σ (y τ i) = sc) ∧
        Body.row p c (scale m) copy hard (q τ) (w ∘ z τ) (σ ∘ z τ) ∧
        Body.price p c (scale m) hard (w ∘ z τ) ∈ U) then coeff τ else 0) = _
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [← and_assoc]
      change (if allowed τ ∧ Body.price p c (scale m) hard (w ∘ z τ) ∈ U then coeff τ else 0) = _
      by_cases hrow : allowed τ
      · by_cases hmarker : ∀ i, Body.marker (scale m) copy (frequency c (w (y τ i))) ≠ 0
        · have hp : Body.price p c (scale m) hard (w ∘ z τ) = tablePrice p c m w :=
            (tablePrice_eq_residual p c hm τ hmarker hrow.2).symm
          simp only [hrow, true_and, ite_true, hp]
        · obtain ⟨i, hi⟩ := not_forall.mp hmarker
          have hzero : coeff τ = 0 := by
            have hz : (∏ j, Body.marker (scale m) copy (frequency c (w (y τ j)))) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (not_ne_iff.mp hi)
            simp only [coeff, hz, Complex.ofReal_zero, zero_mul]
          simp only [hzero, ite_self]
      · simp only [hrow, false_and, ite_false, ite_self]
    _ = _ := by
      rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
      unfold Body.sectionWave
      simp only [Set.mem_univ, and_true, allowed, coeff, y, z, q]

theorem measurable_frequency_at {n : ℕ} (i : Fin n) :
    Measurable (fun w : Shell n => frequency c (w i)) :=
  (continuous_const.mul continuous_norm).measurable.comp (measurable_pi_apply i)

theorem measurable_num {n : ℕ} {I : Set ℝ} (hI : MeasurableSet I) :
    Measurable (fun w : Shell n => Body.num c w I) := by
  simp only [num_eq_sum]
  exact Finset.univ.measurable_sum fun i _ =>
    Measurable.ite ((measurable_frequency_at c i) hI) measurable_const measurable_const

theorem measurable_bandSum {n : ℕ} {I : Set ℝ} (hI : MeasurableSet I) :
    Measurable (fun w : Shell n => Body.bandSum c w I) := by
  unfold Body.bandSum
  exact Finset.univ.measurable_sum fun i _ =>
    (measurable_frequency_at c i).ite ((measurable_frequency_at c i) hI) measurable_const

theorem measurable_price {n : ℕ} (a : ℝ) (hard : Bool) :
    Measurable (fun w : Shell n => Body.price p c a hard w) := by
  have hlow := measurable_bandSum c (n := n) (I := Body.low a) measurableSet_Ioc
  have hfill := measurable_bandSum c (n := n) (I := Body.filling a) measurableSet_Icc
  cases hard with
  | false =>
    exact measurable_const.mul ((measurable_const.mul (hlow.add hfill)).pow_const (3 / 8 : ℝ))
  | true =>
    exact (measurable_const.mul ((measurable_const.mul hfill).pow_const (3 / 8 : ℝ))).add hlow

/-- The full-tuple symbol is measurable in each finite momentum sector. -/
theorem measurable_tablePrice (m n : ℕ) : Measurable (tablePrice p c m : Shell n → ℝ) := by
  classical
  have hnum := measurable_num c (n := n) (I := Body.hardBand (scale m)) measurableSet_Ioo
  have h : Measurable (fun w : Shell n =>
      if 0 < Body.num c w (Body.hardBand (scale m)) then Body.price p c (scale m) true w
      else Body.price p c (scale m) false w) :=
    Measurable.ite (measurableSet_lt measurable_const hnum)
      (measurable_price p c (scale m) true) (measurable_price p c (scale m) false)
  convert h using 1
  funext w
  by_cases hw : 0 < Body.num c w (Body.hardBand (scale m)) <;> simp [tablePrice, hw]

end QG.Scalar.Binding.RowTablePrice
