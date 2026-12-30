import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWeightedOverlap
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicAnnularWeight

/-! Lift the pointwise overlap estimate to the same physical Fock space. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Removal

open private regularSector_mass_sum from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairCarrier

/-- A common pointwise square bound gives a Bessel bound for diagonal
multipliers on the physical Fock space, including all particle numbers. -/
theorem wickVertexDyadic_fockBessel {H : Hilbert} (S : Sectors H)
    {ι : Type*} {X : Type} [MeasurableSpace X] (s : Finset ι) (A : ι → ShellObservable X)
    {f : ι → X → ℂ} (hf : ∀ i, IsBoundedBorel (f i))
    {K : ℝ}
    (hPoint : ∀ n (k : Shell n), ∑ i ∈ s, ‖f i ((A i).value n k)‖^2 ≤ K)
    (u : H.E) :
    ∑ i ∈ s, ‖((A i).spectral S).bounded (f i) u‖^2 ≤ K * ‖u‖^2 := by
  let w (i : ι) := ((A i).spectral S).bounded (f i) u
  let mass (n : ℕ) (v : H.E) := (sectorInner (S.wave n v) (S.wave n v)).re
  have hMass (v : H.E) : HasSum (fun n => mass n v) (‖v‖^2) := regularSector_mass_sum S v
  have hLeft : HasSum (fun n => ∑ i ∈ s, mass n (w i)) (∑ i ∈ s, ‖w i‖^2) := by
    clear hPoint
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hMass (w i)).add ih
  have hRight : HasSum (fun n => K * mass n u) (K * ‖u‖^2) := (hMass u).mul_left K
  rw [← hLeft.tsum_eq, ← hRight.tsum_eq]
  apply hLeft.summable.tsum_le_tsum _ hRight.summable
  intro n
  let p (v : H.E) (x : Modes n) := ‖S.wave n v x.1 x.2‖^2
  have hInt (v : H.E) : Integrable (p v) (dm n) :=
    (sector_memLp (S.valid n v)).integrable_norm_pow (by decide)
  have hRep (v : H.E) : mass n v = ∫ x : Modes n, p v x ∂dm n :=
    (sector_integral_sq (S.valid n v)).symm
  simp_rw [hRep]
  rw [← integral_finsetSum s (fun i _ => hInt (w i)), ← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum _ fun i _ => hInt (w i)) ((hInt u).const_mul K)
  have hp := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell n)))
    (ν := (Measure.count : Measure (Spins n)))
  have hDiag : ∀ᵐ x : Modes n ∂dm n, ∀ i ∈ s,
      S.wave n (w i) x.1 = f i ((A i).value n x.1) • S.wave n u x.1 := by
    exact (ae_ball_iff s.countable_toSet).2 fun i _ => hp.ae ((A i).spectral_bounded S (hf i) n u)
  filter_upwards [hDiag] with x hx
  calc
    ∑ i ∈ s, p (w i) x = (∑ i ∈ s, ‖f i ((A i).value n x.1)‖^2) * p u x := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [p, hx i hi, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    _ ≤ K * p u x := mul_le_mul_of_nonneg_right (hPoint n x.1) (sq_nonneg _)

/-- The exact annular count paired with a nonnegative charge, on the same
labelled sector. -/
def wickVertexDyadic_countAndCharge (r ℓ : ℝ) (E : ShellObservable ℝ) :
    ShellObservable (ℝ × ℝ) where
  value n k := ((relativeEntry_countBandNumber (wickVertexDyadic_annulus r ℓ)
    (wickVertexDyadic_annulus_measurable _ _)).value n k, E.value n k)
  measurable n := ((relativeEntry_countBandNumber (wickVertexDyadic_annulus r ℓ)
    (wickVertexDyadic_annulus_measurable _ _)).measurable n).prodMk (E.measurable n)
  perm n σ k := Prod.ext ((relativeEntry_countBandNumber (wickVertexDyadic_annulus r ℓ)
    (wickVertexDyadic_annulus_measurable _ _)).perm n σ k) (E.perm n σ k)

/-- Bounded representative of the normalized annular half-count. For the
physical charges its clamp agrees with the unclamped ratio on each sector. -/
def wickVertexDyadic_overlapSymbol (b : ℝ) (x : ℝ × ℝ) : ℂ :=
  wickVertexDyadic_annularWeightSymbol 288 (b * x.1 / x.2)

theorem wickVertexDyadic_overlapSymbol_borel (b : ℝ) :
    IsBoundedBorel (wickVertexDyadic_overlapSymbol b) := by
  refine ⟨(wickVertexDyadic_annularWeightSymbol_borel 288).1.comp
    ((measurable_const.mul measurable_fst).div measurable_snd), Real.sqrt 288, ?_⟩
  intro x
  rw [wickVertexDyadic_overlapSymbol, wickVertexDyadic_annularWeightSymbol,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (min_le_left _ _)

private theorem wickVertexDyadic_overlapSymbol_sq_le (b : ℝ) (x : ℝ × ℝ)
    (h : 0 ≤ b * x.1 / x.2) :
    ‖wickVertexDyadic_overlapSymbol b x‖^2 ≤ b * x.1 / x.2 := by
  rw [wickVertexDyadic_overlapSymbol, wickVertexDyadic_annularWeightSymbol,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), max_eq_right h,
    Real.sq_sqrt (le_min (by norm_num) h)]
  exact min_le_right _ _

/-- The energy-normalized, weighted half-counts have Bessel bound 288.
In particular no spectral lower bound and no common particle-number
cutoff is necessary for this overlap estimate. -/
theorem wickVertexDyadic_energyOverlap_norm {H : Hilbert} (S : Sectors H)
    (d : ℕ) (ℓ : ℕ → ℝ) (hℓ : ∀ n, 0 < ℓ n)
    (ħ : ℝ) (hħ : 0 ≤ ħ) (s : Finset ℕ) (u : H.E) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let E : ShellObservable ℝ :=
      { value := fun _ k => (freeTotal ħ k).1
        measurable := fun m => measurable_fst.comp ((ShellObservable.charge ħ).measurable m)
        perm := fun m σ k => congrArg Prod.fst ((ShellObservable.charge ħ).perm m σ k) }
    let P (n : ℕ) := ((wickVertexDyadic_countAndCharge (r n) (ℓ n) E).spectral S).bounded
      (wickVertexDyadic_overlapSymbol ((ħ / (24*r n*ℓ n)) / ℓ n))
    ∑ n ∈ s, ‖P n u‖^2 ≤ 288 * ‖u‖^2 := by
  intro r E P
  apply wickVertexDyadic_fockBessel S s (fun n => wickVertexDyadic_countAndCharge (r n) (ℓ n) E)
    (fun _ => wickVertexDyadic_overlapSymbol_borel _) _ u
  intro m k
  let N (n : ℕ) := relativeEntry_countBandNumber (wickVertexDyadic_annulus (r n) (ℓ n))
    (wickVertexDyadic_annulus_measurable _ _)
  let B (n : ℕ) := (ħ / (24*r n*ℓ n)) * (N n).value m k / ℓ n
  have hE : 0 ≤ (freeTotal ħ k).1 := by
    rw [freeTotal_time]
    exact Finset.sum_nonneg fun i _ => mul_nonneg hħ (norm_nonneg _)
  have hB (n : ℕ) : 0 ≤ B n := by
    have hN : 0 ≤ (N n).value m k := by
      simp only [N, relativeEntry_countBandNumber]
      exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
    have hr : 0 < r n := by dsimp [r]; positivity
    exact div_nonneg (mul_nonneg
      (div_nonneg hħ (mul_nonneg (mul_nonneg (by norm_num) hr.le) (hℓ n).le)) hN) (hℓ n).le
  calc
    _ ≤ ∑ n ∈ s, B n / (freeTotal ħ k).1 := by
      apply Finset.sum_le_sum
      intro n _
      have h := wickVertexDyadic_overlapSymbol_sq_le
        ((ħ / (24*r n*ℓ n)) / ℓ n) ((N n).value m k, (freeTotal ħ k).1) (by
          dsimp only
          rw [div_mul_eq_mul_div]
          exact div_nonneg (hB n) hE)
      rw [show (ħ / (24*r n*ℓ n) / ℓ n) * ((N n).value m k, (freeTotal ħ k).1).1 /
          ((N n).value m k, (freeTotal ħ k).1).2 = B n / (freeTotal ħ k).1 by
        dsimp only [B]; rw [div_mul_eq_mul_div]] at h
      simpa only [wickVertexDyadic_countAndCharge, N, E, one_div] using h
    _ ≤ 288 := by
      rw [← Finset.sum_div]
      rcases hE.eq_or_lt with h | h
      · rw [← h, div_zero]
        norm_num
      · exact (div_le_iff₀ h).mpr (wickVertexDyadic_annulus_energy_sum d ℓ hℓ ħ hħ s m k)

/-- The fully number-normalized annular half-counts obey the same
Bessel bound, including the vacuum sector. -/
theorem wickVertexDyadic_numberOverlap_norm {H : Hilbert} (S : Sectors H)
    (d : ℕ) (ℓ : ℕ → ℝ) (hℓ : ∀ n, 0 < ℓ n)
    (s : Finset ℕ) (u : H.E) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let E : ShellObservable ℝ :=
      { value := fun m _ => 1 + (m : ℝ)
        measurable := fun _ => measurable_const
        perm := fun _ _ _ => rfl }
    let P (n : ℕ) := ((wickVertexDyadic_countAndCharge (r n) (ℓ n) E).spectral S).bounded
      (wickVertexDyadic_overlapSymbol (1 / ℓ n))
    ∑ n ∈ s, ‖P n u‖^2 ≤ 288 * ‖u‖^2 := by
  intro r E P
  apply wickVertexDyadic_fockBessel S s (fun n => wickVertexDyadic_countAndCharge (r n) (ℓ n) E)
    (fun _ => wickVertexDyadic_overlapSymbol_borel _) _ u
  intro m k
  let N (n : ℕ) := relativeEntry_countBandNumber (wickVertexDyadic_annulus (r n) (ℓ n))
    (wickVertexDyadic_annulus_measurable _ _)
  have hE : 0 < 1 + (m : ℝ) := by positivity
  calc
    _ ≤ ∑ n ∈ s, ((N n).value m k / ℓ n) / (1 + (m : ℝ)) := by
      apply Finset.sum_le_sum
      intro n _
      have hN : 0 ≤ (N n).value m k := by
        simp only [N, relativeEntry_countBandNumber]
        exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
      have h := wickVertexDyadic_overlapSymbol_sq_le
        (1 / ℓ n) ((N n).value m k, 1 + (m : ℝ)) (by
          exact div_nonneg (mul_nonneg (one_div_nonneg.mpr (hℓ n).le) hN) hE.le)
      simp only [one_div, inv_mul_eq_div] at h
      simpa only [wickVertexDyadic_countAndCharge, N, E, one_div] using h
    _ ≤ 288 := by
      rw [← Finset.sum_div]
      apply (div_le_iff₀ hE).mpr
      exact (wickVertexDyadic_annulus_count_sum d ℓ hℓ s m k).trans (by linarith)

end QG.Scalar.Fields
