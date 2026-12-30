import QG.Scalar.BlackHoles.Binding.Receipts.ReservedRegister
import QG.Spectral.Translations
import QG.Spectral.Continuous

/-! Joint charge and translation estimates for the physical reserved letters. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Boson QG.Scalar.Scattering QG.Recognition QG.Spectral
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding

open ReservedRegister (singlet singlet_other reservedMode reservedMode_support)
open private singlet_exists pairWave repeatedMode insertVector zeroVector zeroVector_coe
  from QG.Scalar.BlackHoles.Binding.Receipts.ReservedRegister
open private bbSub boundedSub from QG.Spectral.Continuous

variable {c : Constants} (x : Realized c) {H : Harmonics} (a : Body.Reserve H)

private theorem reserveLength_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)

/-- The vacuum and all singlet letters drawn from interval `k` generate this
subspace of the full physical Fock space. -/
def reservedSingletSpan (k : ℕ) : Submodule ℂ x.H.E :=
  Submodule.span ℂ (insert x.F.o (range (singlet a x k)))

/-- The joint charge event with energy in `[0, 2δ k]` and momentum norm at most
`2δ k`, with both entries in units of `c.hbar / c.length`. -/
def reservedSingletCharge (c : Constants) (k : ℕ) : Set Four :=
  {p | 0 ≤ (c.length / c.hbar) * p.1 ∧ (c.length / c.hbar) * p.1 ≤ 2 * a.δ k ∧
    ‖(c.length / c.hbar) • p.2‖ ≤ 2 * a.δ k}

theorem reservedSingletCharge_measurable (k : ℕ) :
    MeasurableSet (reservedSingletCharge a c k) := by
  have he : Measurable (fun p : Four => (c.length / c.hbar) * p.1) :=
    measurable_fst.const_mul _
  have hp : Measurable (fun p : Four => ‖(c.length / c.hbar) • p.2‖) := by fun_prop
  exact (measurableSet_le measurable_const he).inter
    ((measurableSet_le he measurable_const).inter (measurableSet_le hp measurable_const))

private theorem reservedSingletCharge_freeTotal (k : ℕ) (p : Shell 2)
    (hp : ∀ j, frequency c (p j) ≤ a.δ k) :
    freeTotal c.hbar p ∈ reservedSingletCharge a c k := by
  have hcoef : 0 ≤ c.length / c.hbar := (div_pos (reserveLength_pos c) c.quantum).le
  have hcone : ‖(freeTotal c.hbar p).2‖ ≤ (freeTotal c.hbar p).1 :=
    freeTotal_mem_cone c.quantum.le p
  have he : (c.length / c.hbar) * (freeTotal c.hbar p).1 ≤ 2 * a.δ k := by
    rw [freeTotal_time, Finset.mul_sum]
    calc
      (∑ j, (c.length / c.hbar) * (c.hbar * ‖p j‖)) =
          ∑ j, frequency c (p j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← mul_assoc, div_mul_cancel₀ _ c.quantum.ne', frequency]
      _ ≤ ∑ _ : Fin 2, a.δ k := Finset.sum_le_sum fun j _ => hp j
      _ = 2 * a.δ k := by simp [two_mul]
  refine ⟨mul_nonneg hcoef ((norm_nonneg _).trans hcone), he, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hcoef]
  exact (mul_le_mul_of_nonneg_left hcone hcoef).trans he

private theorem reservedSinglet_wave_frequency (k i : ℕ) :
    ∀ᵐ p ∂volume, ∀ σ, x.F.wave 2 (singlet a x k i) p σ ≠ 0 →
      ∀ j, frequency c (p j) ≤ a.δ k := by
  filter_upwards [(singlet_exists a x k i).choose_spec.1] with p hp σ hne j
  change x.F.wave 2 (singlet a x k i) p = pairWave a c k i p at hp
  by_contra! hj
  apply hne
  rw [hp]
  simp only [pairWave, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro m _
  unfold repeatedMode productSector
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  by_contra hm
  have hs := (reservedMode_support a c k i m (p j) (σ j) hm).1
  exact (not_lt_of_ge hj.le) ((a.profiles k i).2.1 hs).2

private theorem reservedSingletCut_vacuum (k : ℕ) :
    x.F.charge.P (reservedSingletCharge a c k) x.F.o = x.F.o := by
  apply wave_extensionality x.F
  intro n
  have hP := x.F.particles _ (reservedSingletCharge_measurable (c := c) a k) n x.F.o
  by_cases hn : n = 0
  · subst n
    have hδ := (a.small k).1.1
    have h0 : (0 : Four) ∈ reservedSingletCharge a c k := by
      simp [reservedSingletCharge, hδ.le]
    filter_upwards [hP] with p hp
    have hq : freeTotal c.hbar p = 0 := by simp [freeTotal]
    rw [hp, hq, ite_eq_left h0]
  · filter_upwards [hP, vacuum_positive x.F hn] with p hp hv
    simpa only [hv, Pi.zero_apply, ite_self] using hp

private theorem reservedSingletCut_letter (k i : ℕ) :
    x.F.charge.P (reservedSingletCharge a c k) (singlet a x k i) = singlet a x k i := by
  apply wave_extensionality x.F
  intro n
  have hP := x.F.particles _ (reservedSingletCharge_measurable (c := c) a k) n (singlet a x k i)
  by_cases hn : n = 2
  · subst n
    filter_upwards [hP, reservedSinglet_wave_frequency x a k i] with p hp hf
    rw [hp]
    by_cases hq : freeTotal c.hbar p ∈ reservedSingletCharge a c k
    · rw [ite_eq_left hq]
    · rw [ite_eq_right hq]
      funext σ
      exact (not_not.mp (fun hne => hq (reservedSingletCharge_freeTotal a k p (hf σ hne)))).symm
  · filter_upwards [hP, singlet_other a x k i n hn] with p hp hv
    simpa only [hv, Pi.zero_apply, ite_self] using hp

/-- The joint charge projection fixes every finite superposition of the
vacuum and the singlets in the same reserved interval. -/
theorem reservedSingletSpan_charge (k : ℕ) {v : x.H.E} (hv : v ∈ reservedSingletSpan x a k) :
    x.F.charge.P (reservedSingletCharge a c k) v = v := by
  let P := x.F.charge.P (reservedSingletCharge a c k)
  have h : reservedSingletSpan x a k ≤ (P - 1).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    intro u hu
    change P u - u = 0
    apply sub_eq_zero.mpr
    rcases Set.mem_insert_iff.mp hu with rfl | ⟨i, rfl⟩
    · exact reservedSingletCut_vacuum x a k
    · exact reservedSingletCut_letter x a k i
  exact sub_eq_zero.mp (h hv)

/-- The vector law of each superposition gives the complementary event zero
mass in the actual joint charge resolution. -/
theorem reservedSingletSpan_charge_compl (k : ℕ) {v : x.H.E}
    (hv : v ∈ reservedSingletSpan x a k) :
    x.F.charge.law v (reservedSingletCharge a c k)ᶜ = 0 := by
  let B := reservedSingletCharge a c k
  have hB : MeasurableSet B := reservedSingletCharge_measurable a k
  apply (lawZero x.F.charge hB.compl v).mpr
  calc
    x.F.charge.P Bᶜ v = x.F.charge.P Bᶜ (x.F.charge.P B v) := by
      rw [reservedSingletSpan_charge x a k hv]
    _ = x.F.charge.P ∅ v := by
      change (x.F.charge.P Bᶜ * x.F.charge.P B) v = _
      rw [← x.F.charge.inter _ _ hB.compl hB, Set.compl_inter_self]
    _ = 0 := (lawZero x.F.charge MeasurableSet.empty v).mp measure_empty

/-- The actual right-leg letter used by reserve insertion, embedded in the
full Fock space, belongs to the corresponding span. -/
theorem reservedInsertVector_mem_singletSpan (j k : ℕ) (hk : k ∈ Body.neighbours j) (m : ℕ) :
    (↑(insertVector a x j k hk m) : x.H.E) ∈ reservedSingletSpan x a k := by
  cases m with
  | zero =>
      change (↑(zeroVector a x j) : x.H.E) ∈ reservedSingletSpan x a k
      rw [zeroVector_coe]
      exact Submodule.subset_span (Set.mem_insert _ _)
  | succ i =>
      change singlet a x k i ∈ reservedSingletSpan x a k
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))

private theorem reservedSinglet_character_bound (k : ℕ) (d p : Four)
    (hp : p ∈ reservedSingletCharge a c k) :
    ‖character c.hbar d p - 1‖ ≤ 2 * a.δ k * ((|d.1| + ‖d.2‖) / c.length) := by
  have hcoef : c.hbar ≠ 0 := c.quantum.ne'
  have hL := reserveLength_pos c
  obtain ⟨hE₀, hE, hP⟩ := hp
  have hphase :
      (d.1 * p.1 - ⟪d.2, p.2⟫_ℝ) / c.hbar =
      (d.1 * ((c.length / c.hbar) * p.1) - ⟪d.2, (c.length / c.hbar) • p.2⟫_ℝ) / c.length := by
    rw [real_inner_smul_right]
    field_simp
  rw [character, hphase]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hL]
  calc
    _ ≤ (|d.1 * ((c.length / c.hbar) * p.1)| +
        |⟪d.2, (c.length / c.hbar) • p.2⟫_ℝ|) / c.length :=
      div_le_div_of_nonneg_right (abs_sub _ _) hL.le
    _ ≤ (|d.1| * (2 * a.δ k) + ‖d.2‖ * (2 * a.δ k)) / c.length := by
      apply div_le_div_of_nonneg_right _ hL.le
      rw [abs_mul, abs_of_nonneg hE₀]
      exact add_le_add (mul_le_mul_of_nonneg_left hE (abs_nonneg _))
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hP (norm_nonneg _)))
    _ = _ := by ring

/-- Uniform translation bound on the whole span, with spacetime displacement
measured in units of `c.length`. -/
theorem reservedSingletSpan_translation_le (k : ℕ) (d : Four) {v : x.H.E}
    (hv : v ∈ reservedSingletSpan x a k) :
    ‖translations x.F.charge c.hbar d v - v‖ ≤
      2 * a.δ k * ((|d.1| + ‖d.2‖) / c.length) * ‖v‖ := by
  let B := reservedSingletCharge a c k
  let f := character c.hbar d - 1
  let C := 2 * a.δ k * ((|d.1| + ‖d.2‖) / c.length)
  have hB : MeasurableSet B := reservedSingletCharge_measurable a k
  have hf : IsBoundedBorel f := bbSub (charBB _ _) bbOne
  have hδ := (a.small k).1.1
  have hL := reserveLength_pos c
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (p : Four) : ‖(f * ind B) p‖ ≤ C := by
    by_cases hp : p ∈ B
    · simpa [f, ind, hp, C] using reservedSinglet_character_bound a k d p hp
    · simpa [ind, hp] using hC
  have hcut : x.F.charge.P B v = v := reservedSingletSpan_charge x a k hv
  calc
    ‖translations x.F.charge c.hbar d v - v‖ = ‖x.F.charge.bounded f v‖ := by
      rw [translations_spectral, show f = character c.hbar d - 1 from rfl,
        boundedSub _ (charBB _ _) bbOne, boundedOne]
    _ = ‖x.F.charge.bounded (f * ind B) v‖ := by
      rw [← boundedMul _ hf (indBB hB), boundedInd _ hB, hcut]
    _ ≤ C * ‖v‖ :=
      (x.F.charge.bounded (f * ind B)).le_of_opNorm_le
        (boundedNorm _ (bbMul hf (indBB hB)) hC hbound) v

/-- In the spatial read convention the bound is `2 * δ k * ‖X‖ * ‖v‖`. -/
theorem reservedSingletSpan_spatial_le (k : ℕ) (X : Space3) {v : x.H.E}
    (hv : v ∈ reservedSingletSpan x a k) :
    ‖translations x.F.charge c.hbar (0, (-c.length) • X) v - v‖ ≤
      2 * a.δ k * ‖X‖ * ‖v‖ := by
  have hL := reserveLength_pos c
  have hnorm : ‖(-c.length) • X‖ / c.length = ‖X‖ := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hL.le, mul_div_cancel_left₀ _ hL.ne']
  simpa only [abs_zero, zero_add, hnorm] using
    reservedSingletSpan_translation_le x a k (0, (-c.length) • X) hv

end QG.Scalar.Binding
