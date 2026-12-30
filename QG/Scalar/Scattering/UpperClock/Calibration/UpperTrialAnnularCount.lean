import QG.Scalar.Scattering.PhaseSpace.Invariance
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDividedLadders
import Mathlib.Data.Finset.Powerset

/-! Exact multiplicity when a symmetric Cartesian wave is restricted
to one active annular pattern. -/

noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

/-- The set of labelled legs in the active band. -/
def trialActiveLegs {n : ℕ} (V : Set Space3) (z : Shell n) : Finset (Fin n) :=
  Finset.univ.filter fun i => z i ∈ V

/-- Exactly the listed labels belong to the active band. -/
def trialActivePattern {n : ℕ} (V : Set Space3) (I : Finset (Fin n)) : Set (Shell n) :=
  {z | trialActiveLegs V z = I}

theorem trialActivePattern_measurable {n : ℕ} {V : Set Space3} (hV : MeasurableSet V)
    (I : Finset (Fin n)) : MeasurableSet (trialActivePattern V I) := by
  have h : trialActivePattern V I = ⋂ i : Fin n, {z | z i ∈ V ↔ i ∈ I} := by
    ext z
    simp only [trialActivePattern, Set.mem_ofPred_eq, Set.mem_iInter]
    have he (i : Fin n) : i ∈ trialActiveLegs V z ↔ z i ∈ V := by simp [trialActiveLegs]
    simpa only [he] using (Finset.ext_iff : trialActiveLegs V z = I ↔ _)
  rw [h]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ I
  · simp only [hi, iff_true]
    exact hV.preimage (measurable_pi_apply i)
  · simp only [hi, iff_false]
    exact hV.compl.preimage (measurable_pi_apply i)

private theorem trialActivePattern_perm {n : ℕ} (V : Set Space3)
    (I : Finset (Fin n)) (e : Equiv.Perm (Fin n)) (z : Shell n) :
    z ∘ e ∈ trialActivePattern V I ↔ z ∈ trialActivePattern V (I.map e.toEmbedding) := by
  change trialActiveLegs V (z ∘ e) = I ↔ trialActiveLegs V z = I.map e.toEmbedding
  simp only [Finset.ext_iff, trialActiveLegs, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.comp_apply, Finset.mem_map_equiv]
  constructor
  · intro h i
    simpa using h (e.symm i)
  · intro h i
    simpa using h (e i)

private theorem exists_trialPattern_perm {n : ℕ} (I J : Finset (Fin n)) (hIJ : I.card = J.card) :
    ∃ e : Equiv.Perm (Fin n), I.map e.toEmbedding = J := by
  let e₁ : (↑I : Set (Fin n)) ≃ (↑J : Set (Fin n)) :=
    Fintype.equivOfCardEq (by simpa using hIJ)
  let e₂ : ↥((↑I : Set (Fin n))ᶜ) ≃ ↥((↑J : Set (Fin n))ᶜ) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_compl_set, Fintype.card_compl_set]
      simp [hIJ])
  let e := (Equiv.Set.sumCompl (↑I : Set (Fin n))).symm.trans
    ((e₁.sumCongr e₂).trans (Equiv.Set.sumCompl (↑J : Set (Fin n))))
  refine ⟨e, Finset.ext fun i => ?_⟩
  rw [Finset.mem_map_equiv]
  have h (j : Fin n) : e j ∈ J ↔ j ∈ I := by
    by_cases hj : j ∈ I
    · have hj' : j ∈ (↑I : Set (Fin n)) := hj
      have he : e j = (e₁ ⟨j,hj'⟩).val := by
        simp only [e, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hj',
          Equiv.sumCongr_apply, Sum.map_inl]
        rfl
      rw [he]
      exact ⟨fun _ => hj, fun _ => (e₁ ⟨j,hj'⟩).property⟩
    · have hj' : j ∉ (↑I : Set (Fin n)) := hj
      have he : e j = (e₂ ⟨j,hj'⟩).val := by
        simp only [e, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_notMem hj',
          Equiv.sumCongr_apply, Sum.map_inr]
        rfl
      rw [he]
      exact ⟨fun hk => False.elim ((e₂ ⟨j,hj'⟩).property hk), fun hk => False.elim (hj hk)⟩
  exact (by simpa using (h (e.symm i)).symm)

private theorem trialActivePattern_lintegral_perm {n : ℕ} {V : Set Space3}
    (hV : MeasurableSet V) (I : Finset (Fin n)) (e : Equiv.Perm (Fin n))
    {f : Shell n → ℝ≥0∞} (hperm : ∀ᵐ z ∂volume, f (z ∘ e) = f z) :
    ∫⁻ z in trialActivePattern V I, f z =
      ∫⁻ z in trialActivePattern V (I.map e.toEmbedding), f z := by
  rw [← lintegral_indicator (trialActivePattern_measurable hV I),
    ← lintegral_indicator (trialActivePattern_measurable hV (I.map e.toEmbedding))]
  have hm : MeasurableEmbedding (fun z : Shell n => z ∘ e) := by
    rw [← funext (shellPermHomeomorph_apply e)]
    exact (shellPermHomeomorph e).toMeasurableEquiv.measurableEmbedding
  rw [← (Boson.shell_perm_preserving e).lintegral_comp_emb hm]
  apply lintegral_congr_ae
  filter_upwards [hperm] with z hp
  have he := trialActivePattern_perm V I e z
  by_cases hz : z ∘ e ∈ trialActivePattern V I
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (he.mp hz), hp]
  · rw [Set.indicator_of_notMem hz,
      Set.indicator_of_notMem (mt he.mpr hz)]

/-- Restricting a symmetric density to one active pattern costs
exactly the binomial multiplicity of all patterns of that cardinality.
This holds for every measurable active set and every finite occupation. -/
theorem trialActiveCount_lintegral {n : ℕ} {V : Set Space3} (hV : MeasurableSet V)
    (I : Finset (Fin n)) {f : Shell n → ℝ≥0∞}
    (hperm : ∀ (e : Equiv.Perm (Fin n)), ∀ᵐ z ∂volume, f (z ∘ e) = f z) :
    ∫⁻ z in {z | (trialActiveLegs V z).card = I.card}, f z =
      (n.choose I.card : ℝ≥0∞) * ∫⁻ z in trialActivePattern V I, f z := by
  let F := (Finset.univ : Finset (Fin n)).powersetCard I.card
  have hset : {z : Shell n | (trialActiveLegs V z).card = I.card} =
      ⋃ J ∈ F, trialActivePattern V J := by
    ext z
    constructor
    · intro hz
      refine Set.mem_iUnion.mpr ⟨trialActiveLegs V z, Set.mem_iUnion.mpr ⟨?_, rfl⟩⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hz⟩
    · intro hz
      simp only [Set.mem_iUnion, exists_prop] at hz
      obtain ⟨J, hJ, he⟩ := hz
      change trialActiveLegs V z = J at he
      exact (congrArg Finset.card he).trans (Finset.mem_powersetCard.mp hJ).2
  have hmeas (J : Finset (Fin n)) := trialActivePattern_measurable hV J
  have hdisj : (↑F : Set (Finset (Fin n))).PairwiseDisjoint (trialActivePattern V) := by
    intro J _ K _ hJK
    exact Set.disjoint_left.mpr fun z (hj : trialActiveLegs V z = J) hk => hJK (hj.symm.trans hk)
  rw [hset, lintegral_biUnion_finset hdisj (fun J _ => hmeas J)]
  have he (J : Finset (Fin n)) (hJ : J ∈ F) :
      ∫⁻ z in trialActivePattern V J, f z = ∫⁻ z in trialActivePattern V I, f z := by
    obtain ⟨e, he⟩ := exists_trialPattern_perm J I (Finset.mem_powersetCard.mp hJ).2
    rw [← he]
    exact trialActivePattern_lintegral_perm hV J e (hperm e)
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul]
  simp [F]

/-- The physical occupation density is the square norm summed over
all spin components in the original Cartesian volume. -/
def trialSectorDensity {n : ℕ} (f : Sector n) (z : Shell n) : ℝ≥0∞ :=
  ∑ i, ‖f z i‖ₑ ^ 2

private theorem trialSectorDensity_ae_perm {n : ℕ} {f : Sector n}
    (hf : SymmetricSector f) (e : Equiv.Perm (Fin n)) :
    ∀ᵐ z ∂volume, trialSectorDensity f (z ∘ e) = trialSectorDensity f z := by
  let E := Equiv.piCongrLeft (fun _ : Fin n => Component) e.symm
  have hE (i : Spins n) : E i = i ∘ e := by
    funext j
    simp [E, Equiv.piCongrLeft_apply_eq_cast]
  filter_upwards [hf.2.1 e] with z hz
  calc
    _ = ∑ i, ‖f (z ∘ e) (E i)‖ₑ ^ 2 := (E.sum_comp _).symm
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [hE, hz]

/-- The normalized single-pattern column has exactly the Hilbert
mass of the complete physical sector at that active count. -/
theorem trialActiveCount_sector_norm (n : ℕ) {V : Set Space3} (hV : MeasurableSet V)
    (I : Finset (Fin n)) {f : Sector n} (hf : SymmetricSector f) :
    ∫⁻ z in {z | (trialActiveLegs V z).card = I.card}, trialSectorDensity f z =
      ∫⁻ z in trialActivePattern V I, trialSectorDensity
        (fun z i => (Real.sqrt (n.choose I.card : ℝ) : ℂ) * f z i) z := by
  rw [trialActiveCount_lintegral hV I (trialSectorDensity_ae_perm hf)]
  have hden : AEMeasurable (trialSectorDensity f) (volume : Measure (Shell n)) := by
    exact Finset.aemeasurable_fun_sum _ fun i _ =>
      ((hf.1 i).aestronglyMeasurable.enorm.pow_const 2)
  rw [← lintegral_const_mul'' _ hden.restrict]
  apply lintegral_congr
  intro z
  unfold trialSectorDensity
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : ‖(Real.sqrt (n.choose I.card : ℝ) : ℂ)‖ₑ =
      ENNReal.ofReal (Real.sqrt (n.choose I.card : ℝ)) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [enorm_mul, mul_pow, h, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end QG.Scalar.Scattering
