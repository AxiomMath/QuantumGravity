import QG.Scalar.Scattering.Clustering.ClusterCoherentDense
import QG.ScalarModel.Waves
import QG.Boson.Motion

/-! Coherent vectors multiply by addition of amplitudes, including after free translation. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Fields

open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert} (S : Sectors H)

private theorem clusterCoherent_test_summable (A : H.E →L[ℂ] ℂ) {u : H.E}
    (hu : CountEntire S u) : Summable (fun n : ℕ => ‖A (orderedCount S n u)‖) := by
  have hNorm : Summable (fun n : ℕ => ‖orderedCount S n u‖) := by
    simpa only [one_pow, one_mul] using hu 1 le_rfl
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => A.le_opNorm (orderedCount S n u)) (hNorm.mul_left ‖A‖)

/-- The canonical wave product of two coherent vectors is the coherent
vector of the sum of their amplitudes. -/
theorem multiplies_expVec_add (ħ : ℝ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    Multiplies (S.fock ħ) (S.expVec f) (S.expVec g) (S.expVec (f+g)) := by
  have hfE := countEntire_expVec S hf
  have hgE := countEntire_expVec S hg
  obtain ⟨z, hz, _, _⟩ := exists_multiplies_countEntire S ħ hfE hgE
  have hzEq : z = S.expVec (f+g) := by
    apply eqByTotal (config_total S)
    intro h
    let q := S.expVec (configuration h)
    let A := innerSL ℂ q
    let a (n : ℕ) := A (orderedCount S n (S.expVec f))
    let b (n : ℕ) := A (orderedCount S n (S.expVec g))
    have hPair (n : ℕ) (v : H.E) : ⟪orderedPower S n h, v⟫_ℂ = A (orderedCount S n v) := by
      change ⟪orderedCount S n q, v⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_right, orderedCount_adjoint]
      rfl
    have hCount := (multiplies_iff_orderedCount S ħ _ _ _).mp hz
    have hConv : HasSum (fun n : ℕ => ∑ i ∈ Finset.range (n+1), a i * b (n-i)) (A z) := by
      refine (A.hasSum (wickVertexDyadic_numberSector_sum S z)).congr_fun fun n => ?_
      symm
      change A (orderedCount S n z) = _
      rw [hCount n, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a, b, A, innerSL_apply_apply, q, ContinuousLinearMap.adjoint_inner_right,
        orderedSplit_exp, orderedPure_inner, hPair]
    have ha : HasSum a (A (S.expVec f)) := A.hasSum (wickVertexDyadic_numberSector_sum S _)
    have hb : HasSum b (A (S.expVec g)) := A.hasSum (wickVertexDyadic_numberSector_sum S _)
    have hCauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (clusterCoherent_test_summable S A hfE) (clusterCoherent_test_summable S A hgE)
    rw [ha.tsum_eq, hb.tsum_eq, hConv.tsum_eq] at hCauchy
    change A z = A (S.expVec (f+g))
    rw [← hCauchy]
    simp only [A, q, innerSL_apply_apply, S.coherent_pair (config_valid h) hf,
      S.coherent_pair (config_valid h) hg, S.coherent_pair (config_valid h) (amplitude_add hf hg),
      pair_add_right hf hg (config_valid h), Complex.exp_add]
  rwa [hzEq] at hz

private theorem clusterCoherent_amplitude_sum {ι : Type*} {f : ι → Amp} (hf : ∀ i, Amplitude (f i))
    (s : Finset ι) : Amplitude (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero_amplitude
  | insert i s hi hs =>
    rw [Finset.sum_insert hi]
    exact amplitude_add (hf i) hs

variable {c : Constants} {x : Realized c}

/-- The canonical finite coherent product adds the amplitudes in its list. -/
theorem bosonProduct_expVec (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    {k : ℕ} (f : Fin k → Amp) (hf : ∀ i, Amplitude (f i)) :
    BosonProduct x (List.ofFn fun i => S.expVec (f i)) (S.expVec (∑ i, f i)) := by
  induction k with
  | zero =>
    rw [List.ofFn_zero, BosonProduct, Fin.sum_univ_zero]
    exact ho.symm
  | succ k ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    refine ⟨S.expVec (∑ i : Fin k, f i.succ), ih (fun i => f i.succ) (fun i => hf i.succ), ?_⟩
    rw [hF]
    exact multiplies_expVec_add S c.hbar (hf 0)
      (clusterCoherent_amplitude_sum (fun i : Fin k => hf i.succ) Finset.univ)

/-- Free translation by `y` multiplies each coherent amplitude at momentum
`k` by `exp (-I * minkowski y (nullVec k))`. -/
theorem freeTranslation_expVec (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (y : Four) {f : Amp} (hf : Amplitude f) :
    freeTranslation x y (S.expVec f) = S.expVec (translateAmp y f) := by
  unfold freeTranslation
  rw [hF]
  exact S.on_translation c.quantum y hf

/-- A list of free-translated coherent vectors has the coherent product
with the sum of the individually translated amplitudes. -/
theorem bosonProduct_freeTranslation_expVec (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    {k : ℕ} (y : Fin k → Four) (f : Fin k → Amp) (hf : ∀ i, Amplitude (f i)) :
    BosonProduct x (List.ofFn fun i => freeTranslation x (y i) (S.expVec (f i)))
      (S.expVec (∑ i, translateAmp (y i) (f i))) := by
  have hFun : (fun i => freeTranslation x (y i) (S.expVec (f i))) =
      fun i => S.expVec (translateAmp (y i) (f i)) :=
    funext fun i => freeTranslation_expVec S hF (y i) (hf i)
  rw [hFun]
  exact bosonProduct_expVec S hF ho _ (fun i => translate_valid (y i) (hf i))

end QG.Scalar.Scattering
