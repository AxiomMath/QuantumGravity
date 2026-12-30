import QG.Scalar.Fields.Occupation.FockSector
import QG.Scalar.Fields.Returns.Laws.RareIntegral
import QG.Boson.Sectors

/-! The normalized symmetric tensor--scalar sector of the rare pair. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel

private def rarePairValue (c : Constants) (d : History) (z : Space3 × Space3)
    (a b : Component) : ℂ :=
  match a, b with
  | .inl (i, j), .inr _ => rarePair c d z i j / (Real.sqrt 2 : ℂ)
  | .inr _, .inl (i, j) => rarePair c d z.swap i j / (Real.sqrt 2 : ℂ)
  | _, _ => 0

/-- Each of the two orderings of the scalar and tensor particles has one factor
of `1 / √2`. Coincident spin types have zero amplitude. -/
def rarePairSector (c : Constants) (d : History) : Sector 2 :=
  fun k s => rarePairValue c d (k 0, k 1) (s 0) (s 1)

private def momenta : Shell 2 ≃ᵐ (Space3 × Space3) :=
  MeasurableEquiv.piFinTwo (fun _ => Space3)

private theorem momenta_preserving :
    MeasurePreserving momenta (volume : Measure (Shell 2)) volume :=
  volume_preserving_piFinTwo _

private theorem momenta_apply (k : Shell 2) : momenta k = (k 0, k 1) := rfl

private theorem one_ne_zero_fin : (1 : Fin 2) ≠ 0 := by decide

private theorem pair_swap_equiv_apply (z : Space3 × Space3) : MeasurableEquiv.prodComm z = z.swap := rfl

private theorem rarePairValue_swap (c : Constants) (d : History) (z : Space3 × Space3)
    (a b : Component) : rarePairValue c d z.swap b a = rarePairValue c d z a b := by
  rcases a with ⟨i, j⟩ | a <;> rcases b with ⟨m, n⟩ | b <;> rfl

private theorem rarePairSector_perm (c : Constants) (d : History) (σ : Equiv.Perm (Fin 2))
    (k : Shell 2) (s : Spins 2) : rarePairSector c d (k ∘ σ) (s ∘ σ) = rarePairSector c d k s := by
  simp only [rarePairSector, Function.comp_apply]
  by_cases h : σ 0 = 0
  · have h₁ : σ 1 = 1 := Fin.eq_one_of_ne_zero _ (fun e => one_ne_zero_fin (σ.injective (e.trans h.symm)))
    rw [h, h₁]
  · have h₀ := Fin.eq_one_of_ne_zero _ h
    have h₁ : σ 1 = 0 := by
      by_contra! e
      exact one_ne_zero_fin (σ.injective ((Fin.eq_one_of_ne_zero _ e).trans h₀.symm))
    rw [h₀, h₁]
    exact rarePairValue_swap c d (k 0, k 1) (s 0) (s 1)

private theorem rarePair_scaled_sq (u : ℂ) : ‖u / (Real.sqrt 2 : ℂ)‖ ^ 2 = ‖u‖ ^ 2 / 2 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt (by norm_num)]

/-- The ordered-sector density is the average over the two orderings. -/
theorem rarePairSector_density (c : Constants) (d : History) (k : Shell 2) :
    (∑ s, ‖rarePairSector c d k s‖ ^ 2) =
      pairSq c d (k 0, k 1) / 2 + pairSq c d (k 1, k 0) / 2 := by
  have he : (∑ s, ‖rarePairSector c d k s‖ ^ 2) = ∑ a : Component × Component,
      ‖rarePairValue c d (k 0, k 1) a.1 a.2‖ ^ 2 :=
    Fintype.sum_equiv (MeasurableEquiv.piFinTwo (fun _ => Component)).toEquiv _ _ (fun _ => rfl)
  rw [he, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, rarePairValue, Fintype.sum_unique,
    norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), Finset.sum_const_zero, zero_add, add_zero,
    rarePair_scaled_sq, Prod.swap_prod_mk, ← Finset.sum_div, pairSq]

private theorem freeTotal_two (c : Constants) (k : Shell 2) :
    freeTotal c.hbar k = quantum c (k 0) + quantum c (k 1) := by
  simp only [freeTotal, quantum, nullVec, Fin.sum_univ_two]

private theorem pair_integrable_swap (c : Constants) (d : History) {a : Four → ℂ}
    (h : Integrable (fun z : Space3 × Space3 =>
      a (quantum c z.1 + quantum c z.2) * pairSq c d z)) :
    Integrable (fun z : Space3 × Space3 =>
      a (quantum c z.1 + quantum c z.2) * pairSq c d z.swap) := by
  have hs : MeasurePreserving (MeasurableEquiv.prodComm : Space3 × Space3 ≃ᵐ Space3 × Space3)
      volume volume := Measure.measurePreserving_swap
  have ht := (hs.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h
  simpa only [Function.comp_def, pair_swap_equiv_apply, Prod.fst_swap, Prod.snd_swap,
    add_comm] using ht

/-- Testing the symmetric sector by the physical two-particle charge gives
the integral over the original ordered tensor and scalar momenta. -/
theorem rarePairSector_charge_integral (c : Constants) (d : History) (hd : closing c d)
    {j : ℝ} (hj : j ∈ Set.Ico (0 : ℝ) 1) {a : Four → ℂ} (ha : BorelWeight j a) :
    let f := fun k : Shell 2 => a (freeTotal c.hbar k) * (↑(∑ s, ‖rarePairSector c d k s‖ ^ 2) : ℂ)
    Integrable f ∧ (∫ k, f k) = ∫ z : Space3 × Space3,
      a (quantum c z.1 + quantum c z.2) * pairSq c d z := by
  let F (z : Space3 × Space3) := a (quantum c z.1 + quantum c z.2) * (pairSq c d z : ℂ)
  let G (z : Space3 × Space3) := a (quantum c z.1 + quantum c z.2) * (pairSq c d z.swap : ℂ)
  have hF : Integrable F := rarePair_weighted_integrable c d hd hj ha
  have hG : Integrable G := pair_integrable_swap c d hF
  have he (k : Shell 2) : a (freeTotal c.hbar k) * (↑(∑ s, ‖rarePairSector c d k s‖ ^ 2) : ℂ) =
      (F (momenta k) + G (momenta k)) / 2 := by
    rw [freeTotal_two, rarePairSector_density, momenta_apply]
    simp only [F, G, Prod.swap_prod_mk, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  dsimp only
  simp_rw [he]
  refine ⟨?_, ?_⟩
  · have hh : Integrable (fun z => (F z + G z) / 2) := (hF.add hG).div_const 2
    exact (momenta_preserving.integrable_comp_emb momenta.measurableEmbedding).mpr hh
  · rw [momenta_preserving.integral_comp' (fun z => (F z + G z) / 2), integral_div,
      integral_add hF hG]
    have hs : MeasurePreserving (MeasurableEquiv.prodComm : Space3 × Space3 ≃ᵐ Space3 × Space3)
         volume volume := Measure.measurePreserving_swap
    have hGF : (∫ z, G z) = ∫ z, F z := by
      simpa only [F, G, pair_swap_equiv_apply, Prod.fst_swap, Prod.snd_swap,
        add_comm] using hs.integral_comp' F
    rw [hGF]
    ring

private theorem constOne_BorelWeight : BorelWeight 0 (fun _ : Four => (1 : ℂ)) := by
  refine ⟨measurable_const, fun p _ => ?_⟩
  simp

/-- The sector has squared norm equal to the integral of `pairSq`. There is
no factor for the ordering of the two particles. -/
theorem rarePairSector_inner (c : Constants) (d : History) (hd : closing c d) :
    sectorInner (rarePairSector c d) (rarePairSector c d) = ∫ z : Space3 × Space3, (pairSq c d z : ℂ) := by
  have h := (rarePairSector_charge_integral c d hd (by norm_num : (0 : ℝ) ∈ Set.Ico 0 1)
    constOne_BorelWeight).2
  simpa only [sectorInner, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow, one_mul] using h

theorem rankOne_projected_screen (k l : Space3) (hk : k ≠ 0) :
    Screen k (fun s => match s with
      | .inl (i, j) => (TTproject k (Matrix.of fun a b => l a * l b) i j : ℂ)
      | .inr _ => 0) := by
  let Q := TTproject k (Matrix.of fun a b => l a * l b)
  let u := transverse k l
  have hs (i j : Axis) : Q i j = u i * u j - ‖u‖ ^ 2 / 2 * Project k i j :=
    project_rank_one k l hk i j
  have hP (j : Axis) : ∑ i, k i * Project k i j = 0 := by
    have h (i : Axis) : k i * Project k i j = k i * kr j i - (k i) ^ 2 * (k j / ‖k‖ ^ 2) := by
      rw [project_symm k i j]
      simp only [Project, Matrix.of_apply]
      ring
    have hδ : (∑ i, k i * kr j i) = k j := by simp [kr, mul_ite]
    simp_rw [h, Finset.sum_sub_distrib, ← Finset.sum_mul, hδ, ← EuclideanSpace.real_norm_sq_eq]
    field_simp [norm_ne_zero_iff.mpr hk]
    ring
  have ht : ∑ i, Project k i i = 2 := by
    simp only [Project, Matrix.of_apply, kr, ite_true, ← pow_two, Finset.sum_sub_distrib,
      ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
    rw [div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hk))]
    norm_num [Axis]
  have horth : (∑ i : Axis, k i * u i) = 0 :=
    (real_inner_sum k u).symm.trans (inner_transverse k l hk)
  have hsymm (i j : Axis) : Q i j = Q j i := by simp only [hs, mul_comm (u i), project_symm k i j]
  have htrace : ∑ i, Q i i = 0 := by
    simp_rw [hs, ← pow_two, Finset.sum_sub_distrib, ← Finset.mul_sum, ht, ← EuclideanSpace.real_norm_sq_eq]
    ring
  have htrans (j : Axis) : ∑ i, k i * Q i j = 0 := by
    have h (i : Axis) : k i * Q i j =
        (k i * u i) * u j - (‖u‖ ^ 2 / 2) * (k i * Project k i j) := by rw [hs]; ring
    simp_rw [h, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, horth, hP,
      zero_mul, mul_zero, sub_zero]
  change (∀ i j, (Q i j : ℂ) = Q j i) ∧ (∑ i, (Q i i : ℂ)) = 0 ∧
    ∀ j, (∑ i, (k i : ℂ) * (Q i j : ℂ)) = 0
  refine ⟨fun i j => congrArg Complex.ofReal (hsymm i j), ?_, fun j => ?_⟩
  · rw [← Complex.ofReal_sum, htrace, Complex.ofReal_zero]
  · simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum, htrans, Complex.ofReal_zero]

private def rareTensorFibre (c : Constants) (d : History) (k p : Space3) : Fibre :=
  fun s => match s with
  | .inl (i, j) => rarePair c d (k, p) i j / (Real.sqrt 2 : ℂ)
  | .inr _ => 0

private theorem rareTensorFibre_screen (c : Constants) (d : History) (k p : Space3) :
    Screen k (rareTensorFibre c d k p) := by
  by_cases hk : k = 0
  · subst k
    have hzero : rareTensorFibre c d 0 p = 0 := by
      funext a
      rcases a with ⟨i, j⟩ | a <;> simp [rareTensorFibre, rarePair]
    rw [hzero]
    exact Boson.screen_zero _
  · let l := k + p
    let A := ‖k‖ + ‖p‖
    let Q := TTproject k (Matrix.of fun a b => l a * l b)
    let D := 2 ^ (3/2 : ℝ) * (2 * Real.pi) ^ (3/2 : ℝ) * Real.sqrt (‖k‖ * ‖p‖ * ‖l‖)
    let W := openLeg c d l A false / (A - ‖l‖ : ℝ) + openLeg c d l A true / (A + ‖l‖ : ℝ)
    let b : ℂ := ((-c.kappa * Real.sqrt c.hbar / D : ℝ) : ℂ) * W / (Real.sqrt 2 : ℂ)
    let t : Fibre := fun s => match s with | .inl (i, j) => (Q i j : ℂ) | .inr _ => 0
    have ht : Screen k t := rankOne_projected_screen k l hk
    have he : rareTensorFibre c d k p = b • t := by
      funext a
      rcases a with ⟨i, j⟩ | a
      · change rarePair c d (k, p) i j / (Real.sqrt 2 : ℂ) = b * (Q i j : ℂ)
        change ((-c.kappa * Real.sqrt c.hbar * Q i j / D : ℝ) : ℂ) * W / (Real.sqrt 2 : ℂ) = _
        dsimp only [b]
        push_cast
        ring
      · simp [rareTensorFibre, t]
    rw [he]
    exact Boson.screen_smul b ht

/-- The tensor carrier obeys the exact screen at its own momentum, while
the scalar slot contributes zero to every tensor screen test. -/
theorem rarePairSector_screen (c : Constants) (d : History) (k : Shell 2) (s : Spins 2)
    (t : Fin 2) : Screen (k t) (fun a => rarePairSector c d k (Function.update s t a)) := by
  by_cases ht : t = 0
  · subst t
    rcases h : s 1 with ⟨i, j⟩ | a
    · simp [Screen, rarePairSector, rarePairValue, tt, h]
    · have he : (fun b => rarePairSector c d k (Function.update s 0 b)) = rareTensorFibre c d (k 0) (k 1) := by
        funext b
        rcases b with ⟨i, j⟩ | b <;>
          simp [rarePairSector, rarePairValue, rareTensorFibre, h]
      rw [he]
      exact rareTensorFibre_screen c d _ _
  · rw [Fin.eq_one_of_ne_zero _ ht]
    rcases h : s 0 with ⟨i, j⟩ | a
    · simp [Screen, rarePairSector, rarePairValue, tt, h]
    · have he : (fun b => rarePairSector c d k (Function.update s 1 b)) = rareTensorFibre c d (k 1) (k 0) := by
        funext b
        rcases b with ⟨i, j⟩ | b <;>
          simp [rarePairSector, rarePairValue, rareTensorFibre, h]
      rw [he]
      exact rareTensorFibre_screen c d _ _

private theorem pairSq_integrable (c : Constants) (d : History) (hd : closing c d) :
    Integrable (pairSq c d) := by
  have h := rarePair_weighted_integrable c d hd (by norm_num : (0 : ℝ) ∈ Set.Ico 0 1)
    constOne_BorelWeight
  have hh (z : Space3 × Space3) : ‖(pairSq c d z : ℂ)‖ = pairSq c d z := by
    rw [Complex.norm_real, Real.norm_of_nonneg]
    unfold pairSq
    positivity
  simpa only [one_mul, hh] using h.norm

private theorem rarePair_slot_memLp (c : Constants) (d : History) (hd : closing c d) (i j : Axis) :
    MemLp (fun z => rarePair c d z i j) 2 volume := by
  have hm : AEStronglyMeasurable (fun z => rarePair c d z i j) volume :=
    (rarePair_measurable c d i j).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (pairSq_integrable c d hd).mono' (hm.norm.pow 2)
  exact Eventually.of_forall fun z => by
    change ‖‖rarePair c d z i j‖ ^ 2‖ ≤ pairSq c d z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply (Finset.single_le_sum (f := fun n => ‖rarePair c d z i n‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    exact Finset.single_le_sum (f := fun m => ∑ n, ‖rarePair c d z m n‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem rarePairValue_memLp (c : Constants) (d : History) (hd : closing c d) (a b : Component) :
    MemLp (fun z => rarePairValue c d z a b) 2 volume := by
  have h (i j : Axis) : MemLp (fun z => rarePair c d z i j / (Real.sqrt 2 : ℂ)) 2 volume := by
    have he : (fun z => rarePair c d z i j / (Real.sqrt 2 : ℂ)) =
        (Real.sqrt 2 : ℂ)⁻¹ • (fun z => rarePair c d z i j) := by
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [he]
    exact (rarePair_slot_memLp c d hd i j).const_smul ((Real.sqrt 2 : ℂ)⁻¹)
  have hs : MeasurePreserving (Prod.swap : Space3 × Space3 → Space3 × Space3) volume volume :=
    Measure.measurePreserving_swap
  rcases a with ⟨i, j⟩ | a <;> rcases b with ⟨m, n⟩ | b
  · exact MemLp.zero
  · exact h i j
  · exact (h m n).comp_measurePreserving hs
  · exact MemLp.zero

/-- The normalized pair is a square-integrable symmetric sector with the
full physical screen condition in both slots. -/
theorem rarePairSector_valid (c : Constants) (d : History) (hd : closing c d) :
    SymmetricSector (rarePairSector c d) := by
  refine ⟨fun s => ?_, fun σ => Eventually.of_forall fun k s => rarePairSector_perm c d σ k s,
    Eventually.of_forall fun k s t => rarePairSector_screen c d k s t⟩
  exact (rarePairValue_memLp c d hd (s 0) (s 1)).comp_measurePreserving momenta_preserving

/-- An actual vector on the given completed Fock space, supported in the
two-particle occupation and carrying the normalized rare pair. -/
theorem exists_rarePairVector {H : Hilbert} (S : Boson.Sectors H)
    (c : Constants) (d : History) (hd : closing c d) :
    ∃ v : H.E, (S.wave 2 v =ᵐ[volume] rarePairSector c d) ∧
      ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0 :=
  single_sector S (rarePairSector_valid c d hd)

end QG.Scalar.Fields
