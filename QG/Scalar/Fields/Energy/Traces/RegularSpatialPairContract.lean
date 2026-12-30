import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairFourier
import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairCount

/-! The pointwise contraction remains in the native screened Bose sectors. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

/-- A scalar contraction of the removed coordinates on one native sector. -/
def regularPairContract (K : Modes 2 → ℂ) (ann : Set Space3) {n : ℕ}
    (u : Sector (2 + n)) : Sector n :=
  fun q p => ∫ a, K a * regularAnnularRaw ann u a (q, p) ∂dm 2

private theorem regularPairContract_ae {n : ℕ} {P : Modes 2 → Modes n → Prop}
    (h : ∀ᵐ z ∂(dm 2).prod (dm n), P z.1 z.2) :
    ∀ᵐ q : Shell n ∂volume, ∀ p : Spins n, ∀ᵐ a ∂dm 2, P a (q, p) := by
  have ht := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  have hq := Measure.ae_ae_of_ae_prod ht
  filter_upwards [hq] with q hq
  exact Measure.ae_count_iff.mp hq

private theorem regularPairContract_flip {n : ℕ} {ann : Set Space3}
    (ha : MeasurableSet ann) {u : Sector (2 + n)} (hu : SymmetricSector u) :
    MemLp (fun p : Modes n × Modes 2 => regularAnnularRaw ann u p.2 p.1) 2 ((dm n).prod (dm 2)) :=
  (regularAnnularRaw_memLp ha hu).comp_measurePreserving Measure.measurePreserving_swap

private theorem regularPairContract_rows {n : ℕ} {ann : Set Space3}
    (ha : MeasurableSet ann) {u : Sector (2 + n)} (hu : SymmetricSector u) :
    ∀ᵐ q : Shell n ∂volume, ∀ p : Spins n,
      MemLp (fun a => regularAnnularRaw ann u a (q, p)) 2 (dm 2) := by
  have h := regularPairContract_flip ha hu
  have hs : ∀ᵐ x : Modes n ∂dm n, MemLp (fun a => regularAnnularRaw ann u a x) 2 (dm 2) := by
    filter_upwards [h.aestronglyMeasurable.prodMk_left,
      (h.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).prod_right_ae] with x hm hi
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hi
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with q hq
  exact Measure.ae_count_iff.mp hq

private def regularTailPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin 2)) σ).trans finSumFinEquiv)

private theorem regularAppend_perm {X : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a : Fin 2 → X) (q : Fin n → X) :
    Fin.append a (q ∘ σ) = Fin.append a q ∘ regularTailPerm σ := by
  funext i
  obtain ⟨l, rfl⟩ := (finSumFinEquiv : Fin 2 ⊕ Fin n ≃ Fin (2 + n)).surjective i
  cases l <;> simp [regularTailPerm]

private theorem regularAppend_update {X : Type*} {n : ℕ} (a : Fin 2 → X)
    (p : Fin n → X) (j : Fin n) (b : X) :
    Fin.append a (Function.update p j b) =
      Function.update (Fin.append a p) (Fin.natAdd 2 j) b := by
  funext i
  refine Fin.addCases (motive := fun k =>
    Fin.append a (Function.update p j b) k =
      Function.update (Fin.append a p) (Fin.natAdd 2 j) b k) ?_ ?_ i
  · intro k
    rw [Fin.append_left, Function.update_of_ne, Fin.append_left]
    intro he
    have hh := congrArg Fin.val he
    dsimp at hh
    omega
  · intro k
    by_cases hk : k = j
    · subst k
      simp
    · rw [Fin.append_right, Function.update_of_ne hk, Function.update_of_ne, Fin.append_right]
      exact fun he => hk (Fin.natAdd_injective n 2 he)

/-- The contraction squares are bounded in the full surviving measure. -/
theorem regularPairContract_sq {n : ℕ} {ann : Set Space3}
    (ha : MeasurableSet ann) {u : Sector (2 + n)} (hu : SymmetricSector u)
    {K : Modes 2 → ℂ} (hK : MemLp K 2 (dm 2)) :
    let f (x : Modes n) := regularPairContract K ann u x.1 x.2
    MemLp f 2 (dm n) ∧
      (∫ x, ‖f x‖ ^ 2 ∂dm n) ≤
        (∫ a, ‖K a‖ ^ 2 ∂dm 2) * ∫ z, ‖regularAnnularRaw ann u z.1 z.2‖ ^ 2
          ∂(dm 2).prod (dm n) := by
  let B := ∫ a, ‖K a‖ ^ 2 ∂dm 2
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hb := regularPairFibre_contract
    (hK.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := dm n) (ν := dm 2)))
    (regularPairContract_flip ha hu) (Real.sqrt_nonneg B)
    (ae_of_all _ (fun _ : Modes n => ⟨hK, (Real.sq_sqrt hB).ge⟩))
  dsimp only
  refine ⟨hb.1, ?_⟩
  have hs : MeasurePreserving
      (MeasurableEquiv.prodComm : Modes n × Modes 2 ≃ᵐ Modes 2 × Modes n)
      ((dm n).prod (dm 2)) ((dm 2).prod (dm n)) := Measure.measurePreserving_swap
  rw [← hs.integral_comp' (fun p : Modes 2 × Modes n => ‖regularAnnularRaw ann u p.1 p.2‖ ^ 2)]
  change (∫ x : Modes n, ‖∫ y, K y * regularAnnularRaw ann u y x ∂dm 2‖ ^ 2 ∂dm n) ≤
    B * ∫ p : Modes n × Modes 2, ‖regularAnnularRaw ann u p.2 p.1‖ ^ 2 ∂(dm n).prod (dm 2)
  exact (Real.sq_sqrt hB) ▸ hb.2

/-- Both Bose symmetry and the TT screen are inherited by all surviving legs. -/
theorem regularPairContract_valid {n : ℕ} {ann : Set Space3}
    (ha : MeasurableSet ann) {u : Sector (2 + n)} (hu : SymmetricSector u)
    {K : Modes 2 → ℂ} (hK : MemLp K 2 (dm 2)) :
    SymmetricSector (regularPairContract K ann u) := by
  have hL := (regularPairContract_sq ha hu hK).1
  refine ⟨?_, ?_, ?_⟩
  · intro p
    have hm := Measure.ae_count_iff.mp hL.aestronglyMeasurable.prodMk_right p
    have hi := Measure.ae_count_iff.mp
      ((hL.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).prod_left_ae) p
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hi
  · intro σ
    have h := ((join_preserving 2 n).quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell (2 + n))))
        (ν := (Measure.count : Measure (Spins (2 + n))))).ae (hu.2.1 (regularTailPerm σ))))
    have h' : ∀ᵐ z ∂(dm 2).prod (dm n),
        ∀ i, u ((Removal.join z.1 z.2).1 ∘ regularTailPerm σ) (i ∘ regularTailPerm σ) =
          u (Removal.join z.1 z.2).1 i := h
    filter_upwards [regularPairContract_ae (P := fun a x =>
      ∀ i, u ((Removal.join a x).1 ∘ regularTailPerm σ) (i ∘ regularTailPerm σ) =
        u (Removal.join a x).1 i) h'] with q hq
    intro p
    apply integral_congr_ae
    filter_upwards [hq p] with a ha'
    have he := ha' (Fin.append a.2 p)
    change u ((Fin.append a.1 q) ∘ regularTailPerm σ) ((Fin.append a.2 p) ∘ regularTailPerm σ) =
      u (Fin.append a.1 q) (Fin.append a.2 p) at he
    simp only [regularAnnularRaw, raw, Removal.join, regularAppend_perm, he]
  · have h := ((join_preserving 2 n).quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell (2 + n))))
        (ν := (Measure.count : Measure (Spins (2 + n))))).ae hu.2.2))
    have h' : ∀ᵐ z ∂(dm 2).prod (dm n), ∀ i j, Screen ((Removal.join z.1 z.2).1 j)
        fun b => u (Removal.join z.1 z.2).1 (Function.update i j b) := h
    filter_upwards [regularPairContract_ae (P := fun a x =>
      ∀ i j, Screen ((Removal.join a x).1 j) fun b =>
        u (Removal.join a x).1 (Function.update i j b)) h',
      regularPairContract_rows ha hu] with q hq hqi
    intro p j
    have hscreen : ∀ᵐ a ∂dm 2, Screen (q j) fun b => regularAnnularRaw ann u a
        (q, Function.update p j b) := by
      filter_upwards [hq p] with a ha'
      have hs := ha' (Fin.append a.2 p) (Fin.natAdd 2 j)
      have he (b : Component) :
          Function.update (Fin.append a.2 p) (Fin.natAdd 2 j) b =
            Fin.append a.2 (Function.update p j b) := (regularAppend_update _ _ _ _).symm
      simp only [Removal.join, Fin.append_right, he] at hs
      have hs' := screen_smul (k := q j)
        (Real.sqrt (((2 + n).factorial : ℝ) / n.factorial) : ℂ) hs
      by_cases hm : ∀ i : Fin 2, a.1 i ∈ ann
      · simp only [regularAnnularRaw, ite_eq_left hm, raw, Removal.join]
        exact hs'
      · simp only [regularAnnularRaw, ite_eq_right hm]
        exact screen_zero (q j)
    have hi (b : Component) : Integrable
        (fun a => K a * regularAnnularRaw ann u a (q, Function.update p j b)) (dm 2) :=
      hK.integrable_mul (hqi (Function.update p j b))
    refine ⟨fun i l => ?_, ?_, fun l => ?_⟩
    · apply integral_congr_ae
      exact hscreen.mono fun a ha' => congrArg (K a * ·) (ha'.1 i l)
    · simp only [regularPairContract]
      rw [← integral_finsetSum _ fun i _ => hi (tt i i)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hscreen] with a ha'
      change (∑ i, K a * regularAnnularRaw ann u a (q, Function.update p j (tt i i))) = 0
      rw [← Finset.mul_sum, ha'.2.1, mul_zero]
    · simp only [regularPairContract]
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun i _ => (hi (tt i l)).const_mul _]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hscreen] with a ha'
      simp_rw [← mul_assoc, mul_comm (_ : ℂ) (K a), mul_assoc, ← Finset.mul_sum, ha'.2.2 l, mul_zero]
      rfl

end QG.Scalar.Fields
