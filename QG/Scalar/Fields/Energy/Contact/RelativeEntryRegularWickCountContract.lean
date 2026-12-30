import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairFourier
import QG.Boson.Removal.Modes

/-! Contraction of removed momentum and spin coordinates in a screened Bose sector. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

/-- Contract `d` removed modes with the Fock normalization on the original
survivor measure. -/
def relativeEntry_countContract {d n : ℕ} (K : Modes d → ℂ)
    (u : Sector (d + n)) : Sector n :=
  fun q p => ∫ a, K a * raw u a (q, p) ∂dm d

private theorem count_raw_memLp {d n : ℕ} {u : Sector (d + n)}
    (hu : SymmetricSector u) :
    MemLp (fun p : Modes d × Modes n => raw u p.1 p.2) 2 ((dm d).prod (dm n)) :=
  ((sector_memLp hu).comp_measurePreserving (join_preserving d n)).const_mul _

private theorem countContract_ae {d n : ℕ} {P : Modes d → Modes n → Prop}
    (h : ∀ᵐ z ∂(dm d).prod (dm n), P z.1 z.2) :
    ∀ᵐ q : Shell n ∂volume, ∀ p : Spins n, ∀ᵐ a ∂dm d, P a (q, p) := by
  have ht := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  have hq := Measure.ae_ae_of_ae_prod ht
  filter_upwards [hq] with q hq
  exact Measure.ae_count_iff.mp hq

set_option maxHeartbeats 1200000 in
private theorem countContract_flip {d n : ℕ}
    {u : Sector (d + n)} (hu : SymmetricSector u) :
    MemLp (fun p : Modes n × Modes d => raw u p.2 p.1) 2 ((dm n).prod (dm d)) := by
  let e : Modes n × Modes d ≃ᵐ Modes d × Modes n := MeasurableEquiv.prodComm
  have he : MeasurePreserving e ((dm n).prod (dm d)) ((dm d).prod (dm n)) :=
    Measure.measurePreserving_swap
  exact (count_raw_memLp (d := d) (n := n) hu).comp_measurePreserving he

private theorem countContract_rows {d n : ℕ}
    {u : Sector (d + n)} (hu : SymmetricSector u) :
    ∀ᵐ q : Shell n ∂volume, ∀ p : Spins n,
      MemLp (fun a => raw u a (q, p)) 2 (dm d) := by
  have h := countContract_flip hu
  have hs : ∀ᵐ x : Modes n ∂dm n, MemLp (fun a => raw u a x) 2 (dm d) := by
    filter_upwards [h.aestronglyMeasurable.prodMk_left,
      (h.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).prod_right_ae] with x hm hi
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hi
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with q hq
  exact Measure.ae_count_iff.mp hq

private def countTailPerm {d n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (d + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin d)) σ).trans finSumFinEquiv)

private theorem countAppend_perm {X : Type*} {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (a : Fin d → X) (q : Fin n → X) :
    Fin.append a (q ∘ σ) = Fin.append a q ∘ countTailPerm (d := d) σ := by
  funext i
  obtain ⟨l, rfl⟩ := (finSumFinEquiv : Fin d ⊕ Fin n ≃ Fin (d + n)).surjective i
  cases l <;> simp [countTailPerm]

private theorem countAppend_update {X : Type*} {d n : ℕ} (a : Fin d → X)
    (p : Fin n → X) (j : Fin n) (b : X) :
    Fin.append a (Function.update p j b) =
      Function.update (Fin.append a p) (Fin.natAdd d j) b := by
  funext i
  refine Fin.addCases (motive := fun k =>
    Fin.append a (Function.update p j b) k =
      Function.update (Fin.append a p) (Fin.natAdd d j) b k) ?_ ?_ i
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
      exact fun he => hk (Fin.natAdd_injective n d he)

/-- The contraction squares are bounded in the full surviving measure. -/
theorem relativeEntry_countContract_sq {d n : ℕ}
    {u : Sector (d + n)} (hu : SymmetricSector u)
    {K : Modes d → ℂ} (hK : MemLp K 2 (dm d)) :
    let f (x : Modes n) := relativeEntry_countContract K u x.1 x.2
    MemLp f 2 (dm n) ∧
      (∫ x, ‖f x‖ ^ 2 ∂dm n) ≤
        (∫ a, ‖K a‖ ^ 2 ∂dm d) * ∫ z, ‖raw u z.1 z.2‖ ^ 2
          ∂(dm d).prod (dm n) := by
  let B := ∫ a, ‖K a‖ ^ 2 ∂dm d
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hb := regularPairFibre_contract
    (hK.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := dm n) (ν := dm d)))
    (countContract_flip hu) (Real.sqrt_nonneg B)
    (ae_of_all _ (fun _ : Modes n => ⟨hK, (Real.sq_sqrt hB).ge⟩))
  dsimp only
  refine ⟨hb.1, ?_⟩
  have hs : MeasurePreserving
      (MeasurableEquiv.prodComm : Modes n × Modes d ≃ᵐ Modes d × Modes n)
      ((dm n).prod (dm d)) ((dm d).prod (dm n)) := Measure.measurePreserving_swap
  rw [← hs.integral_comp' (fun p : Modes d × Modes n => ‖raw u p.1 p.2‖ ^ 2)]
  change (∫ x : Modes n, ‖∫ y, K y * raw u y x ∂dm d‖ ^ 2 ∂dm n) ≤
    B * ∫ p : Modes n × Modes d, ‖raw u p.2 p.1‖ ^ 2 ∂(dm n).prod (dm d)
  exact (Real.sq_sqrt hB) ▸ hb.2

/-- Both Bose symmetry and the TT screen are inherited by all surviving legs. -/
theorem relativeEntry_countContract_valid {d n : ℕ}
    {u : Sector (d + n)} (hu : SymmetricSector u)
    {K : Modes d → ℂ} (hK : MemLp K 2 (dm d)) :
    SymmetricSector (relativeEntry_countContract K u) := by
  have hL := (relativeEntry_countContract_sq hu hK).1
  refine ⟨?_, ?_, ?_⟩
  · intro p
    have hm := Measure.ae_count_iff.mp hL.aestronglyMeasurable.prodMk_right p
    have hi := Measure.ae_count_iff.mp
      ((hL.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).prod_left_ae) p
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hi
  · intro σ
    have h := ((join_preserving d n).quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell (d + n))))
        (ν := (Measure.count : Measure (Spins (d + n))))).ae (hu.2.1 (countTailPerm (d := d) σ))))
    have h' : ∀ᵐ z ∂(dm d).prod (dm n),
        ∀ i, u ((Removal.join z.1 z.2).1 ∘ countTailPerm (d := d) σ) (i ∘ countTailPerm (d := d) σ) =
          u (Removal.join z.1 z.2).1 i := h
    filter_upwards [countContract_ae (P := fun a x =>
      ∀ i, u ((Removal.join a x).1 ∘ countTailPerm (d := d) σ) (i ∘ countTailPerm (d := d) σ) =
        u (Removal.join a x).1 i) h'] with q hq
    intro p
    apply integral_congr_ae
    filter_upwards [hq p] with a ha'
    have he := ha' (Fin.append a.2 p)
    change u ((Fin.append a.1 q) ∘ countTailPerm (d := d) σ) ((Fin.append a.2 p) ∘ countTailPerm (d := d) σ) =
      u (Fin.append a.1 q) (Fin.append a.2 p) at he
    simp only [raw, Removal.join, countAppend_perm, he]
  · have h := ((join_preserving d n).quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell (d + n))))
        (ν := (Measure.count : Measure (Spins (d + n))))).ae hu.2.2))
    have h' : ∀ᵐ z ∂(dm d).prod (dm n), ∀ i j, Screen ((Removal.join z.1 z.2).1 j)
        fun b => u (Removal.join z.1 z.2).1 (Function.update i j b) := h
    filter_upwards [countContract_ae (P := fun a x =>
      ∀ i j, Screen ((Removal.join a x).1 j) fun b =>
        u (Removal.join a x).1 (Function.update i j b)) h',
      countContract_rows hu] with q hq hqi
    intro p j
    have hscreen : ∀ᵐ a ∂dm d, Screen (q j) fun b => raw u a
        (q, Function.update p j b) := by
      filter_upwards [hq p] with a ha'
      have hs := ha' (Fin.append a.2 p) (Fin.natAdd d j)
      have he (b : Component) :
          Function.update (Fin.append a.2 p) (Fin.natAdd d j) b =
            Fin.append a.2 (Function.update p j b) := (countAppend_update _ _ _ _).symm
      simp only [Removal.join, Fin.append_right, he] at hs
      have hs' := screen_smul (k := q j)
        (Real.sqrt (((d + n).factorial : ℝ) / n.factorial) : ℂ) hs
      exact hs'
    have hi (b : Component) : Integrable
        (fun a => K a * raw u a (q, Function.update p j b)) (dm d) :=
      hK.integrable_mul (hqi (Function.update p j b))
    refine ⟨fun i l => ?_, ?_, fun l => ?_⟩
    · apply integral_congr_ae
      exact hscreen.mono fun a ha' => congrArg (K a * ·) (ha'.1 i l)
    · simp only [relativeEntry_countContract]
      rw [← integral_finsetSum _ fun i _ => hi (tt i i)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hscreen] with a ha'
      change (∑ i, K a * raw u a (q, Function.update p j (tt i i))) = 0
      rw [← Finset.mul_sum, ha'.2.1, mul_zero]
    · simp only [relativeEntry_countContract]
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun i _ => (hi (tt i l)).const_mul _]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hscreen] with a ha'
      simp_rw [← mul_assoc, mul_comm (_ : ℂ) (K a), mul_assoc, ← Finset.mul_sum, ha'.2.2 l, mul_zero]
      rfl

end QG.Scalar.Fields
