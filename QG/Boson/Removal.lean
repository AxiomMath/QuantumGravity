import QG.Boson.Removal.Modes
import Mathlib.Data.Fintype.CardEmbedding

noncomputable section
open Filter MeasureTheory
namespace QG.Boson.Removal
open ScalarModel

private theorem J_measurable {n : ℕ} {ω : Space3 → ℝ} (hm : Measurable ω) :
    Measurable (J ω : Modes n → ℝ) := by
  unfold J
  refine measurable_const.add (Finset.measurable_sum _ fun i _ => ?_)
  exact hm.comp ((measurable_pi_apply i).comp measurable_fst)

private theorem one_le_J {n : ℕ} {ω : Space3 → ℝ} (hω : ∀ k, 0 ≤ ω k) (x : Modes n) :
    1 ≤ J ω x := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hω (x.1 i))

private theorem weight_measurable {d n : ℕ} {ω : Space3 → ℝ} (hm : Measurable ω) :
    Measurable (Function.uncurry (@weight ω d n)) := by
  change Measurable (fun p : Modes d × Modes n =>
    Real.sqrt ((∏ i, min 1 (ω (p.1.1 i))) / J ω p.2 ^ d))
  have hn : Measurable fun p : Modes d × Modes n => ∏ i, min 1 (ω (p.1.1 i)) :=
    Finset.measurable_prod _ fun i _ =>
      measurable_const.min (hm.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)))
  exact Real.continuous_sqrt.measurable.comp
    (hn.div (((J_measurable hm).comp measurable_snd).pow_const d))

private theorem prod_min_nonneg {d : ℕ} {ω : Space3 → ℝ} (hω : ∀ k, 0 ≤ ω k) (a : Modes d) :
    0 ≤ ∏ i, min 1 (ω (a.1 i)) :=
  Finset.prod_nonneg fun i _ => le_min zero_le_one (hω (a.1 i))

private theorem prod_min_le_one {d : ℕ} {ω : Space3 → ℝ} (hω : ∀ k, 0 ≤ ω k) (a : Modes d) :
    (∏ i, min 1 (ω (a.1 i))) ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => le_min zero_le_one (hω (a.1 i))) (fun _ _ => min_le_left _ _)

private theorem weight_le_one {d n : ℕ} {ω : Space3 → ℝ} (hω : ∀ k, 0 ≤ ω k)
    (a : Modes d) (x : Modes n) : weight ω a x ≤ 1 := by
  have hj := one_le_pow₀ (one_le_J hω x) (n := d)
  unfold weight
  apply Real.sqrt_le_one.mpr
  rw [div_le_iff₀ (zero_lt_one.trans_le hj), one_mul]
  exact (prod_min_le_one hω a).trans hj

/-- Weighted removal of finitely many modes is square-integrable on the joint measure. -/
theorem weighted_removal_memLp {d n : ℕ} {ω : Space3 → ℝ} (hω : ∀ k, 0 ≤ ω k)
    (hm : Measurable ω) {u : Sector (d + n)} (hu : SymmetricSector u) :
    MemLp (fun p : Modes d × Modes n => (weight ω p.1 p.2 : ℂ) * raw u p.1 p.2)
      2 ((dm d).prod (dm n)) := by
  have hr : MemLp (Function.uncurry (@raw d n u)) 2 ((dm d).prod (dm n)) :=
    ((sector_memLp hu).comp_measurePreserving (join_preserving d n)).const_mul _
  refine hr.mono ?_ (ae_of_all _ fun p => ?_)
  · exact (Complex.continuous_ofReal.measurable.comp (weight_measurable hm)).aestronglyMeasurable.mul
      hr.aestronglyMeasurable
  · have hw : 0 ≤ weight ω p.1 p.2 := Real.sqrt_nonneg _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one hω p.1 p.2)

private def permModes {n : ℕ} (σ : Equiv.Perm (Fin n)) : Modes n ≃ᵐ Modes n :=
  (MeasurableEquiv.piCongrLeft (fun _ => Space3) σ.symm).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ => Component) σ.symm)

private theorem permModes_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Modes n) :
    permModes σ x = (x.1 ∘ σ, x.2 ∘ σ) := by
  have h (α : Type) [MeasurableSpace α] (y : Fin n → α) :
      (MeasurableEquiv.piCongrLeft (fun _ => α) σ.symm) y = y ∘ σ := by
    funext i
    calc
      _ = (MeasurableEquiv.piCongrLeft (fun _ => α) σ.symm) y (σ.symm (σ i)) := by
        rw [Equiv.symm_apply_apply]
      _ = y (σ i) := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => α) σ.symm y (σ i)
  exact Prod.ext (h Space3 x.1) (h Component x.2)

private theorem permModes_preserving {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (permModes σ) (dm n) (dm n) := by
  have hk := volume_measurePreserving_piCongrLeft (fun _ : Fin n => Space3) σ.symm
  let e := MeasurableEquiv.piCongrLeft (fun _ => Component) σ.symm
  have hs : MeasurePreserving e (Measure.count : Measure (Spins n)) Measure.count := by
    refine ⟨e.measurable, Measure.ext_of_singleton fun a => ?_⟩
    rw [e.map_apply, show (e ⁻¹' {a}) = {e.symm a} by
      ext b
      exact e.toEquiv.eq_symm_apply.symm]
    simp
  exact hk.prod hs

private def share {n : ℕ} (ω : Space3 → ℝ) (x : Modes n) (i : Fin n) : ℝ :=
  min 1 (ω (x.1 i)) / J (fun k => min 1 (ω k)) x

private theorem share_nonneg {n : ℕ} {ω : Space3 → ℝ} (hω : ∀ k, 0 ≤ ω k)
    (x : Modes n) (i : Fin n) : 0 ≤ share ω x i :=
  div_nonneg (le_min zero_le_one (hω (x.1 i)))
    (zero_le_one.trans (one_le_J (fun k => le_min zero_le_one (hω k)) x))

private theorem sum_share_le_one {n : ℕ} {ω : Space3 → ℝ} (hω : ∀ k, 0 ≤ ω k)
    (x : Modes n) : (∑ i, share ω x i) ≤ 1 := by
  simp only [share, ← Finset.sum_div]
  rw [div_le_iff₀ (zero_lt_one.trans_le (one_le_J (fun k => le_min zero_le_one (hω k)) x)),
    one_mul, J]
  exact le_add_of_nonneg_left zero_le_one

private theorem share_le_one {n : ℕ} {ω : Space3 → ℝ} (hω : ∀ k, 0 ≤ ω k)
    (x : Modes n) (i : Fin n) : share ω x i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => share_nonneg hω x j) (Finset.mem_univ i)).trans
    (sum_share_le_one hω x)

private theorem share_measurable {n : ℕ} {ω : Space3 → ℝ} (hm : Measurable ω) (i : Fin n) :
    Measurable (fun x : Modes n => share ω x i) := by
  unfold share
  exact (measurable_const.min (hm.comp ((measurable_pi_apply i).comp measurable_fst))).div
    (J_measurable (measurable_const.min hm))

private theorem share_perm {n : ℕ} (ω : Space3 → ℝ) (σ : Equiv.Perm (Fin n)) (x : Modes n) (i : Fin n) :
    share ω (permModes σ x) i = share ω x (σ i) := by
  rw [permModes_apply]
  simp only [share, Function.comp_apply, J]
  rw [Equiv.sum_comp σ (fun j => min 1 (ω (x.1 j)))]

private def normalizedDensity {d n : ℕ} (ω : Space3 → ℝ) (u : Sector n)
    (e : Fin d ↪ Fin n) (x : Modes n) : ℝ :=
  (∏ i, share ω x (e i)) * ‖u x.1 x.2‖ ^ 2

private theorem normalizedDensity_integrable {d n : ℕ} {ω : Space3 → ℝ} (hω : ∀ k, 0 ≤ ω k)
    (hm : Measurable ω) {u : Sector n} (hu : SymmetricSector u) (e : Fin d ↪ Fin n) :
    Integrable (normalizedDensity ω u e) (dm n) := by
  refine ((sector_memLp hu).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).mono' ?_ ?_
  · exact (Finset.measurable_prod _ fun i _ => share_measurable hm (e i)).aestronglyMeasurable.mul
      ((sector_memLp hu).aestronglyMeasurable.norm.pow 2)
  · refine ae_of_all _ fun x => ?_
    have h₁ : 0 ≤ ∏ i, share ω x (e i) := Finset.prod_nonneg fun _ _ => share_nonneg hω _ _
    have h₂ : (∏ i, share ω x (e i)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => share_nonneg hω _ _) (fun _ _ => share_le_one hω _ _)
    change ‖normalizedDensity ω u e x‖ ≤ ‖u x.1 x.2‖ ^ 2
    rw [normalizedDensity, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₁ (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) h₂

private theorem integrals_normalizedDensity_eq {d n : ℕ} {ω : Space3 → ℝ}
    {u : Sector n} (hu : SymmetricSector u) (e f : Fin d ↪ Fin n) :
    (∫ x, normalizedDensity ω u e x ∂dm n) = ∫ x, normalizedDensity ω u f x ∂dm n := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e f e.injective f.injective
  rw [← (permModes_preserving σ).integral_comp']
  apply integral_congr_ae
  have hae : ∀ᵐ x : Modes n ∂dm n, ∀ i, u (x.1 ∘ σ) (i ∘ σ) = u x.1 i :=
    Measure.quasiMeasurePreserving_fst.ae (hu.2.1 σ)
  filter_upwards [hae] with x hx
  simp only [normalizedDensity, share_perm, hσ]
  rw [permModes_apply, hx x.2]

private theorem sum_normalizedDensity_le {d n : ℕ} {ω : Space3 → ℝ} (hω : ∀ k, 0 ≤ ω k)
    (u : Sector n) (x : Modes n) :
    (∑ e : Fin d ↪ Fin n, normalizedDensity ω u e x) ≤ ‖u x.1 x.2‖ ^ 2 := by
  classical
  simp only [normalizedDensity, ← Finset.sum_mul]
  apply mul_le_of_le_one_left (sq_nonneg _)
  calc
    _ ≤ ∑ f : Fin d → Fin n, ∏ i, share ω x (f i) :=
      Finset.sum_le_sum_of_injOn (fun e : Fin d ↪ Fin n => (e : Fin d → Fin n))
        (DFunLike.coe_injective.injOn) (Finset.subset_univ _) (fun _ _ => le_rfl)
        (fun _ _ _ => Finset.prod_nonneg fun _ _ => share_nonneg hω _ _)
    _ = (∑ i, share ω x i) ^ d := (Fintype.sum_pow _ _).symm
    _ ≤ 1 := pow_le_one₀ (Finset.sum_nonneg fun _ _ => share_nonneg hω _ _)
      (sum_share_le_one hω x)

private def initialEmbedding (d n : ℕ) : Fin d ↪ Fin (d + n) :=
  ⟨Fin.castAdd n, Fin.castAdd_injective d n⟩

private theorem card_embeddings (d n : ℕ) :
    (Fintype.card (Fin d ↪ Fin (d + n)) : ℝ) = ((d + n).factorial : ℝ) / n.factorial := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, eq_div_iff (by positivity), mul_comm]
  exact_mod_cast (show n.factorial * (d + n).descFactorial d = (d + n).factorial from by
    simpa only [Nat.add_sub_cancel_left] using
      Nat.factorial_mul_descFactorial (Nat.le_add_right d n))

private theorem factorial_mul_integral_le {d n : ℕ} {ω : Space3 → ℝ}
    (hω : ∀ k, 0 ≤ ω k) (hm : Measurable ω) {u : Sector (d + n)} (hu : SymmetricSector u) :
    ((d + n).factorial : ℝ) / n.factorial *
      (∫ x, normalizedDensity ω u (initialEmbedding d n) x ∂dm (d + n)) ≤
      (sectorInner u u).re := by
  classical
  rw [← card_embeddings d n]
  calc
    _ = ∑ e : Fin d ↪ Fin (d + n), ∫ x, normalizedDensity ω u e x ∂dm (d + n) := by
      simp_rw [integrals_normalizedDensity_eq hu _ (initialEmbedding d n)]
      simp [nsmul_eq_mul]
    _ = ∫ x, ∑ e : Fin d ↪ Fin (d + n), normalizedDensity ω u e x ∂dm (d + n) :=
      (integral_finsetSum _ fun e _ => normalizedDensity_integrable hω hm hu e).symm
    _ ≤ ∫ x : Modes (d + n), ‖u x.1 x.2‖ ^ 2 ∂dm (d + n) :=
      integral_mono (integrable_finsetSum _ fun e _ => normalizedDensity_integrable hω hm hu e)
        ((sector_memLp hu).integrable_norm_pow (by decide)) (sum_normalizedDensity_le hω u)
    _ = _ := sector_integral_sq hu

private theorem J_join_min_le {d n : ℕ} {ω : Space3 → ℝ} (hω : ∀ k, 0 ≤ ω k)
    (a : Modes d) (x : Modes n) :
    J (fun k => min 1 (ω k)) (join a x) ≤ ((d : ℝ) + 1) * J ω x := by
  simp only [J, join, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have ha : (∑ i, min 1 (ω (a.1 i))) ≤ (d : ℝ) := calc
    _ ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun _ _ => min_le_left _ _
    _ = _ := by simp
  have hx : (∑ i, min 1 (ω (x.1 i))) ≤ ∑ i, ω (x.1 i) :=
    Finset.sum_le_sum fun _ _ => min_le_right _ _
  have hd : 0 ≤ (d : ℝ) * ∑ i, ω (x.1 i) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hω (x.1 i))
  nlinarith

private theorem removal_pointwise_le {d n : ℕ} {ω : Space3 → ℝ} (hω : ∀ k, 0 ≤ ω k)
    (u : Sector (d + n)) (p : Modes d × Modes n) :
    ‖(weight ω p.1 p.2 : ℂ) * raw u p.1 p.2‖ ^ 2 ≤
      (((d : ℝ) + 1) ^ d * (((d + n).factorial : ℝ) / n.factorial)) *
        normalizedDensity ω u (initialEmbedding d n) (join p.1 p.2) := by
  let r (k : Space3) := min 1 (ω k)
  let N := ∏ i, r (p.1.1 i)
  let F := ((d + n).factorial : ℝ) / n.factorial
  let A := J ω p.2
  let B := J r (join p.1 p.2)
  let U := ‖u (join p.1 p.2).1 (join p.1 p.2).2‖ ^ 2
  have hN : 0 ≤ N := prod_min_nonneg hω _
  have hA : 0 < A := zero_lt_one.trans_le (one_le_J hω _)
  have hB : 0 < B := zero_lt_one.trans_le (one_le_J (fun k => le_min zero_le_one (hω k)) _)
  have hB_le : B ≤ ((d : ℝ) + 1) * A := J_join_min_le hω _ _
  have hstep : N / A ^ d ≤ ((d : ℝ) + 1) ^ d * (N / B ^ d) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hA _) (pow_pos hB _)]
    calc
      _ ≤ N * ((((d : ℝ) + 1) * A) ^ d) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB.le hB_le d) hN
      _ = _ := by rw [mul_pow]; ring
  have hleft : ‖(weight ω p.1 p.2 : ℂ) * raw u p.1 p.2‖ ^ 2 = N / A ^ d * (F * U) := by
    simp only [raw, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), weight]
    change (Real.sqrt (N / A ^ d)) ^ 2 * ((Real.sqrt F) ^ 2 * U) = _
    rw [Real.sq_sqrt (div_nonneg hN (pow_nonneg hA.le _)), Real.sq_sqrt (by dsimp [F]; positivity)]
  have hright : normalizedDensity ω u (initialEmbedding d n) (join p.1 p.2) = N / B ^ d * U := by
    unfold normalizedDensity
    simp only [share, initialEmbedding, Function.Embedding.coeFn_mk, join, Fin.append_left,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [hleft, hright]
  calc
    _ ≤ (((d : ℝ) + 1) ^ d * (N / B ^ d)) * (F * U) :=
      mul_le_mul_of_nonneg_right hstep (by dsimp [F, U]; positivity)
    _ = _ := by
      change _ = (((d : ℝ) + 1) ^ d * F) * (N / B ^ d * U)
      ring

/-- The squared weighted-removal norm is bounded by ((d+1)^d) times the squared sector norm. -/
theorem weighted_removal_integral_sq {d n : ℕ} {ω : Space3 → ℝ} (hω : ∀ k, 0 ≤ ω k)
    (hm : Measurable ω) {u : Sector (d + n)} (hu : SymmetricSector u) :
    (∫ p : Modes d × Modes n, ‖(weight ω p.1 p.2 : ℂ) * raw u p.1 p.2‖ ^ 2 ∂(dm d).prod (dm n)) ≤
      ((d : ℝ) + 1) ^ d * (sectorInner u u).re := by
  let C := ((d : ℝ) + 1) ^ d
  let F := ((d + n).factorial : ℝ) / n.factorial
  let G := normalizedDensity ω u (initialEmbedding d n)
  have he : MeasurePreserving (joinEquiv d n) ((dm d).prod (dm n)) (dm (d + n)) := by
    simpa only [funext (joinEquiv_apply (d := d) (n := n)), Function.uncurry_def] using join_preserving d n
  have hg : Integrable G (dm (d + n)) := normalizedDensity_integrable hω hm hu _
  calc
    _ ≤ ∫ p : Modes d × Modes n, (C * F) * G (joinEquiv d n p) ∂(dm d).prod (dm n) := by
      refine integral_mono ((weighted_removal_memLp hω hm hu).integrable_norm_pow (by decide))
        ((he.integrable_comp_emb (joinEquiv d n).measurableEmbedding).2 (hg.const_mul _)) ?_
      intro p
      simpa only [joinEquiv_apply] using removal_pointwise_le hω u p
    _ = C * (F * ∫ x, G x ∂dm (d + n)) := by
      rw [integral_const_mul, he.integral_comp' G, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (factorial_mul_integral_le hω hm hu) (by dsimp [C]; positivity)

theorem weighted_removal_bound {d n : ℕ} (hd : d ≤ 2) {ω : Space3 → ℝ}
    (hω : ∀ k, 0 ≤ ω k) (hm : Measurable ω) {u : Sector (d + n)} (hu : SymmetricSector u) :
    MemLp (fun p : Modes d × Modes n => (weight ω p.1 p.2 : ℂ) * raw u p.1 p.2)
      2 ((dm d).prod (dm n)) ∧
    (∫ p : Modes d × Modes n, ‖(weight ω p.1 p.2 : ℂ) * raw u p.1 p.2‖ ^ 2 ∂(dm d).prod (dm n)) ≤
      9 * (sectorInner u u).re := by
  have hn : 0 ≤ (sectorInner u u).re := by
    rw [← sector_integral_sq hu]
    exact integral_nonneg fun _ => sq_nonneg _
  refine ⟨weighted_removal_memLp hω hm hu, (weighted_removal_integral_sq hω hm hu).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ hn
  interval_cases d <;> norm_num

end QG.Boson.Removal
