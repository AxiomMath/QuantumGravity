import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkEnergyRow
import QG.Boson.Removal.Modes
import QG.Scalar.Scattering.Collision.Occupation.Triple

/-! Removing two hard legs from a symmetric energy-bounded Fock sector. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Boson.Removal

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

private def initialEmbedding (d n : ℕ) : Fin d ↪ Fin (d + n) :=
  ⟨Fin.castAdd n, Fin.castAdd_injective d n⟩

private theorem card_embeddings (d n : ℕ) :
    (Fintype.card (Fin d ↪ Fin (d + n)) : ℝ) = ((d + n).factorial : ℝ) / n.factorial := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, eq_div_iff (by positivity), mul_comm]
  exact_mod_cast (show n.factorial * (d + n).descFactorial d = (d + n).factorial from by
    simpa only [Nat.add_sub_cancel_left] using
      Nat.factorial_mul_descFactorial (Nat.le_add_right d n))


def hardEnergyWave (c : Constants) {r n : ℕ} (i j : Fin r) (u : Sector (r + n))
    (z : Modes n × Modes r) : ℂ :=
  (Real.sqrt (hardEnergyProduct (c.hbar • z.2.1) i j) : ℂ) * u (Boson.Removal.join z.2 z.1).1 (Boson.Removal.join z.2 z.1).2

private def hardDensity (c : Constants) {r m : ℕ} (i j : Fin r) (u : Sector m)
    (e : Fin r ↪ Fin m) (z : Modes m) : ℝ :=
  hardEnergyProduct (c.hbar • z.1) (e i) (e j) * ‖u z.1 z.2‖ ^ 2

private theorem hardDensity_nonneg (c : Constants) {r m : ℕ} (i j : Fin r) (u : Sector m)
    (e : Fin r ↪ Fin m) (z : Modes m) : 0 ≤ hardDensity c i j u e z := by
  unfold hardDensity hardEnergyProduct
  positivity

private theorem hardDensity_integrable {c : Constants} {x : Realized c} {r m : ℕ}
    (i j : Fin r) (u : x.H.E) {D : ℝ} (hD : 0 ≤ D) (hu : boundedEnergy x D u) (e : Fin r ↪ Fin m) :
    Integrable (hardDensity c i j (x.F.wave m u) e) (dm m) := by
  have hv := sector_memLp (x.F.valid m u)
  refine ((hv.integrable_norm_pow (by decide : 2 ≠ 0)).const_mul (D^2)).mono' ?_ ?_
  · have hm : Measurable (fun z : Modes m => hardEnergyProduct (c.hbar • z.1) (e i) (e j)) := by
      unfold hardEnergyProduct
      fun_prop
    exact hm.aestronglyMeasurable.mul (hv.aestronglyMeasurable.norm.pow 2)
  · have h := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell m)))
      (ν := (Measure.count : Measure (Spins m)))).ae ((boundedEnergy_iff D u).mp hu m)
    filter_upwards [h] with z hz
    rw [Real.norm_of_nonneg (hardDensity_nonneg c i j _ e z)]
    by_cases hE : (freeTotal c.hbar z.1).1 ≤ D
    · have he : ∑ l, ‖(c.hbar • z.1) l‖ ≤ D := by
        rw [freeTotal_eq_total c, total, Prod.fst_sum] at hE
        exact hE
      have hb (l : Fin m) : ‖(c.hbar • z.1) l‖ ≤ D :=
        (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ l)).trans he
      unfold hardDensity hardEnergyProduct
      rw [pow_two D]
      gcongr
      exacts [hb _, hb _]
    · simp [hardDensity, hz (lt_of_not_ge hE)]

private theorem hardDensity_integral_eq (c : Constants) {r m : ℕ} (i j : Fin r)
    {u : Sector m} (hu : SymmetricSector u) (e f : Fin r ↪ Fin m) :
    (∫ z, hardDensity c i j u e z ∂dm m) = ∫ z, hardDensity c i j u f z ∂dm m := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e f e.injective f.injective
  rw [← (permModes_preserving σ).integral_comp']
  apply integral_congr_ae
  have hae : ∀ᵐ z : Modes m ∂dm m, ∀ b, u (z.1 ∘ σ) (b ∘ σ) = u z.1 b :=
    Measure.quasiMeasurePreserving_fst.ae (hu.2.1 σ)
  filter_upwards [hae] with z hz
  simp only [permModes_apply, hardDensity, hardEnergyProduct, Pi.smul_apply,
    Function.comp_apply, hσ, hz]

private theorem hardEnergyWave_sq_eq (c : Constants) {r n : ℕ} (i j : Fin r)
    (u : Sector (r + n)) (z : Modes n × Modes r) :
    ‖hardEnergyWave c i j u z‖ ^ 2 =
      hardDensity c i j u (initialEmbedding r n) (Boson.Removal.join z.2 z.1) := by
  have h : 0 ≤ hardEnergyProduct (c.hbar • z.2.1) i j := by unfold hardEnergyProduct; positivity
  simp only [hardEnergyWave, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt h, hardDensity]
  congr 1
  simp only [hardEnergyProduct, Boson.Removal.join, Pi.smul_apply, initialEmbedding,
    Function.Embedding.coeFn_mk, Fin.append_left]

theorem hardEnergyWave_memLp {c : Constants} {x : Realized c} {r n : ℕ}
    (i j : Fin r) (u : x.H.E) {D : ℝ} (hD : 0 ≤ D) (hu : boundedEnergy x D u) :
    MemLp (hardEnergyWave c i j (x.F.wave (r + n) u)) 2 ((dm n).prod (dm r)) := by
  have he := (join_preserving r n).comp
    (Measure.measurePreserving_swap (μ := dm n) (ν := dm r))
  have h₀ := (sector_memLp (x.F.valid (r + n) u)).comp_measurePreserving he
  have hw : Measurable (fun z : Modes n × Modes r =>
      (Real.sqrt (hardEnergyProduct (c.hbar • z.2.1) i j) : ℂ)) := by
    unfold hardEnergyProduct
    fun_prop
  have hm : AEStronglyMeasurable (hardEnergyWave c i j (x.F.wave (r + n) u)) ((dm n).prod (dm r)) :=
    hw.aestronglyMeasurable.mul h₀.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  simp_rw [hardEnergyWave_sq_eq]
  have hi := hardDensity_integrable i j u hD hu (initialEmbedding r n)
  exact (he.integrable_comp hi.aestronglyMeasurable).mpr hi

theorem hardEnergyWave_sq_bound {c : Constants} {x : Realized c} {r n : ℕ} (i j : Fin r)
    (u : x.H.E) {D B : ℝ} (hD : 0 ≤ D) (hu : boundedEnergy x D u)
    (hbound : ∀ k : Shell (r + n), (total k).1 ≤ D →
      (∑ e : Fin r ↪ Fin (r + n), hardEnergyProduct k (e i) (e j)) ≤ B) :
    (((r+n).factorial : ℝ) / n.factorial) *
      (∫ z, ‖hardEnergyWave c i j (x.F.wave (r+n) u) z‖^2 ∂(dm n).prod (dm r)) ≤
      B * (sectorInner (x.F.wave (r+n) u) (x.F.wave (r+n) u)).re := by
  have he := (join_preserving r n).comp
    (Measure.measurePreserving_swap (μ := dm n) (ν := dm r))
  let w := x.F.wave (r + n) u
  have hv := x.F.valid (r + n) u
  let f := hardDensity c i j w
  have hi (e) : Integrable (f e) (dm (r + n)) := hardDensity_integrable i j u hD hu e
  have hp :
      (∫ z, ‖hardEnergyWave c i j w z‖^2 ∂(dm n).prod (dm r)) =
        ∫ z, f (initialEmbedding r n) z ∂dm (r+n) := by
    simp_rw [hardEnergyWave_sq_eq]
    rw [← he.map_eq]
    exact (integral_map he.measurable.aemeasurable (he.map_eq.symm ▸ (hi _).aestronglyMeasurable)).symm
  change _ ≤ B * (sectorInner w w).re
  rw [hp, ← card_embeddings r n]
  calc
    _ = ∑ e : Fin r ↪ Fin (r + n), ∫ z, f e z ∂dm (r+n) := by
      simp_rw [show ∀ e, (∫ z, f e z ∂dm (r+n)) = ∫ z, f (initialEmbedding r n) z ∂dm (r+n)
        from fun e => hardDensity_integral_eq c i j hv e _]
      simp [nsmul_eq_mul]
    _ = ∫ z, ∑ e, f e z ∂dm (r+n) := (integral_finsetSum _ fun e _ => hi e).symm
    _ ≤ ∫ z : Modes (r+n), B * ‖w z.1 z.2‖^2 ∂dm (r+n) := by
      apply integral_mono_ae (integrable_finsetSum _ (fun e _ => hi e))
        (((sector_memLp hv).integrable_norm_pow (by decide)).const_mul B)
      have h := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell (r+n))))
        (ν := (Measure.count : Measure (Spins (r+n))))).ae ((boundedEnergy_iff D u).mp hu (r+n))
      filter_upwards [h] with z hz
      simp only [f, hardDensity, ← Finset.sum_mul]
      by_cases hE : (freeTotal c.hbar z.1).1 ≤ D
      · rw [freeTotal_eq_total c] at hE
        exact mul_le_mul_of_nonneg_right (hbound _ hE) (sq_nonneg _)
      · simp [w, hz (lt_of_not_ge hE)]
    _ = _ := by rw [integral_const_mul, sector_integral_sq hv]

theorem hardEnergyWave_pair_sq_bound {c : Constants} {x : Realized c} (n : ℕ)
    (u : x.H.E) {D : ℝ} (hD : 0 ≤ D) (hu : boundedEnergy x D u) :
    (((2+n).factorial : ℝ) / n.factorial) *
      (∫ z, ‖hardEnergyWave c 0 1 (x.F.wave (2+n) u) z‖^2 ∂(dm n).prod (dm 2)) ≤
      D^2 * (sectorInner (x.F.wave (2+n) u) (x.F.wave (2+n) u)).re := by
  refine hardEnergyWave_sq_bound 0 1 u hD hu ?_
  intro k hk
  simpa only [hardEnergyProduct, Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    using (removal_energy_array_sq_bounds k hk).1

theorem hardEnergyWave_triple_sq_bound {c : Constants} {x : Realized c} (n : ℕ)
    (u : x.H.E) {D : ℝ} (hD : 0 ≤ D) (hu : boundedEnergy x D u) (σ : Equiv.Perm (Fin 3)) :
    (((3+n).factorial : ℝ) / n.factorial) *
      (∫ z, ‖hardEnergyWave c (σ 0) (σ 1) (x.F.wave (3+n) u) z‖^2 ∂(dm n).prod (dm 3)) ≤
      (((n+1 : ℕ) : ℝ) * D^2) * (sectorInner (x.F.wave (3+n) u) (x.F.wave (3+n) u)).re := by
  refine hardEnergyWave_sq_bound (σ 0) (σ 1) u hD hu ?_
  intro k hk
  simpa only [hardEnergyProduct, show 3+n-2 = n+1 by omega] using
    removal_triple_branch_sq_bound k hk σ Finset.univ

end QG.Scalar.Scattering
