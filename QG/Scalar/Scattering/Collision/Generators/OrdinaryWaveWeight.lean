import QG.Scalar.Scattering.Collision.Generators.OrdinaryEnergy
import QG.Boson.Removal.Modes
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkWaveWeight

/-! Removing every active leg from a symmetric energy-bounded Fock sector. -/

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


def activeEnergyWave (c : Constants) {r n : ℕ} (u : Sector (r + n))
    (z : Modes n × Modes r) : ℂ :=
  (Real.sqrt (activeEnergyProduct (c.hbar • z.2.1)) : ℂ) *
    u (Boson.Removal.join z.2 z.1).1 (Boson.Removal.join z.2 z.1).2

private def activeDensity (c : Constants) {r m : ℕ} (u : Sector m)
    (e : Fin r ↪ Fin m) (z : Modes m) : ℝ :=
  activeEnergyProduct ((c.hbar • z.1) ∘ e) * ‖u z.1 z.2‖ ^ 2

private theorem activeDensity_nonneg (c : Constants) {r m : ℕ} (u : Sector m)
    (e : Fin r ↪ Fin m) (z : Modes m) : 0 ≤ activeDensity c u e z := by
  exact mul_nonneg (activeEnergyProduct_nonneg _) (sq_nonneg _)

private theorem activeDensity_integrable {c : Constants} {x : Realized c} {r m : ℕ}
    (u : x.H.E) {D : ℝ} (_hD : 0 ≤ D) (hu : boundedEnergy x D u) (e : Fin r ↪ Fin m) :
    Integrable (activeDensity c (x.F.wave m u) e) (dm m) := by
  have hv := sector_memLp (x.F.valid m u)
  refine ((hv.integrable_norm_pow (by decide : 2 ≠ 0)).const_mul (D^r)).mono' ?_ ?_
  · have hm : Measurable (fun z : Modes m => activeEnergyProduct ((c.hbar • z.1) ∘ e)) := by
      exact continuous_activeEnergyProduct.measurable.comp (by fun_prop)
    exact hm.aestronglyMeasurable.mul (hv.aestronglyMeasurable.norm.pow 2)
  · have h := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell m)))
      (ν := (Measure.count : Measure (Spins m)))).ae ((boundedEnergy_iff D u).mp hu m)
    filter_upwards [h] with z hz
    rw [Real.norm_of_nonneg (activeDensity_nonneg c _ e z)]
    by_cases hE : (freeTotal c.hbar z.1).1 ≤ D
    · have he : ∑ l, ‖(c.hbar • z.1) l‖ ≤ D := by
        rw [freeTotal_eq_total c, total, Prod.fst_sum] at hE
        exact hE
      have hb (l : Fin m) : ‖(c.hbar • z.1) l‖ ≤ D :=
        (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ l)).trans he
      unfold activeDensity
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      unfold activeEnergyProduct
      have hpow : (∏ _ : Fin r, D) = D^r := by simp
      rw [← hpow]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hb (e i))
    · simp [activeDensity, hz (lt_of_not_ge hE)]

private theorem activeDensity_integral_eq (c : Constants) {r m : ℕ}
    {u : Sector m} (hu : SymmetricSector u) (e f : Fin r ↪ Fin m) :
    (∫ z, activeDensity c u e z ∂dm m) = ∫ z, activeDensity c u f z ∂dm m := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e f e.injective f.injective
  rw [← (permModes_preserving σ).integral_comp']
  apply integral_congr_ae
  have hae : ∀ᵐ z : Modes m ∂dm m, ∀ b, u (z.1 ∘ σ) (b ∘ σ) = u z.1 b :=
    Measure.quasiMeasurePreserving_fst.ae (hu.2.1 σ)
  filter_upwards [hae] with z hz
  simp only [permModes_apply, activeDensity, activeEnergyProduct, Pi.smul_apply,
    Function.comp_apply, hσ, hz]

private theorem activeEnergyWave_sq_eq (c : Constants) {r n : ℕ}
    (u : Sector (r + n)) (z : Modes n × Modes r) :
    ‖activeEnergyWave c u z‖ ^ 2 =
      activeDensity c u (initialEmbedding r n) (Boson.Removal.join z.2 z.1) := by
  have h := activeEnergyProduct_nonneg (c.hbar • z.2.1)
  simp only [activeEnergyWave, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt h, activeDensity]
  congr 1
  simp only [activeEnergyProduct, Boson.Removal.join, initialEmbedding,
    Function.Embedding.coeFn_mk, Function.comp_apply, Pi.smul_apply, Fin.append_left]

theorem activeEnergyWave_memLp {c : Constants} {x : Realized c} {r n : ℕ}
    (u : x.H.E) {D : ℝ} (hD : 0 ≤ D) (hu : boundedEnergy x D u) :
    MemLp (activeEnergyWave c (x.F.wave (r + n) u)) 2 ((dm n).prod (dm r)) := by
  have he := (join_preserving r n).comp
    (Measure.measurePreserving_swap (μ := dm n) (ν := dm r))
  have h₀ := (sector_memLp (x.F.valid (r + n) u)).comp_measurePreserving he
  have hw : Measurable (fun z : Modes n × Modes r =>
      (Real.sqrt (activeEnergyProduct (c.hbar • z.2.1)) : ℂ)) := by
    exact Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
      (continuous_activeEnergyProduct.measurable.comp (by fun_prop)))
  have hm : AEStronglyMeasurable (activeEnergyWave c (x.F.wave (r + n) u)) ((dm n).prod (dm r)) :=
    hw.aestronglyMeasurable.mul h₀.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  simp_rw [activeEnergyWave_sq_eq]
  have hi := activeDensity_integrable u hD hu (initialEmbedding r n)
  exact (he.integrable_comp hi.aestronglyMeasurable).mpr hi

theorem activeEnergyWave_sq_bound {c : Constants} {x : Realized c} {r n : ℕ}
    (u : x.H.E) {D : ℝ} (hD : 0 ≤ D) (hu : boundedEnergy x D u) :
    (((r+n).factorial : ℝ) / n.factorial) *
      (∫ z, ‖activeEnergyWave c (x.F.wave (r+n) u) z‖^2 ∂(dm n).prod (dm r)) ≤
      D^r * (sectorInner (x.F.wave (r+n) u) (x.F.wave (r+n) u)).re := by
  have he := (join_preserving r n).comp
    (Measure.measurePreserving_swap (μ := dm n) (ν := dm r))
  let w := x.F.wave (r + n) u
  have hv := x.F.valid (r + n) u
  let f := activeDensity (r := r) c w
  have hi (e) : Integrable (f e) (dm (r + n)) := activeDensity_integrable u hD hu e
  have hp :
      (∫ z, ‖activeEnergyWave c w z‖^2 ∂(dm n).prod (dm r)) =
        ∫ z, f (initialEmbedding r n) z ∂dm (r+n) := by
    simp_rw [activeEnergyWave_sq_eq]
    rw [← he.map_eq]
    exact (integral_map he.measurable.aemeasurable (he.map_eq.symm ▸ (hi _).aestronglyMeasurable)).symm
  change _ ≤ D^r * (sectorInner w w).re
  rw [hp, ← card_embeddings r n]
  calc
    _ = ∑ e : Fin r ↪ Fin (r + n), ∫ z, f e z ∂dm (r+n) := by
      simp_rw [show ∀ e, (∫ z, f e z ∂dm (r+n)) = ∫ z, f (initialEmbedding r n) z ∂dm (r+n)
        from fun e => activeDensity_integral_eq c hv e _]
      simp [nsmul_eq_mul]
    _ = ∫ z, ∑ e, f e z ∂dm (r+n) := (integral_finsetSum _ fun e _ => hi e).symm
    _ ≤ ∫ z : Modes (r+n), D^r * ‖w z.1 z.2‖^2 ∂dm (r+n) := by
      apply integral_mono_ae (integrable_finsetSum _ (fun e _ => hi e))
        (((sector_memLp hv).integrable_norm_pow (by decide)).const_mul (D^r))
      have h := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell (r+n))))
        (ν := (Measure.count : Measure (Spins (r+n))))).ae ((boundedEnergy_iff D u).mp hu (r+n))
      filter_upwards [h] with z hz
      simp only [f, activeDensity, ← Finset.sum_mul]
      by_cases hE : (freeTotal c.hbar z.1).1 ≤ D
      · rw [freeTotal_eq_total c] at hE
        have henergy : 0 ≤ (total (c.hbar • z.1)).1 := by
          simp only [total, Prod.fst_sum, nullVec]
          positivity
        exact mul_le_mul_of_nonneg_right ((sum_activeEnergyProduct_embeddings_le (p := c.hbar • z.1)).trans
          (pow_le_pow_left₀ henergy hE r)) (sq_nonneg _)
      · simp [w, hz (lt_of_not_ge hE)]
    _ = _ := by rw [integral_const_mul, sector_integral_sq hv]

end QG.Scalar.Scattering
