import QG.Boson.Removal.Modes
import QG.Scalar.Scattering.PhaseSpace.SpectatorWeights
import QG.Scalar.Scattering.Collision.Generators.Core

/-! A common pair energy contributes one power of the energy-band bound. -/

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



/-- Every leg occurs once in either designated position with every other leg. -/
theorem ordered_pair_energy_add_sum {m : ℕ} (e : Fin m → ℝ) :
    (∑ a : Fin 2 ↪ Fin m, (e (a 0) + e (a 1))) =
      2 * ((m-1 : ℕ) : ℝ) * ∑ i, e i := by
  classical
  have hswap : (∑ a : Fin 2 ↪ Fin m, e (a 0)) = ∑ a : Fin 2 ↪ Fin m, e (a 1) :=
    Fintype.sum_equiv (((Equiv.swap (0 : Fin 2) 1).embeddingCongr (Equiv.refl (Fin m)))) _ _
      (fun a => by simp)
  rw [Finset.sum_add_distrib, hswap, ← two_mul, sum_ordered_pairs (fun _ j => e j)]
  simp_rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

def pairEnergyWave (c : Constants) {n : ℕ} (u : Sector (2+n)) (z : Modes n × Modes 2) : ℂ :=
  (Real.sqrt (total (c.hbar • z.2.1)).1 : ℂ) *
    u (Boson.Removal.join z.2 z.1).1 (Boson.Removal.join z.2 z.1).2

private def pairEnergyDensity (c : Constants) {m : ℕ} (u : Sector m)
    (a : Fin 2 ↪ Fin m) (z : Modes m) : ℝ :=
  (‖(c.hbar • z.1) (a 0)‖ + ‖(c.hbar • z.1) (a 1)‖) * ‖u z.1 z.2‖^2

private theorem totalPairEnergy_eq (p : Shell 2) : (total p).1 = ‖p 0‖ + ‖p 1‖ := by
  simp only [total, Fin.sum_univ_two, Prod.fst_add, nullVec]

private theorem pairEnergyDensity_integrable {c : Constants} {x : Realized c} {m : ℕ}
    (u : x.H.E) {D : ℝ} (hu : boundedEnergy x D u) (a : Fin 2 ↪ Fin m) :
    Integrable (pairEnergyDensity c (x.F.wave m u) a) (dm m) := by
  have hv := sector_memLp (x.F.valid m u)
  refine ((hv.integrable_norm_pow (by decide : 2 ≠ 0)).const_mul D).mono' ?_ ?_
  · have hm : Measurable (fun z : Modes m => ‖(c.hbar • z.1) (a 0)‖ + ‖(c.hbar • z.1) (a 1)‖) := by
      fun_prop
    exact hm.aestronglyMeasurable.mul (hv.aestronglyMeasurable.norm.pow 2)
  · have h := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell m)))
      (ν := (Measure.count : Measure (Spins m)))).ae ((boundedEnergy_iff D u).mp hu m)
    filter_upwards [h] with z hz
    rw [Real.norm_of_nonneg (by unfold pairEnergyDensity; positivity)]
    by_cases hE : (freeTotal c.hbar z.1).1 ≤ D
    · have he : ∑ l, ‖(c.hbar • z.1) l‖ ≤ D := by
        rw [freeTotal_eq_total c, total, Prod.fst_sum] at hE
        exact hE
      have hab : a 0 ≠ a 1 := fun heq => (by decide : (0 : Fin 2) ≠ 1) (a.injective heq)
      have hb : ‖(c.hbar • z.1) (a 0)‖ + ‖(c.hbar • z.1) (a 1)‖ ≤ D := by
        calc
          _ = ∑ l ∈ {a 0, a 1}, ‖(c.hbar • z.1) l‖ := by
            rw [Finset.sum_pair hab]
          _ ≤ ∑ l, ‖(c.hbar • z.1) l‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => norm_nonneg _)
          _ ≤ D := he
      exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    · simp [pairEnergyDensity, hz (lt_of_not_ge hE)]

private theorem pairEnergyDensity_integral_eq (c : Constants) {m : ℕ} {u : Sector m}
    (hu : SymmetricSector u) (a b : Fin 2 ↪ Fin m) :
    (∫ z, pairEnergyDensity c u a z ∂dm m) = ∫ z, pairEnergyDensity c u b z ∂dm m := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair a b a.injective b.injective
  rw [← (permModes_preserving σ).integral_comp']
  apply integral_congr_ae
  have hae : ∀ᵐ z : Modes m ∂dm m, ∀ i, u (z.1 ∘ σ) (i ∘ σ) = u z.1 i :=
    Measure.quasiMeasurePreserving_fst.ae (hu.2.1 σ)
  filter_upwards [hae] with z hz
  simp only [permModes_apply, pairEnergyDensity, Pi.smul_apply, Function.comp_apply, hσ, hz]

private theorem pairEnergyWave_sq_eq (c : Constants) {n : ℕ} (u : Sector (2+n)) (z : Modes n × Modes 2) :
    ‖pairEnergyWave c u z‖ ^ 2 = pairEnergyDensity c u (initialEmbedding 2 n) (Boson.Removal.join z.2 z.1) := by
  rw [pairEnergyWave, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt, totalPairEnergy_eq]
  · simp only [pairEnergyDensity, Boson.Removal.join, Pi.smul_apply, initialEmbedding,
      Function.Embedding.coeFn_mk, Fin.append_left]
  · rw [totalPairEnergy_eq]
    positivity

theorem pairEnergyWave_memLp {c : Constants} {x : Realized c} (n : ℕ) (u : x.H.E)
    {D : ℝ} (hu : boundedEnergy x D u) :
    MemLp (pairEnergyWave c (x.F.wave (2+n) u)) 2 ((dm n).prod (dm 2)) := by
  have he := (join_preserving 2 n).comp
    (Measure.measurePreserving_swap (μ := dm n) (ν := dm 2))
  have h₀ := (sector_memLp (x.F.valid (2+n) u)).comp_measurePreserving he
  have hw : Measurable (fun z : Modes n × Modes 2 => (Real.sqrt (total (c.hbar • z.2.1)).1 : ℂ)) := by
    simp only [totalPairEnergy_eq]
    fun_prop
  have hm : AEStronglyMeasurable (pairEnergyWave c (x.F.wave (2+n) u)) ((dm n).prod (dm 2)) :=
    hw.aestronglyMeasurable.mul h₀.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  simp_rw [pairEnergyWave_sq_eq]
  have hi := pairEnergyDensity_integrable u hu (initialEmbedding 2 n)
  exact (he.integrable_comp hi.aestronglyMeasurable).mpr hi

theorem pairEnergyWave_sq_bound {c : Constants} {x : Realized c} (n : ℕ) (u : x.H.E)
    {D : ℝ} (hu : boundedEnergy x D u) :
    (((2+n).factorial : ℝ) / n.factorial) *
      (∫ z, ‖pairEnergyWave c (x.F.wave (2+n) u) z‖^2 ∂(dm n).prod (dm 2)) ≤
      (2 * ((n+1 : ℕ) : ℝ) * D) * (sectorInner (x.F.wave (2+n) u) (x.F.wave (2+n) u)).re := by
  have he := (join_preserving 2 n).comp
    (Measure.measurePreserving_swap (μ := dm n) (ν := dm 2))
  let w := x.F.wave (2 + n) u
  let B := 2 * ((n+1 : ℕ) : ℝ) * D
  have hv := x.F.valid (2 + n) u
  let f := pairEnergyDensity c w
  have hi (a) : Integrable (f a) (dm (2+n)) := pairEnergyDensity_integrable u hu a
  have hp : (∫ z, ‖pairEnergyWave c w z‖^2 ∂(dm n).prod (dm 2)) =
      ∫ z, f (initialEmbedding 2 n) z ∂dm (2+n) := by
    simp_rw [pairEnergyWave_sq_eq]
    rw [← he.map_eq]
    exact (integral_map he.measurable.aemeasurable (he.map_eq.symm ▸ (hi _).aestronglyMeasurable)).symm
  change _ ≤ B * (sectorInner w w).re
  rw [hp, ← card_embeddings 2 n]
  calc
    _ = ∑ e : Fin 2 ↪ Fin (2+n), ∫ z, f e z ∂dm (2+n) := by
      simp_rw [show ∀ e, (∫ z, f e z ∂dm (2+n)) = ∫ z, f (initialEmbedding 2 n) z ∂dm (2+n)
        from fun e => pairEnergyDensity_integral_eq c hv e _]
      simp [nsmul_eq_mul]
    _ = ∫ z, ∑ e, f e z ∂dm (2+n) := (integral_finsetSum _ fun e _ => hi e).symm
    _ ≤ ∫ z : Modes (2+n), B * ‖w z.1 z.2‖^2 ∂dm (2+n) := by
      apply integral_mono_ae (integrable_finsetSum _ (fun e _ => hi e))
        (((sector_memLp hv).integrable_norm_pow (by decide)).const_mul B)
      have h := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell (2+n))))
        (ν := (Measure.count : Measure (Spins (2+n))))).ae ((boundedEnergy_iff D u).mp hu (2+n))
      filter_upwards [h] with z hz
      simp only [f, pairEnergyDensity, ← Finset.sum_mul]
      by_cases hE : (freeTotal c.hbar z.1).1 ≤ D
      · have hb : ∑ l, ‖(c.hbar • z.1) l‖ ≤ D := by
          rw [freeTotal_eq_total c, total, Prod.fst_sum] at hE
          exact hE
        rw [ordered_pair_energy_add_sum (fun l => ‖(c.hbar • z.1) l‖),
          show 2 + n - 1 = n+1 by omega]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (sq_nonneg _)
      · simp [w, hz (lt_of_not_ge hE)]
    _ = _ := by rw [integral_const_mul, sector_integral_sq hv]

end QG.Scalar.Scattering
