import QG.Scalar.Fields.Transfers.MovingDistinguishedCoherent

/-! Mixed hard and soft removal with the actual local soft count. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private distinguishedDensity distinguishedDensity_integrable from QG.Scalar.Fields.Transfers.MovingDistinguishedSector
open private permModes permModes_preserving permModes_apply card_embeddings from QG.Boson.Removal
open private movingDistinguishedJoin movingDistinguishedJoin_preserving
  from QG.Scalar.Fields.Transfers.MovingDistinguishedCoordinates

private def movingMixedDensity {d N : ℕ} (W : Fin d → Space3 → ℝ) (u : Sector N)
    (j : Fin d ↪ Fin N) (p : Modes N) : ℝ :=
  (∏ i, W i (p.1 (j i))) * ‖u p.1 p.2‖^2

private theorem movingMixedDensity_integrable {d N : ℕ} {W : Fin d → Space3 → ℝ}
    {M : Fin d → ℝ} (hW : ∀ i, Measurable (W i)) (hM : ∀ i k, W i k ∈ Set.Icc 0 (M i))
    {u : Sector N} (hu : SymmetricSector u) (j : Fin d ↪ Fin N) :
    Integrable (movingMixedDensity W u j) (dm N) := by
  have h := (sector_memLp hu).integrable_norm_pow (by decide)
  refine (h.const_mul (∏ i, M i)).mono' ?_ ?_
  · exact ((Finset.measurable_prod _ fun i _ => (hW i).comp
      ((measurable_pi_apply (j i)).comp measurable_fst)).aestronglyMeasurable).mul
        ((sector_memLp hu).aestronglyMeasurable.norm.pow 2)
  · filter_upwards with p
    rw [movingMixedDensity,Real.norm_of_nonneg (mul_nonneg
      (Finset.prod_nonneg fun i _ => (hM i _).1) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun i _ => (hM i _).1)
      (fun i _ => (hM i _).2)) (sq_nonneg _)

private theorem movingMixedDensity_integral_eq {d N : ℕ} (W : Fin d → Space3 → ℝ)
    {u : Sector N} (hu : SymmetricSector u) (j k : Fin d ↪ Fin N) :
    (∫ p, movingMixedDensity W u j p ∂dm N) = ∫ p, movingMixedDensity W u k p ∂dm N := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair j k j.injective k.injective
  rw [← (permModes_preserving σ).integral_comp']
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hu.2.1 σ)] with p hp
  simp only [movingMixedDensity,permModes_apply,hp p.2,Function.comp_apply,hσ]

private def movingMixedWeights {d : ℕ} (w s : Space3 → ℝ) : Fin (1+d) → Space3 → ℝ :=
  Fin.addCases (fun _ => w) (fun _ => s)

private theorem movingMixedDensity_sum_bound {d N : ℕ} {w s : Space3 → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hs : ∀ k, 0 ≤ s k) (u : Sector N) (p : Modes N) {C : ℝ}
    (hCap : u p.1 p.2 ≠ 0 → (∑ i, s (p.1 i)) ≤ C) :
    (∑ j : Fin (1+d) ↪ Fin N, movingMixedDensity (movingMixedWeights w s) u j p) ≤
      C^d * ((∑ i, w (p.1 i)) * ‖u p.1 p.2‖^2) := by
  classical
  by_cases hu : u p.1 p.2 = 0
  · simp [movingMixedDensity,hu]
  let W := movingMixedWeights (d := d) w s
  have hNon (i : Fin (1+d)) (j : Fin N) : 0 ≤ W i (p.1 j) := by
    induction i using Fin.addCases with
    | left i => simpa only [W,movingMixedWeights,Fin.addCases_left] using hw (p.1 j)
    | right i => simpa only [W,movingMixedWeights,Fin.addCases_right] using hs (p.1 j)
  simp only [movingMixedDensity,← Finset.sum_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ ∑ f : Fin (1+d) → Fin N, ∏ i, W i (p.1 (f i)) :=
      Finset.sum_le_sum_of_injOn (fun j : Fin (1+d) ↪ Fin N => (j : Fin (1+d) → Fin N))
        (DFunLike.coe_injective.injOn) (Finset.subset_univ _) (fun _ _ => le_rfl)
        (fun _ _ _ => Finset.prod_nonneg fun i _ => hNon i _)
    _ = (∑ i, w (p.1 i)) * (∑ i, s (p.1 i))^d := by
      rw [← Fintype.prod_sum (fun i : Fin (1+d) => fun j : Fin N => W i (p.1 j)),Fin.prod_univ_add]
      simp [W,movingMixedWeights]
    _ ≤ (∑ i, w (p.1 i)) * C^d := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hs _) (hCap hu) _)
      (Finset.sum_nonneg fun _ _ => hw _)
    _ = _ := mul_comm _ _

private def movingMixedPrefix (d n : ℕ) : Fin (1+d) ↪ Fin (1+(d+n)) :=
  (Fin.castAddEmb (n := 1+d) n).trans (finCongr (Nat.add_assoc 1 d n)).toEmbedding

private theorem movingMixedPrefix_zero (d n : ℕ) :
    movingMixedPrefix d n (Fin.castAdd d (0 : Fin 1)) = Fin.castAdd (d+n) (0 : Fin 1) := by
  ext
  rfl

private theorem movingMixedPrefix_soft (d n : ℕ) (i : Fin d) :
    movingMixedPrefix d n (Fin.natAdd 1 i) = Fin.natAdd 1 (Fin.castAdd n i) := by
  ext
  rfl

/-- The additional soft legs carry a product of square-root weights.
Their total cost can be estimated entirely by the measured soft sum
before removal, while the weighted hard leg retains its own energy. -/
def movingDistinguishedDividedWave {d n : ℕ} (w s : Space3 → ℝ) (u : Sector (1+(d+n)))
    (p : MovingDistinguishedActive d × (Space3 × Modes n)) : ℂ :=
  (Real.sqrt (∏ i : Fin d, s (p.1.2.1 i)) : ℂ) * movingDistinguishedSoftWave w u p

private theorem movingDistinguishedDivided_pointwise {d n : ℕ} {w s : Space3 → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hs : ∀ k, 0 ≤ s k) (u : Sector (1+(d+n)))
    (p : MovingDistinguishedActive d × (Space3 × Modes n)) :
    ‖movingDistinguishedDividedWave w s u p‖^2 =
      (((1+(d+n)).factorial : ℝ) / n.factorial) *
        movingMixedDensity (movingMixedWeights w s) u (movingMixedPrefix d n)
          (joinEquiv 1 (d+n) (movingDistinguishedJoin d n p)) := by
  have hQ : movingDistinguishedJoin d n p = ((fun _ => p.2.1,p.1.1),join p.1.2 p.2.2) := by
    change ((fun _ => p.2.1,p.1.1),joinEquiv d n (p.1.2,p.2.2)) = _
    rw [joinEquiv_apply]
  have hPos : 0 ≤ ∏ i : Fin d, s (p.1.2.1 i) :=
    Finset.prod_nonneg fun _ _ => hs _
  have hF₁ : 0 ≤ ((d+n).factorial : ℝ) / n.factorial := by positivity
  have hF₂ : 0 ≤ ((1+(d+n)).factorial : ℝ) / (d+n).factorial := by positivity
  simp only [movingDistinguishedDividedWave,movingDistinguishedSoftWave,
    movingDistinguishedCoordinates_apply,movingDistinguishedWave,raw,hQ,joinEquiv_apply,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hPos,Real.sq_sqrt (hw _),Real.sq_sqrt hF₁,Real.sq_sqrt hF₂,
    movingMixedDensity,Fin.prod_univ_add,Fin.prod_univ_one,movingMixedWeights,
    Fin.addCases_left,Fin.addCases_right,movingMixedPrefix_zero,movingMixedPrefix_soft,
    Removal.join,Fin.append_left,Fin.append_right]
  field_simp

set_option maxHeartbeats 900000 in
/-- On a sector whose soft additive measurement is at most (C), the
exact mixed removal costs (C^{d/2}) times the weighted hard norm.
The soft-power estimate counts distinct occupied slots before taking
the norm, with no bound on the total spectator number. -/
theorem movingDistinguishedDivided_norm {d n : ℕ} {w s : Space3 → ℝ}
    (hw : Measurable w) (hs : Measurable s) {M N C : ℝ}
    (hM : ∀ k, w k ∈ Set.Icc 0 M) (hN : ∀ k, s k ∈ Set.Icc 0 N)
    {u : Sector (1+(d+n))} (hu : SymmetricSector u)
    (hCap : ∀ᵐ p ∂(dm (1+(d+n))), u p.1 p.2 ≠ 0 → (∑ i, s (p.1 i)) ≤ C) :
    MemLp (movingDistinguishedDividedWave (d := d) (n := n) w s u) 2
      ((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))) ∧
    (∫ p, ‖movingDistinguishedDividedWave (d := d) (n := n) w s u p‖^2
      ∂(movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))) ≤
      C^d * (∫ p : Modes (1+(d+n)), (∑ i, w (p.1 i)) * ‖u p.1 p.2‖^2 ∂(dm (1+(d+n)))) := by
  classical
  let J := joinEquiv 1 (d+n)
  let E := movingMixedPrefix d n
  let W := movingMixedWeights (d := d) w s
  let A := (movingDistinguishedActiveMeasure d).prod ((volume : Measure Space3).prod (dm n))
  have hJ : MeasurePreserving J ((dm 1).prod (dm (d+n))) (dm (1+(d+n))) := by
    simpa only [J, funext (joinEquiv_apply (d := 1) (n := d+n)), Function.uncurry_def] using
      join_preserving 1 (d+n)
  let P := (movingDistinguishedJoin d n).trans J
  have hP : MeasurePreserving P A (dm (1+(d+n))) :=
    hJ.comp (movingDistinguishedJoin_preserving d n)
  have hPt := movingDistinguishedDivided_pointwise (fun k => (hM k).1) (fun k => (hN k).1) u
  have hD (j : Fin (1+d) ↪ Fin (1+(d+n))) : Integrable (movingMixedDensity W u j) (dm (1+(d+n))) := by
    apply movingMixedDensity_integrable (M := Fin.addCases (fun _ => M) (fun _ => N)) _ _ hu
    · intro i
      induction i using Fin.addCases with
      | left i => simpa only [W,movingMixedWeights,Fin.addCases_left] using hw
      | right i => simpa only [W,movingMixedWeights,Fin.addCases_right] using hs
    · intro i k
      induction i using Fin.addCases with
      | left i => simpa only [W,movingMixedWeights,Fin.addCases_left] using hM k
      | right i => simpa only [W,movingMixedWeights,Fin.addCases_right] using hN k
  have hMeas : AEStronglyMeasurable (movingDistinguishedDividedWave (d := d) (n := n) w s u) A := by
    have hProd : Measurable (fun p : MovingDistinguishedActive d × (Space3 × Modes n) =>
        ∏ i : Fin d, s (p.1.2.1 i)) :=
      Finset.measurable_prod _ fun i _ => hs.comp ((measurable_pi_apply i).comp measurable_fst.snd.fst)
    exact (Real.continuous_sqrt.measurable.comp hProd).complex_ofReal.aestronglyMeasurable.mul
      (((movingDistinguishedCoordinates_norm hw hM hu).1.const_mul
        (Real.sqrt (((d+n).factorial : ℝ) / n.factorial) : ℂ)).aestronglyMeasurable)
  let F : ℝ := ((1+(d+n)).factorial : ℝ) / n.factorial
  have hF : F = Fintype.card (Fin (1+d) ↪ Fin (1+(d+n))) := by
    unfold F
    rw [show 1+(d+n) = (1+d)+n from (Nat.add_assoc _ _ _).symm, card_embeddings]
  refine ⟨(memLp_two_iff_integrable_sq_norm hMeas).mpr ?_, ?_⟩
  · simp_rw [hPt]
    exact (hP.integrable_comp_of_integrable (hD E)).const_mul F
  · simp_rw [hPt]
    rw [integral_const_mul]
    change F * (∫ p, movingMixedDensity W u E (P p) ∂A) ≤ _
    rw [hP.integral_comp' (movingMixedDensity W u E),hF]
    calc
      _ = ∑ j : Fin (1+d) ↪ Fin (1+(d+n)), ∫ p, movingMixedDensity W u j p ∂(dm (1+(d+n))) := by
        simp_rw [movingMixedDensity_integral_eq W hu _ E]
        simp [nsmul_eq_mul]
      _ = ∫ p, ∑ j : Fin (1+d) ↪ Fin (1+(d+n)), movingMixedDensity W u j p ∂(dm (1+(d+n))) :=
        (integral_finsetSum _ fun j _ => hD j).symm
      _ ≤ ∫ p : Modes (1+(d+n)), C^d * ((∑ i, w (p.1 i)) * ‖u p.1 p.2‖^2) ∂(dm (1+(d+n))) := by
        have hInt := (integrable_finsetSum (μ := dm (1+(d+n))) Finset.univ
          (fun i _ => distinguishedDensity_integrable hw hM hu i)).const_mul (C^d)
        simp only [distinguishedDensity,← Finset.sum_mul] at hInt
        refine integral_mono_ae (integrable_finsetSum _ fun j _ => hD j) hInt ?_
        exact hCap.mono fun p hp =>
          movingMixedDensity_sum_bound (fun k => (hM k).1) (fun k => (hN k).1) u p hp
      _ = _ := integral_const_mul _ _

end QG.Scalar.Fields
