import QG.Scalar.Fields.Occupation.SpatialBlocks

/-! The spatial guard on a single occupation shell, with a uniform bound
after summing the disjoint two-leg momentum cells. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel ScalarModel.BH Boson Fields

open private activePairs mem_activePairs spatialShell spatialShell_positive spatialShell_diag
  from QG.Scalar.Fields.Occupation.SpatialBlocks

set_option autoImplicit false

private theorem cellEnergy_strictAnti : StrictAnti Guard.cellEnergy := by
  intro p q hpq
  have hCast : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  have hDiv : (64 : ℝ) / (1 + q) < 64 / (1 + p) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith only [hCast])
  exact pow_lt_pow_left₀ (n := 16) hDiv (by positivity) (by decide)

private theorem momentumRegions_disjoint {n : ℕ} (c : Constants) (i t : Fin n)
    {p q : ℕ × ℕ} (hpq : p ≠ q) :
    Disjoint (guardPairMomentumRegion c i t p.1 p.2) (guardPairMomentumRegion c i t q.1 q.2) := by
  rw [Set.disjoint_left]
  intro k hp hq
  apply hpq
  exact Prod.ext (cellEnergy_strictAnti.injective (hp.1.symm.trans hq.1))
    (cellEnergy_strictAnti.injective (hp.2.symm.trans hq.2))

private theorem cellPrice_le (j : ℕ) {p : ℕ × ℕ} (hp : p ∈ activePairs j) :
    Guard.cellEnergy p.1 * Guard.cellEnergy p.2 / (r j)^2 ≤ (r j)^(-4 + 2/100 : ℝ) := by
  obtain ⟨ha, hb⟩ := mem_activePairs.mp hp
  have hr : 0 < r j := by unfold r; positivity
  calc
    _ ≤ (r j)^(-1 + 1/100 : ℝ) * (r j)^(-1 + 1/100 : ℝ) / (r j)^2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul ha.2 hb.2 (by unfold Guard.cellEnergy; positivity) (Real.rpow_nonneg hr.le _))
        (sq_nonneg _)
    _ = _ := by
      rw [← Real.rpow_add hr, ← Real.rpow_natCast, ← Real.rpow_sub hr]
      norm_num

private theorem spatialCellSum_le {n : ℕ} (c : Constants) (j : ℕ) (i t : Fin n)
    (hit : i ≠ t) {v : Sector n} (hv : SymmetricSector v) :
    (∑' p, Guard.cellPair c j i t v p) ≤
      (r j)^(-4 + 2/100 : ℝ) * (sectorMass v).real univ := by
  let μ := sectorMass v
  let : IsFiniteMeasure μ := sectorMass_finite hv
  let D (p : ℕ × ℕ) := guardPairMomentumRegion c i t p.1 p.2
  let K := (r j)^(-4 + 2/100 : ℝ)
  have hK : 0 ≤ K := by unfold K r; positivity
  have hMeas (p : ℕ × ℕ) : MeasurableSet (D p) :=
    guardPairMomentumRegion_measurable c i t p.1 p.2
  have hUnion := measureReal_biUnion_finset (μ := μ) (s := activePairs j) (f := D)
    (fun _ _ _ _ hpq => momentumRegions_disjoint c i t hpq) (fun p _ => hMeas p)
    (fun _ _ => measure_ne_top _ _)
  rw [tsum_eq_sum (s := activePairs j)]
  · calc
      _ ≤ ∑ p ∈ activePairs j, K * μ.real (D p) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hBound := guardCellPair_le c j i t hit v hv.1 p
        rw [ite_eq_left (mem_activePairs.mp hp), ← sectorMass_real hv (hMeas p)] at hBound
        exact hBound.trans (mul_le_mul_of_nonneg_right (cellPrice_le j hp) measureReal_nonneg)
      _ = K * μ.real (⋃ p ∈ activePairs j, D p) := by rw [← Finset.mul_sum, hUnion]
      _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) hK
  · intro p hp
    exact ite_eq_right fun h => hp (mem_activePairs.mpr h)

private theorem spatialShell_form_le {H : Hilbert} (S : Sectors H) (c : Constants)
    (j n : ℕ) (v : H.E) :
    (⟪v, spatialShell S c j n v⟫_ℂ).re ≤
      ((r j)^(-4 + 2/100 : ℝ) * (n : ℝ)^2) * ‖v‖^2 := by
  let K := (r j)^(-4 + 2/100 : ℝ)
  have hK : 0 ≤ K := by unfold K r; positivity
  have hMass : (sectorMass (S.wave n v)).real univ ≤ ‖v‖^2 :=
    le_hasSum (ShellObservable.mass_sum S v) n fun _ _ => measureReal_nonneg
  rw [spatialShell_diag]
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, K * ‖v‖^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ => ?_
      by_cases hit : i ≠ t
      · rw [ite_eq_left hit]
        exact (spatialCellSum_le c j i t hit (S.valid n v)).trans
          (mul_le_mul_of_nonneg_left hMass hK)
      · simpa only [ite_eq_right hit] using mul_nonneg hK (sq_nonneg ‖v‖)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Summing the disjoint momentum cells gives one maximal cell price per
ordered pair of legs, uniformly over the Hilbert space. -/
theorem spatial_shell_norm {H : Hilbert} (S : Sectors H) (c : Constants) (j n : ℕ) :
    ‖spatialShell S c j n‖ ≤ (r j)^(-4 + 2/100 : ℝ) * (n : ℝ)^2 := by
  let A := spatialShell S c j n
  let B := (r j)^(-4 + 2/100 : ℝ) * (n : ℝ)^2
  have hB : 0 ≤ B := by unfold B r; positivity
  have hA : A.IsPositive := spatialShell_positive S c j n
  change ‖A‖ ≤ B
  rw [A.norm_eq_iSup_rayleighQuotient hA.isSelfAdjoint.isSymmetric]
  refine ciSup_le fun v => ?_
  by_cases hv : v = 0
  · simpa [hv] using hB
  · rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      abs_div, abs_sq, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hv) 2)]
    change |(⟪A v, v⟫_ℂ).re| ≤ B * ‖v‖^2
    have hSymm : ⟪A v, v⟫_ℂ = ⟪v, A v⟫_ℂ := hA.isSelfAdjoint.isSymmetric v v
    have hNonneg : 0 ≤ (⟪v, A v⟫_ℂ).re := hA.re_inner_nonneg_right v
    rw [hSymm, abs_of_nonneg hNonneg]
    exact spatialShell_form_le S c j n v

end QG.Scalar.Integration.RegisteredQuiet
