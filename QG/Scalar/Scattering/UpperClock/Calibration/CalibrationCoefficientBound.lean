import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationCoefficient

/-! Control of the localized coefficient after imposing the sharp incident
annulus assignment. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical

namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel FittedTaylorWickSymmetry
open private trialPairEnergyWeights from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearCoefficient

variable {j : ℕ} (B : Assignment j) (ε : Fin 3 → Bool)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)
local notation "Z" => Shell (o+2) × Shell (i+2)

private theorem signedTail_continuous : Continuous (fun z : Z => trialSignedTail ε z.1 z.2) := by
  refine continuous_pi fun t => ?_
  unfold trialSignedTail
  cases (trialSignedSlots ε).symm t with
  | inl s => exact (continuous_apply s.succ.succ).comp continuous_fst
  | inr s => exact (continuous_apply s.succ.succ).comp continuous_snd

private theorem assigned_measurable : MeasurableSet {z : Z | assigned B ε z} := by
  have hk (t : Fin (o+2)) : Measurable (fun z : Z => z.1 t) :=
    (measurable_pi_apply t).comp measurable_fst
  have hl (t : Fin (i+2)) : Measurable (fun z : Z => z.2 t) :=
    (measurable_pi_apply t).comp measurable_snd
  have ht (t : Fin 3) : Measurable (fun z : Z => trialSignedTail ε z.1 z.2 t) :=
    ((continuous_apply t).comp (signedTail_continuous ε)).measurable
  have hT : MeasurableSet {z : Z | ∀ t, trialSignedTail ε z.1 z.2 t ∈ annulus (B.2.2 t)} := by
    convert (MeasurableSet.iInter fun t => (annulus_measurable (B.2.2 t)).preimage (ht t)) using 1
    ext z
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
  exact ((annulus_measurable _).preimage (hk 0)).inter
    (((annulus_measurable _).preimage (hl 0)).inter
      (((annulus_measurable _).preimage (hk 1)).inter
        (((annulus_measurable _).preimage (hl 1)).inter hT)))

private theorem exteriorWeight_measurable : Measurable (exteriorWeight B ε) := by
  unfold exteriorWeight
  refine Measurable.ite (assigned_measurable B ε) ?_ measurable_const
  have h : Measurable (fun k : Space3 => min 1 (Real.sqrt ‖k‖)⁻¹) :=
    measurable_const.min (Real.continuous_sqrt.measurable.comp measurable_id.norm).inv
  exact (h.comp ((measurable_pi_apply 0).comp measurable_fst)).mul
    (h.comp ((measurable_pi_apply 0).comp measurable_snd))

private theorem exteriorWeight_bounds (z : Z) : exteriorWeight B ε z ∈ Icc 0 1 := by
  by_cases hz : assigned B ε z
  · rw [exteriorWeight, ite_eq_left hz]
    have h (k : Space3) : 0 ≤ min 1 (Real.sqrt ‖k‖)⁻¹ :=
      le_min zero_le_one (inv_nonneg.mpr (Real.sqrt_nonneg _))
    exact ⟨mul_nonneg (h _) (h _),
      (mul_le_of_le_one_left (h _) (min_le_left _ _)).trans (min_le_left _ _)⟩
  · rw [exteriorWeight, ite_eq_right hz]
    exact ⟨le_rfl, zero_le_one⟩

variable (L : ℝ) (A : TrialTaylorForm 3) (c : Constants)

private theorem density_continuous (hL : 0 < L) (a : Spins (o+2)) (b : Spins (i+2)) :
    Continuous (density B ε L A c a b) := by
  have hk (t : Fin (o+2)) : Continuous (fun z : Z => z.1 t) :=
    (continuous_apply t).comp continuous_fst
  have hl (t : Fin (i+2)) : Continuous (fun z : Z => z.2 t) :=
    (continuous_apply t).comp continuous_snd
  have hs : Continuous (fun k : Space3 => Real.sqrt (c.hbar * ‖k‖)) :=
    Real.continuous_sqrt.comp (continuous_const.mul continuous_norm)
  have hW : Continuous (fun z : Z => trialPairEnergyWeights c (z.1 0) (z.2 0) (z.1 1) (z.2 1)) :=
    ((hs.comp (hk 0)).mul (hs.comp (hl 0))).mul ((hs.comp (hk 1)).mul (hs.comp (hl 1)))
  have hG := (trialLocalizedGram_continuous (θ := fun _ => 1) (patch_measurable L)
    (patch_integrable hL) continuous_const (pairTaper_measurable B.2.1)
    (pairTaper_compactSupport B.2.1) subset_closure (fun _ => ⟨zero_le_one, le_rfl⟩)
    (pairTaper_bounds B.2.1) (a 1) (b 1)).comp ((hk 1).prodMk (hl 1))
  have hT := (trialLocalizedTaylorCoeff_continuous (θ := fun _ => 1) (patch_measurable L)
    measurable_const (bandMask_measurable j) (fun _ => ⟨zero_le_one, le_rfl⟩)
    (bandMask_bounds j) (bandMask_compact j) A (patch_integrable hL) continuous_const
    c (trialSignedTail ε a b)).comp (signedTail_continuous ε)
  exact (Complex.continuous_ofReal.comp hW).mul (continuous_const.mul (hG.mul hT))

theorem coefficient_measurable (hL : 0 < L) (a : Spins (o+2)) (b : Spins (i+2)) :
    Measurable (coefficient B ε L A c a b) :=
  (Complex.continuous_ofReal.measurable.comp (exteriorWeight_measurable B ε)).mul
    (density_continuous B ε L A c hL a b).measurable

theorem coefficient_support (a : Spins (o+2)) (b : Spins (i+2)) {z : Z}
    (hz : coefficient B ε L A c a b z ≠ 0) :
    (∀ t, z.1 t ∈ unitBand j) ∧ ∀ t, z.2 t ∈ unitBand j := by
  have hA : assigned B ε z := by
    by_contra hn
    exact hz (by simp only [coefficient, exteriorWeight, ite_eq_right hn, Complex.ofReal_zero, zero_mul])
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hA
  constructor
  · intro t
    refine Fin.cases (annulus_subset_unitBand _ h₁) (fun u =>
      Fin.cases (annulus_subset_unitBand _ h₃) (fun v => ?_) u) t
    have h := annulus_subset_unitBand _ (h₅ (trialSignedSlots ε (Sum.inl v)))
    simpa only [trialSignedTail, Equiv.symm_apply_apply, Sum.elim_inl] using h
  · intro t
    refine Fin.cases (annulus_subset_unitBand _ h₂) (fun u =>
      Fin.cases (annulus_subset_unitBand _ h₄) (fun v => ?_) u) t
    have h := annulus_subset_unitBand _ (h₅ (trialSignedSlots ε (Sum.inr v)))
    simpa only [trialSignedTail, Equiv.symm_apply_apply, Sum.elim_inr] using h

theorem exists_coefficient_bound (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b z, ‖coefficient B ε L A c a b z‖ ≤ C := by
  let W : Set Z := closedBall 0 (width j) ×ˢ closedBall 0 (width j)
  have hW : IsCompact W := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let cost (z : Z) : ℝ := ∑ a, ∑ b, ‖density B ε L A c a b z‖
  have hcost : Continuous cost := continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun b _ => (density_continuous B ε L A c hL a b).norm
  obtain ⟨M, hM⟩ := hW.exists_bound_of_continuousOn hcost.continuousOn
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro a b z
  by_cases hz : coefficient B ε L A c a b z = 0
  · rw [hz, norm_zero]
    exact le_max_right _ _
  have h := coefficient_support B ε L A c a b hz
  have hw : 0 ≤ width j := by unfold width; positivity
  have hmem : z ∈ W :=
    ⟨mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hw).mpr fun t => (h.1 t).2.le),
      mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hw).mpr fun t => (h.2 t).2.le)⟩
  calc
    _ ≤ ‖density B ε L A c a b z‖ := by
      rw [coefficient, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (exteriorWeight_bounds B ε z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (exteriorWeight_bounds B ε z).2
    _ ≤ ∑ d, ‖density B ε L A c a d z‖ :=
      Finset.single_le_sum (f := fun d => ‖density B ε L A c a d z‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
    _ ≤ cost z :=
      Finset.single_le_sum (f := fun x => ∑ d, ‖density B ε L A c x d z‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    _ ≤ ‖cost z‖ := le_abs_self _
    _ ≤ _ := (hM z hmem).trans (le_max_left _ _)

end QG.Scalar.Scattering.ParticleCalibration
