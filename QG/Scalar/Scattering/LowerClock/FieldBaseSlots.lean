import QG.Scalar.Scattering.Collision.Generators.AdjustedCollisionBlocks
import QG.Scalar.Scattering.Collision.Occupation.AddedMarkCartesian
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkAllSlots
import QG.Scalar.Scattering.LowerClock.LowerClockMarkedBlock
import QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds

/-! Absolute Cartesian bounds for the base collision block on a finite laboratory energy cut. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise
open private markEnergyCut measurableSet_markEnergyCut markedCartesianBound_of_marginals
  from QG.Scalar.Scattering.LowerClock.LowerClockMarkedContraction
open private MarkedCartesianBound.zero MarkedCartesianBound.sum
  from QG.Scalar.Scattering.LowerClock.LowerClockMarkedBlock
open private LowerClockSlotAbsoluteBound from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_cutKernel lowerClock_pairSlot_bound lowerClock_markSlot_bound
  lowerClock_cutSlot_swapped lowerClock_zeroSlot_bound
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds

private theorem addedMarkEnergyDenominator_le {p : Shell 2} {q : Shell 3}
    (a : Fin 3) {D : ℝ} (hD : 0 ≤ D) (hp : (total p).1 ≤ D)
    (hcon : total p = total q) : addedMarkEnergyDenominator p q a ≤ D^2 := by
  have hq : (total q).1 ≤ D := hcon ▸ hp
  have hsqrt {r : ℕ} {k : Shell r} (hk : (total k).1 ≤ D) (i j : Fin r) :
      Real.sqrt (hardEnergyProduct k i j) ≤ D := by
    unfold hardEnergyProduct
    calc
      _ ≤ Real.sqrt (D * D) := Real.sqrt_le_sqrt
        (mul_le_mul ((shell_leg_norm_le_total k i).trans hk)
          ((shell_leg_norm_le_total k j).trans hk) (norm_nonneg _) hD)
      _ = D := by rw [← pow_two, Real.sqrt_sq hD]
  unfold addedMarkEnergyDenominator
  rw [pow_two]
  exact mul_le_mul (hsqrt hp _ _) (hsqrt hq _ _) (Real.sqrt_nonneg _) hD

private theorem addedMark_cut_left_le (A : CollisionData) (c : Constants) (hS : A.Rs ≤ 1/2)
    (D : ℝ) (hD : 0 ≤ D) (a : Fin 3) (i : Spins 2) (j : Spins 3) :
    (((conservingMeasure 2 3).restrict (markEnergyCut D)).withDensity
      (fun z => ENNReal.ofReal (‖addedMarkSlot A c z.1 z.2 a i j‖^2) * ‖jac c z.1‖ₑ^2)).map
        (fun z => c.hbar⁻¹ • z.1) ≤
      ENNReal.ofReal (D^4) • (((conservingMeasure 2 3).withDensity
        (fun z => ENNReal.ofReal (‖energyNormalizedAddedMark A c z.1 z.2 a i j‖^2) *
          ‖jac c z.1‖ₑ^2)).map (fun z => c.hbar⁻¹ • z.1)) := by
  let μ := conservingMeasure 2 3
  let V := markEnergyCut D
  let s := ENNReal.ofReal (D^4)
  let f (z : Shell 2 × Shell 3) := ENNReal.ofReal (‖addedMarkSlot A c z.1 z.2 a i j‖^2) *
    ‖jac c z.1‖ₑ^2
  let g (z : Shell 2 × Shell 3) :=
    ENNReal.ofReal (‖energyNormalizedAddedMark A c z.1 z.2 a i j‖^2) * ‖jac c z.1‖ₑ^2
  have hcart : Measurable (fun z : Shell 2 × Shell 3 => c.hbar⁻¹ • z.1) :=
    (measurable_const_smul _).comp measurable_fst
  have hfg : f ≤ᵐ[μ.restrict V] s • g := by
    filter_upwards [ae_restrict_of_ae (conservingMeasure_spec 2 3).1,
      ae_restrict_mem (measurableSet_markEnergyCut D)] with z hz hcut
    have hk := addedMarkSlot_eq_energyNormalized_mul A c hS a i j
      (future_total_of_massShell hz.1) hz.2.2
    have hd := addedMarkEnergyDenominator_le a hD hcut hz.2.2
    have hdn : 0 ≤ addedMarkEnergyDenominator z.1 z.2 a := by
      unfold addedMarkEnergyDenominator
      positivity
    have hsq : addedMarkEnergyDenominator z.1 z.2 a ^ 2 ≤ D^4 := by
      rw [show D^4 = (D^2)^2 by ring]
      exact pow_le_pow_left₀ hdn hd 2
    dsimp only [f, g, s, Pi.smul_apply, smul_eq_mul]
    rw [hk, norm_mul, Complex.norm_real, Real.norm_of_nonneg hdn, mul_pow,
      ENNReal.ofReal_mul (sq_nonneg _), ← mul_assoc,
      mul_comm (ENNReal.ofReal (‖energyNormalizedAddedMark A c z.1 z.2 a i j‖^2))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hsq) zero_le) zero_le
  change ((μ.restrict V).withDensity f).map _ ≤ s • (μ.withDensity g).map _
  apply (Measure.map_mono (withDensity_mono hfg) hcart).trans
  rw [withDensity_smul' s g ENNReal.ofReal_ne_top, Measure.map_smul _ hcart.aemeasurable,
    ← restrict_withDensity (measurableSet_markEnergyCut D)]
  have hmap := Measure.map_mono (μ := (μ.withDensity g).restrict V)
    Measure.restrict_le_self hcart
  refine Measure.le_iff.mpr fun T _ => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hmap T) zero_le

private theorem fieldBaseOriginalMark (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) (D : ℝ) :
    ∃ R ≥ (0 : ℝ), ∀ i j, MarkedCartesianBound c (fun z => marked A c false z.1 z.2 i j) D R := by
  obtain ⟨C, E, hC, hE, h⟩ := exists_originalMark_all_slot_cartesian_marginal_bounds A c hA
  refine ⟨Real.sqrt C.toReal * Real.sqrt E.toReal, by positivity, fun i j => ?_⟩
  rcases marked_false_eq_zero_or_originalMark A c i j with hzero | ⟨a, u, v, ha⟩
  · simp only [hzero]
    exact MarkedCartesianBound.zero D (by positivity)
  · simp only [ha]
    refine markedCartesianBound_of_marginals p (fun z => (originalMark A c z.1 z.2 a u v : ℂ))
      (Complex.continuous_ofReal.measurable.comp (measurable_originalMark A c a u v))
      a D ?_ hC hE ?_ (h a).2
    · filter_upwards [ae_originalMark_eq_zero_off_pairTripleBranchAt A c a u v] with z hz hout
      simp only [hz hout, Complex.ofReal_zero]
    · simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [← restrict_withDensity (measurableSet_markEnergyCut D)]
      exact (Measure.map_mono Measure.restrict_le_self
        ((measurable_const_smul _).comp measurable_fst)).trans ((h a).1 u v)

private theorem fieldBaseAddedMark (p : Packets x) (A : CollisionData) (hS : A.Rs ≤ 1/2)
    (D : ℝ) (hD : 0 ≤ D) :
    ∃ R ≥ (0 : ℝ), ∀ i j, MarkedCartesianBound c (fun z => addedMarkKernel A c z.1 z.2 i j) D R := by
  obtain ⟨C, hC, hleft⟩ := exists_normalizedAddedMark_all_slot_cartesian_left_bound A c hS
  obtain ⟨E, hE, hright⟩ := exists_marked_chart_all_slot_cartesian_right c
  let s := ENNReal.ofReal (D^4)
  let R := Real.sqrt (s * C).toReal * Real.sqrt E.toReal
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  refine ⟨∑ _a : Fin 3, R, Finset.sum_nonneg (fun _ _ => hR), fun i j => ?_⟩
  simp only [addedMarkKernel, marked_true_sub_false_eq_sum_addedMarkSlot]
  apply MarkedCartesianBound.sum Finset.univ (fun a z => addedMarkSlot A c z.1 z.2 a i j)
  intro a _
  refine markedCartesianBound_of_marginals p _ (measurable_addedMarkSlot A c a i j)
    a D (ae_addedMarkSlot_eq_zero_off_branch A c hS a i j)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC) hE ?_ (hright a)
  refine (addedMark_cut_left_le A c hS D hD a i j).trans ?_
  change s • _ ≤ (s * C) • _
  rw [mul_smul s C (volume : Measure (Shell 2))]
  refine Measure.le_iff.mpr fun T _ => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hleft a i j T) zero_le

private theorem fieldBaseMarked (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)
    (hS : A.Rs ≤ 1/2) (D : ℝ) (hD : 0 ≤ D) (n : ℕ) :
    ∃ R ≥ (0 : ℝ), ∀ i j, LowerClockSlotAbsoluteBound p (m := 0) (l := 1)
      (lowerClock_cutKernel D (marked A c false + addedMarkKernel A c)) n i j R := by
  obtain ⟨L, hL, horig⟩ := fieldBaseOriginalMark p A hA D
  obtain ⟨R, hR, hadd⟩ := fieldBaseAddedMark p A hS D hD
  refine ⟨L + R, add_nonneg hL hR, fun i j => ?_⟩
  apply lowerClock_markSlot_bound p _ D n i j (add_nonneg hL hR)
  let K (b : Bool) (z : Shell 2 × Shell 3) :=
    if b then marked A c false z.1 z.2 i j else addedMarkKernel A c z.1 z.2 i j
  let B (b : Bool) := if b then L else R
  have h := MarkedCartesianBound.sum Finset.univ K D B (fun b _ => by
    cases b
    · exact hadd i j
    · exact horig i j)
  simpa only [Fintype.sum_bool, K, B, Bool.false_eq_true, ite_false, ite_true, Pi.add_apply] using h

/-- The base collision law has absolute Cartesian bounds in every slot
at each finite nonnegative laboratory energy ceiling. -/
theorem fieldBaseSlots {c : Constants} {x : Realized c}
    (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)
    (hS : A.Rs ≤ 1/2) (D : ℝ) (hD : 0 ≤ D) (m l n : ℕ) :
    ∃ C : Spins (2+m) → Spins (2+l) → ℝ, ∀ i j,
      LowerClockSlotAbsoluteBound p
        (lowerClock_cutKernel D (adjustedPairAndMarksBlock A c (2+m) (2+l)))
        n i j (C i j) := by
  by_cases h₂₂ : (2+m, 2+l) = (2, 2)
  · have hm : m = 0 := by have h := congrArg Prod.fst h₂₂; omega
    have hl : l = 0 := by have h := congrArg Prod.snd h₂₂; omega
    subst m l
    have hK : adjustedPairAndMarksBlock A c 2 2 = pairKernel A c true := by
      simp [adjustedPairAndMarksBlock, originalMarkBlock, addedMarkBlock]
    rw [hK]
    have hm := measurable_pairKernel A c true
    have hs := pairFibreSchurBound_of_energy_normalized
      (pairFibreSchurBound_energyNormalized A c true D)
    have h (i j : Spins 2) : ∃ R, LowerClockSlotAbsoluteBound p (m := 0) (l := 0)
        (lowerClock_cutKernel D (pairKernel A c true)) n i j R := by
      obtain ⟨C, L, hCL⟩ := pairWeightedMarginals_of_fibreSchur p _ hm hs i j
      exact ⟨Real.sqrt C * Real.sqrt L, lowerClock_pairSlot_bound p _ hm D n i j hCL⟩
    choose R hR using h
    exact ⟨R, hR⟩
  by_cases h₂₃ : (2+m, 2+l) = (2, 3)
  · have hm : m = 0 := by have h := congrArg Prod.fst h₂₃; omega
    have hl : l = 1 := by have h := congrArg Prod.snd h₂₃; omega
    subst m l
    have hK : adjustedPairAndMarksBlock A c 2 3 = marked A c false + addedMarkKernel A c := by
      simp [adjustedPairAndMarksBlock, pairOnlyBlock]
    rw [hK]
    obtain ⟨R, _, hR⟩ := fieldBaseMarked p A hA hS D hD n
    exact ⟨fun _ _ => R, hR⟩
  by_cases h₃₂ : (2+m, 2+l) = (3, 2)
  · have hm : m = 1 := by have h := congrArg Prod.fst h₃₂; omega
    have hl : l = 0 := by have h := congrArg Prod.snd h₃₂; omega
    subst m l
    have hK : adjustedPairAndMarksBlock A c 3 2 =
        fun q p j i => conj ((marked A c false + addedMarkKernel A c) p q i j) := by
      funext q u j i
      simp [adjustedPairAndMarksBlock, pairOnlyBlock, map_add]
    rw [hK]
    obtain ⟨R, _, hR⟩ := fieldBaseMarked p A hA hS D hD n
    exact ⟨fun _ _ => R, fun i j => lowerClock_cutSlot_swapped p _ D j i (hR j i)⟩
  have hK : adjustedPairAndMarksBlock A c (2+m) (2+l) = 0 := by
    simp [adjustedPairAndMarksBlock, pairOnlyBlock, originalMarkBlock, addedMarkBlock, h₂₂, h₂₃, h₃₂]
  rw [hK]
  exact ⟨fun _ _ => 0, lowerClock_zeroSlot_bound p m l n D⟩

end QG.Scalar.Scattering
