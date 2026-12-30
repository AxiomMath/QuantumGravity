import QG.Scalar.Measurements.Area.Exterior.AreaExteriorLegendreDecay

/-! Uniform compact radial Sobolev prices for the outgoing expansion. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private iteratedDeriv_ofReal from QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialWaveHighFrequencySeedFinite
open private derivative_support from QG.Scalar.Measurements.Area.Exterior.AreaExteriorMomentProfile

private theorem exteriorInversePower_deriv_bound {a b : ℝ} (ha : 0 < a) (k m : ℕ) :
    ∃ D ≥ (0 : ℝ), ∀ r ∈ Icc a b, |iteratedDeriv m (fun r : ℝ => (r⁻¹)^k) r| ≤ D := by
  have hC : ContDiffOn ℝ ∞ (fun r : ℝ => (r⁻¹)^k) (Ioi 0) := by
    intro r hr
    exact ((contDiffAt_id.inv (show 0 < r from hr).ne').pow k).contDiffWithinAt
  have h := hC.continuousOn_iteratedDerivWithin (m := m) (by simp)
    (uniqueDiffOn_Ioi (0 : ℝ))
  have hC' : ContinuousOn (iteratedDeriv m (fun r : ℝ => (r⁻¹)^k)) (Ioi 0) :=
    h.congr (fun _ hr => (iteratedDerivWithin_of_isOpen isOpen_Ioi hr).symm)
  have hI : Icc a b ⊆ Ioi 0 := fun _ hr => ha.trans_le hr.1
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hC'.mono hI)
  exact ⟨max D 0, le_max_right _ _, fun r hr => (hD r hr).trans (le_max_left _ _)⟩

private theorem exteriorWeight_l1_budget {a b : ℝ} (ha : 0 < a) (k s : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ Icc a b →
      (∫ r, ‖iteratedDeriv s (fun r => (exteriorAngularWeight f k r : ℂ)) r‖) ≤
        C * ∑ i ∈ Finset.range (s+1), ∫ r, |iteratedDeriv (i+1) f r| := by
  choose D hD hDb using fun m => exteriorInversePower_deriv_bound (b := b) ha k m
  let C := ∑ i ∈ Finset.range (s+1), (s.choose i : ℝ) * D (s-i)
  have hC (i : ℕ) (hi : i ∈ Finset.range (s+1)) : (s.choose i : ℝ) * D (s-i) ≤ C :=
    Finset.single_le_sum (f := fun j => (s.choose j : ℝ) * D (s-j))
      (fun _ _ => mul_nonneg (by positivity) (hD _)) hi
  refine ⟨C, Finset.sum_nonneg (fun _ _ => mul_nonneg (by positivity) (hD _)),
    fun f hf hs => ?_⟩
  have hS : tsupport f ⊆ Ioi 0 := fun _ hr => ha.trans_le (hs hr).1
  have hF : ContDiff ℝ ∞ (exteriorAngularWeight f k) := exteriorAngularWeight_smooth hf hS k
  have hFW : tsupport (exteriorAngularWeight f k) ⊆ tsupport f :=
    tsupport_mul_subset_left.trans tsupport_deriv_subset
  have hPoint (r : ℝ) :
      |iteratedDeriv s (exteriorAngularWeight f k) r| ≤
        C * ∑ i ∈ Finset.range (s+1), |iteratedDeriv (i+1) f r| := by
    by_cases hr : r ∈ Icc a b
    · have hr₀ : 0 < r := ha.trans_le hr.1
      have hA : ContDiffAt ℝ s (deriv f) r :=
        (ContDiff.deriv' (n := ∞) (by simpa using hf)).contDiffAt.of_le (by simp)
      have hB : ContDiffAt ℝ s (fun x : ℝ => (x⁻¹)^k) r := (contDiffAt_id.inv hr₀.ne').pow k
      unfold exteriorAngularWeight
      rw [iteratedDeriv_fun_mul hA hB, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s.choose i),
        ← iteratedDeriv_succ']
      calc
        _ = ((s.choose i : ℝ) * |iteratedDeriv (s-i) (fun x : ℝ => (x⁻¹)^k) r|) *
            |iteratedDeriv (i+1) f r| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (hDb (s-i) r hr) (by positivity)).trans (hC i hi))
          (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hr (hs (hFW (derivative_support s h)))), abs_zero]
      exact mul_nonneg (Finset.sum_nonneg (fun _ _ => mul_nonneg (by positivity) (hD _)))
        (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hInt {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgS : tsupport g ⊆ Icc a b) (i : ℕ) :
      Integrable (fun r => |iteratedDeriv i g r|) := by
    apply (hg.continuous_iteratedDeriv i (by simp)).abs.integrable_of_hasCompactSupport
    have hK : HasCompactSupport (iteratedDeriv i g) :=
      isCompact_Icc.of_isClosed_subset isClosed_closure ((derivative_support i).trans hgS)
    exact hK.comp_left abs_zero
  simp only [iteratedDeriv_ofReal hF, Complex.norm_real, Real.norm_eq_abs]
  have h := integral_mono (hInt hF (hFW.trans hs) s)
    ((integrable_finsetSum _ fun i _ => hInt hf hs (i+1)).const_mul C) hPoint
  simpa only [integral_const_mul, integral_finsetSum _ (fun i _ => hInt hf hs (i+1))] using h

/-- The quantity used in the uniform degree estimate is controlled by
a fixed finite list of ordinary radial derivative L¹ prices. The
constant is independent of the profile and angular multiplicity. -/
theorem areaExteriorRadialCost_le {a b : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ Icc a b →
      areaExteriorRadialCost f n ≤ C * ∑ i ∈ Finset.range (n+2), ∫ r, |iteratedDeriv (i+1) f r| := by
  choose D hD hDb using fun k : ℕ => exteriorWeight_l1_budget (b := b) ha k (n+2-(k+1))
  obtain ⟨E,hE,hEb⟩ := exteriorWeight_l1_budget (b := b) ha (n+1) 0
  refine ⟨(∑ k ∈ Finset.range (n+2), D k) + 3*E,
    add_nonneg (Finset.sum_nonneg (fun k _ => hD k)) (mul_nonneg (by norm_num) hE),
    fun f hf hs => ?_⟩
  let price (i : ℕ) := ∫ r, |iteratedDeriv (i+1) f r|
  have hp (i : ℕ) : 0 ≤ price i := integral_nonneg fun _ => abs_nonneg _
  unfold areaExteriorRadialCost
  change _ ≤ _ * ∑ i ∈ Finset.range (n+2), price i
  rw [add_mul, Finset.sum_mul, mul_assoc]
  refine add_le_add (Finset.sum_le_sum fun k hk => ?_) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · refine (hDb k f hf hs).trans (mul_le_mul_of_nonneg_left ?_ (hD k))
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show n+2-(k+1)+1 ≤ n+2 by omega)) (fun i _ _ => hp i)
  · have h := hEb f hf hs
    simp only [Nat.zero_add, iteratedDeriv_zero, Complex.norm_real, Real.norm_eq_abs,
      Finset.sum_range_one, iteratedDeriv_one] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hE)
    simpa only [price, Nat.zero_add, iteratedDeriv_one] using
      (Finset.single_le_sum (f := price) (fun i _ => hp i) (Finset.mem_range.mpr (show 0 < n+2 by omega)))

end QG.Scalar.Laboratory
