import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapBounds

/-! Operator-norm derivatives of the geometric factors on the unit shell. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem relativeEntry_wickShell_compactJet_bound {K : Set X} (hK : IsCompact K)
    {f : X → Y} (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ N, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  have hCont (i : ℕ) : ContinuousOn (iteratedFDeriv ℝ i f) K :=
    fun x hx => ((hf x hx).continuousAt_iteratedFDeriv (k := i) (by simp)).continuousWithinAt
  choose C hC using fun i => hK.exists_bound_of_continuousOn (hCont i)
  refine ⟨1 + ∑ i ∈ Finset.range (N+1), |C i|, le_add_of_nonneg_right (by positivity), ?_⟩
  intro i hi x hx
  have hsum : |C i| ≤ ∑ j ∈ Finset.range (N+1), |C j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_range.mpr (by omega))
  exact ((hC i x hx).trans ((le_abs_self _).trans hsum)).trans
    (le_add_of_nonneg_left zero_le_one)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Homogeneity of the norm gives the inverse-power cost of approaching
one of the leg axes. The exponent is the exact scaling exponent. -/
theorem relativeEntry_wickShell_normJet_bound (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ N, ∀ x : E, x ≠ 0 →
      ‖iteratedFDeriv ℝ i (fun y : E => ‖y‖) x‖ ≤ C * ‖x‖ * (‖x‖⁻¹)^i := by
  obtain ⟨C,hC,hS⟩ := relativeEntry_wickShell_compactJet_bound
    (isCompact_sphere (0 : E) 1) (f := fun y : E => ‖y‖)
    (fun x hx => contDiffAt_id.norm ℝ (show x ≠ 0 from by
      intro h
      simp [h] at hx)) N
  refine ⟨C,hC,?_⟩
  intro i hi x hx
  let a := ‖x‖⁻¹
  let L : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  let s : Set E := {y | y ≠ 0}
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hx)
  have hOpen : IsOpen s := isOpen_ne_fun continuous_id continuous_const
  have hSmo : ContDiffOn ℝ ∞ (fun y : E => ‖y‖) s :=
    fun y hy => (contDiffAt_id.norm ℝ hy).contDiffWithinAt
  have hxs : x ∈ L ⁻¹' s := smul_ne_zero ha.ne' hx
  have hLs : L x ∈ s := hxs
  have hPre : IsOpen (L ⁻¹' s) := hOpen.preimage L.continuous
  have hComp := L.iteratedFDerivWithin_comp_right hSmo hOpen.uniqueDiffOn
    hPre.uniqueDiffOn hxs (show (i : ℕ∞ω) ≤ ∞ by simp)
  rw [iteratedFDerivWithin_of_isOpen i hPre hxs, iteratedFDerivWithin_of_isOpen i hOpen hLs]
    at hComp
  have hEq : (fun y : E => ‖L y‖) = fun y => a • ‖y‖ := by
    funext y
    exact (norm_smul a y).trans (by rw [Real.norm_of_nonneg ha.le]; rfl)
  have hLball : L x ∈ Metric.sphere (0 : E) 1 := by
    change dist (a • x) 0 = 1
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ha.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  change iteratedFDeriv ℝ i (fun y : E => ‖L y‖) x = _ at hComp
  rw [hEq, iteratedFDeriv_const_smul_apply' (f := fun y : E => ‖y‖) ((contDiffAt_id.norm ℝ hx).of_le
    (by simp : (i : ℕ∞ω) ≤ ∞))] at hComp
  have hNorm := (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ i (fun y : E => ‖y‖) (L x)) (fun _ => L))
  rw [← hComp, norm_smul, Real.norm_of_nonneg ha.le, Finset.prod_const, Finset.card_fin] at hNorm
  have hLn : ‖L‖ ≤ a := by
    change ‖a • ContinuousLinearMap.id ℝ E‖ ≤ a
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact mul_le_of_le_one_right ha.le ContinuousLinearMap.norm_id_le
  have h := hNorm.trans (mul_le_mul (hS i hi (L x) hLball)
    (pow_le_pow_left₀ (norm_nonneg _) hLn i) (by positivity) (by linarith))
  have h' := (le_div_iff₀ ha).mpr (by simpa only [mul_comm _ a] using h)
  rw [div_inv_eq_mul] at h'
  exact h'.trans_eq (by ring)

abbrev WickShellUnitShell (E : Type*) [NormedAddCommGroup E] : Set (WickShellMomenta E) :=
  {q | relativeEntry_wickShellShellRadius q ∈ Icc (1/4 : ℝ) 1}

private theorem wickShell_unitShell_compact : IsCompact (WickShellUnitShell E) := by
  have hCont : Continuous (relativeEntry_wickShellShellRadius : WickShellMomenta E → ℝ) := by
    unfold relativeEntry_wickShellShellRadius
    fun_prop
  have hClosed : IsClosed (WickShellUnitShell E) := isClosed_Icc.preimage hCont
  apply (isCompact_closedBall (0 : WickShellMomenta E) 1).of_isClosed_subset hClosed
  intro q hq
  have h := hq.2
  have hp : ‖q.1‖^2 + ‖q.2.1‖^2 + ‖q.2.2‖^2 ≤ 1^2 := by
    exact (Real.sqrt_le_iff.mp h).2
  simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  exact ⟨by nlinarith [sq_nonneg ‖q.2.1‖, sq_nonneg ‖q.2.2‖],
    by nlinarith [sq_nonneg ‖q.1‖, sq_nonneg ‖q.2.2‖],
    by nlinarith [sq_nonneg ‖q.1‖, sq_nonneg ‖q.2.1‖]⟩

theorem relativeEntry_wickShell_radiusJet_bound {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : ℝ → Y}
    (hf : ∀ r ∈ Icc (1/4 : ℝ) 1, ContDiffAt ℝ ∞ f r) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ N, ∀ q ∈ WickShellUnitShell E,
      ‖iteratedFDeriv ℝ i (f ∘ relativeEntry_wickShellShellRadius) q‖ ≤ C := by
  apply relativeEntry_wickShell_compactJet_bound wickShell_unitShell_compact _ N
  intro q hq
  exact (hf _ hq).comp q (relativeEntry_wickShell_radius_smooth q (by linarith [hq.1]))

/-- The three maps pairing a leg with the shell radius have shell-uniform
derivatives. Their bounds contain no lower-leg scale. -/
theorem relativeEntry_wickShell_legMapJet_bound (P : WickShellMomenta E →L[ℝ] E) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ N, ∀ q ∈ WickShellUnitShell E,
      ‖iteratedFDeriv ℝ i (fun z => (P z, relativeEntry_wickShellShellRadius z)) q‖ ≤ C := by
  apply relativeEntry_wickShell_compactJet_bound wickShell_unitShell_compact _ N
  intro q hq
  exact P.contDiff.contDiffAt.prodMk
    (relativeEntry_wickShell_radius_smooth q (by linarith [hq.1]))

end QG.Scalar.Fields
