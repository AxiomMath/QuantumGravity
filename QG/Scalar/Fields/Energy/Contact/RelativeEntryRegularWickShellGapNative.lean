import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapGeometry

/-! Polynomial derivative bounds for the literal real unit-shell cutoff. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open private wickShell_radius_continuous from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapOffPlane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev wickShell_p₁ : WickShellMomenta E →L[ℝ] E :=
  ContinuousLinearMap.fst ℝ E (E × E)
private abbrev wickShell_p₂ : WickShellMomenta E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
private abbrev wickShell_p₃ : WickShellMomenta E →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))

omit [FiniteDimensional ℝ E] in
private theorem wickShell_projection_norms :
    ‖(wickShell_p₁ : WickShellMomenta E →L[ℝ] E)‖ ≤ 1 ∧
    ‖(wickShell_p₂ : WickShellMomenta E →L[ℝ] E)‖ ≤ 1 ∧
    ‖(wickShell_p₃ : WickShellMomenta E →L[ℝ] E)‖ ≤ 1 := by
  refine ⟨ContinuousLinearMap.norm_fst_le _ _ _, ?_, ?_⟩
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    simpa only [one_mul] using mul_le_mul (ContinuousLinearMap.norm_fst_le _ _ _)
      (ContinuousLinearMap.norm_snd_le _ _ _)
      (norm_nonneg (ContinuousLinearMap.snd ℝ E (E × E))) zero_le_one
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    simpa only [one_mul] using mul_le_mul (ContinuousLinearMap.norm_snd_le _ _ _)
      (ContinuousLinearMap.norm_snd_le _ _ _)
      (norm_nonneg (ContinuousLinearMap.snd ℝ E (E × E))) zero_le_one

omit [FiniteDimensional ℝ E] in
private theorem wickShell_norm_comp_projection (P : WickShellMomenta E →L[ℝ] E)
    (hP : ‖P‖ ≤ 1) {q : WickShellMomenta E} (hq : P q ≠ 0) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun x => ‖P x‖) q‖ ≤ ‖iteratedFDeriv ℝ i (fun y : E => ‖y‖) (P q)‖ := by
  let s : Set E := {z | z ≠ 0}
  have hOpen : IsOpen s := isOpen_ne_fun continuous_id continuous_const
  have hPre : IsOpen (P ⁻¹' s) := hOpen.preimage P.continuous
  have hs : ContDiffOn ℝ ∞ (fun z : E => ‖z‖) s :=
    fun z hz => (contDiffAt_id.norm ℝ hz).contDiffWithinAt
  have h := P.iteratedFDerivWithin_comp_right hs hOpen.uniqueDiffOn hPre.uniqueDiffOn hq
    (show (i : ℕ∞ω) ≤ ∞ by simp)
  rw [iteratedFDerivWithin_of_isOpen i hPre hq, iteratedFDerivWithin_of_isOpen i hOpen hq] at h
  change iteratedFDeriv ℝ i (fun x => ‖P x‖) q = _ at h
  rw [h]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const, Finset.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hP)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem wickShell_eachLeg_le_one (q : WickShellMomenta E) (hq : q ∈ WickShellUnitShell E) :
    ‖q.1‖ ≤ 1 ∧ ‖q.2.1‖ ≤ 1 ∧ ‖q.2.2‖ ≤ 1 := by
  have h : ‖q.1‖^2 + ‖q.2.1‖^2 + ‖q.2.2‖^2 ≤ 1^2 := (Real.sqrt_le_iff.mp hq.2).2
  exact ⟨by nlinarith [sq_nonneg ‖q.2.1‖, sq_nonneg ‖q.2.2‖],
    by nlinarith [sq_nonneg ‖q.1‖, sq_nonneg ‖q.2.2‖],
    by nlinarith [sq_nonneg ‖q.1‖, sq_nonneg ‖q.2.1‖]⟩

set_option maxHeartbeats 800000 in
/-- The signed gap divided by the shell radius, with no momentum-plane
constraint. In the region where all three lower-leg ramps can be active,
each derivative costs at most a fixed multiple of the inverse leg scale. -/
theorem relativeEntry_wickShell_normalizedGapJet_bound (N : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {ℓ : ℝ}, 1 ≤ ℓ → ∀ q ∈ WickShellUnitShell E,
      relativeEntry_wickShellShellRadius q / ℓ ≤ ‖q.1‖ →
      relativeEntry_wickShellShellRadius q / ℓ ≤ ‖q.2.1‖ →
      relativeEntry_wickShellShellRadius q / ℓ ≤ ‖q.2.2‖ →
      ∀ i, 1 ≤ i → i ≤ N →
      ‖iteratedFDeriv ℝ i (fun y : WickShellMomenta E =>
        (‖y.1‖ + ‖y.2.1‖ - ‖y.2.2‖) / relativeEntry_wickShellShellRadius y) q‖ ≤ (D*ℓ)^i := by
  obtain ⟨C,hC,hNorm⟩ := relativeEntry_wickShell_normJet_bound (E := E) N
  obtain ⟨A,hA,hInv⟩ := relativeEntry_wickShell_radiusJet_bound (E := E) (f := fun v => v⁻¹)
    (fun v hv => contDiffAt_id.inv (show v ≠ 0 by linarith [hv.1])) N
  refine ⟨3*C*A*8, by nlinarith, ?_⟩
  intro ℓ hℓ q hq h₁ h₂ h₃ i hi hiN
  have hℓp : 0 < ℓ := by linarith
  have hℓ0 : 0 ≤ ℓ := hℓp.le
  have hqPos : 0 < relativeEntry_wickShellShellRadius q := by linarith [hq.1]
  have hRatio : 0 < relativeEntry_wickShellShellRadius q / ℓ := div_pos hqPos hℓp
  have hSingle (P : WickShellMomenta E →L[ℝ] E) (hP : ‖P‖ ≤ 1)
      (hLower : relativeEntry_wickShellShellRadius q / ℓ ≤ ‖P q‖) (hUpper : ‖P q‖ ≤ 1) :
      ∀ j ≤ i, ‖iteratedFDeriv ℝ j (fun y => ‖P y‖) q‖ ≤ C * (4*ℓ)^j := by
    intro j hj
    have hPos := hRatio.trans_le hLower
    have hRecip : ‖P q‖⁻¹ ≤ 4*ℓ := by
      rw [← one_div]
      apply (div_le_iff₀ hPos).mpr
      calc
        1 ≤ 4 * relativeEntry_wickShellShellRadius q := by linarith [hq.1]
        _ ≤ (4*ℓ) * ‖P q‖ := by
          have h := (div_le_iff₀ hℓp).mp hLower
          nlinarith
    refine (wickShell_norm_comp_projection P hP (norm_pos_iff.mp hPos) j).trans
      ((hNorm j (hj.trans hiN) _ (norm_pos_iff.mp hPos)).trans ?_)
    calc
      _ ≤ C * ‖P q‖ * (4*ℓ)^j := by gcongr
      _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        exact mul_le_of_le_one_left (by positivity) hUpper
  obtain ⟨hP₁,hP₂,hP₃⟩ := wickShell_projection_norms (E := E)
  obtain ⟨hQ₁,hQ₂,hQ₃⟩ := wickShell_eachLeg_le_one q hq
  have hB₁ := hSingle wickShell_p₁ hP₁ h₁ hQ₁
  have hB₂ := hSingle wickShell_p₂ hP₂ h₂ hQ₂
  have hB₃ := hSingle wickShell_p₃ hP₃ h₃ hQ₃
  have hq₁ : q.1 ≠ 0 := norm_pos_iff.mp (hRatio.trans_le h₁)
  have hq₂ : q.2.1 ≠ 0 := norm_pos_iff.mp (hRatio.trans_le h₂)
  have hq₃ : q.2.2 ≠ 0 := norm_pos_iff.mp (hRatio.trans_le h₃)
  have hS₁ : ContDiffAt ℝ ∞ (fun y : WickShellMomenta E => ‖y.1‖) q := contDiffAt_fst.norm ℝ hq₁
  have hS₂ : ContDiffAt ℝ ∞ (fun y : WickShellMomenta E => ‖y.2.1‖) q :=
    (contDiffAt_fst.comp q contDiffAt_snd).norm ℝ hq₂
  have hS₃ : ContDiffAt ℝ ∞ (fun y : WickShellMomenta E => ‖y.2.2‖) q :=
    (contDiffAt_snd.comp q contDiffAt_snd).norm ℝ hq₃
  let S := fun y : WickShellMomenta E => ‖y.1‖ + ‖y.2.1‖ - ‖y.2.2‖
  let U := fun y : WickShellMomenta E => (relativeEntry_wickShellShellRadius y)⁻¹
  have hS : ContDiffAt ℝ ∞ S q := (hS₁.add hS₂).sub hS₃
  have hU : ContDiffAt ℝ ∞ U q := (relativeEntry_wickShell_radius_smooth q hqPos).inv hqPos.ne'
  have hSbound (j : ℕ) (hj : j ≤ i) : ‖iteratedFDeriv ℝ j S q‖ ≤ (3*C) * (4*ℓ)^j := by
    unfold S
    rw [fun_iteratedFDeriv_sub_apply ((hS₁.add hS₂).of_le (by simp)) (hS₃.of_le (by simp)),
      fun_iteratedFDeriv_add_apply (hS₁.of_le (by simp)) (hS₂.of_le (by simp))]
    let F₁ := iteratedFDeriv ℝ j (fun y => ‖wickShell_p₁ y‖) q
    let F₂ := iteratedFDeriv ℝ j (fun y => ‖wickShell_p₂ y‖) q
    let F₃ := iteratedFDeriv ℝ j (fun y => ‖wickShell_p₃ y‖) q
    change ‖F₁ + F₂ - F₃‖ ≤ _
    calc
      _ ≤ ‖F₁ + F₂‖ + ‖F₃‖ := norm_sub_le (F₁ + F₂) F₃
      _ ≤ ‖F₁‖ + ‖F₂‖ + ‖F₃‖ := add_le_add (norm_add_le F₁ F₂) le_rfl
      _ ≤ _ := (add_le_add (add_le_add (hB₁ j hj) (hB₂ j hj)) (hB₃ j hj)).trans_eq (by ring)
  have hUbound (j : ℕ) (hj : j ≤ i) : ‖iteratedFDeriv ℝ j U q‖ ≤ A * (4*ℓ)^j :=
    (hInv j (hj.trans hiN) q hq).trans (le_mul_of_one_le_right (by linarith)
      (one_le_pow₀ (by linarith)))
  have hProd := relativeEntry_wickShell_smul_bound (hS.of_le (by simp)) (hU.of_le (by simp))
    (m := i) (show 0 ≤ 3*C by linarith) (show 0 ≤ A by linarith) (show 0 ≤ 4*ℓ by positivity)
    hSbound hUbound
  change ‖iteratedFDeriv ℝ i (fun y => S y * U y) q‖ ≤ _
  refine hProd.trans ?_
  rw [show 2*(4*ℓ) = 8*ℓ by ring, show 3*C*A*8*ℓ = (3*C*A)*(8*ℓ) by ring]
  have hBase : 1 ≤ 3*C*A := by
    calc
      1 ≤ 3 := by norm_num
      _ ≤ 3*C := le_mul_of_one_le_right (by norm_num) hC
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hA
  calc
    _ ≤ (3*C*A)^i * (8*ℓ)^i := mul_le_mul_of_nonneg_right
      (by simpa only [pow_one] using pow_le_pow_right₀ hBase hi) (by positivity)
    _ = _ := (mul_pow _ _ _).symm


omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem wickShell_unit_cutoff_flat (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {h ℓ : ℝ} (hℓ : 0 < ℓ) (q : WickShellMomenta E)
    (hq : ¬ (q ∈ WickShellUnitShell E ∧
      relativeEntry_wickShellShellRadius q / ℓ ≤ ‖q.1‖ ∧
      relativeEntry_wickShellShellRadius q / ℓ ≤ ‖q.2.1‖ ∧
      relativeEntry_wickShellShellRadius q / ℓ ≤ ‖q.2.2‖)) :
    relativeEntry_wickShellGapCutoff R ρ h ℓ 1 =ᶠ[𝓝 q] fun _ => 0 := by
  let v : WickShellMomenta E → ℝ := relativeEntry_wickShellShellRadius
  by_cases hBand : q ∈ WickShellUnitShell E
  · have hv : 0 < v q := by linarith [hBand.1]
    have hLeg (P : WickShellMomenta E → E) (hP : Continuous P) (h : ‖P q‖ < v q / ℓ) :
        ∀ᶠ y in 𝓝 q, R.μ (ℓ * ‖P y‖ / v y) = 0 := by
      have hOpen : IsOpen {y : WickShellMomenta E | ‖P y‖ < v y / ℓ} :=
        isOpen_lt hP.norm (wickShell_radius_continuous.div_const _)
      have hPos : IsOpen {y : WickShellMomenta E | 0 < v y} :=
        isOpen_lt continuous_const wickShell_radius_continuous
      filter_upwards [hOpen.mem_nhds h, hPos.mem_nhds hv] with y hy hyv
      refine R.zero _ ((div_le_iff₀ (show 0 < v y from hyv)).mpr ?_)
      rw [one_mul, mul_comm]
      exact (le_div_iff₀ hℓ).mp (show ‖P y‖ < v y / ℓ from hy).le
    push Not at hq
    have hFail := hq hBand
    by_cases h₁ : v q / ℓ ≤ ‖q.1‖
    · by_cases h₂ : v q / ℓ ≤ ‖q.2.1‖
      · filter_upwards [hLeg (fun y => y.2.2) (continuous_snd.comp continuous_snd)
          (hFail h₁ h₂)] with y hy
        dsimp only [v] at hy
        simp [relativeEntry_wickShellGapCutoff, hy]
      · filter_upwards [hLeg (fun y => y.2.1) (continuous_fst.comp continuous_snd)
          (lt_of_not_ge h₂)] with y hy
        dsimp only [v] at hy
        simp [relativeEntry_wickShellGapCutoff, hy]
    · filter_upwards [hLeg Prod.fst continuous_fst (lt_of_not_ge h₁)] with y hy
      dsimp only [v] at hy
      simp [relativeEntry_wickShellGapCutoff, hy]
  · by_cases hv : 1/4 ≤ v q
    · have hHigh : 1 < v q := lt_of_not_ge fun h => hBand ⟨hv,h⟩
      have hOpen : IsOpen {y : WickShellMomenta E | 1 < v y} :=
        isOpen_lt continuous_const wickShell_radius_continuous
      filter_upwards [hOpen.mem_nhds hHigh] with y hy
      simp [relativeEntry_wickShellGapCutoff, hρ₁ _ (show 1 < relativeEntry_wickShellShellRadius y from hy).le]
    · have hLow : v q < 1/4 := lt_of_not_ge hv
      have hOpen : IsOpen {y : WickShellMomenta E | v y < 1/4} :=
        isOpen_lt wickShell_radius_continuous continuous_const
      filter_upwards [hOpen.mem_nhds hLow] with y hy
      simp [relativeEntry_wickShellGapCutoff, hρ₀ _ (show relativeEntry_wickShellShellRadius y < 1/4 from hy).le]

theorem relativeEntry_wickShell_smul_uniform {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → ℝ} {g : X → F} {x : X} {N : ℕ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ i ≤ N, ‖iteratedFDeriv ℝ i f x‖ ≤ A)
    (hG : ∀ i ≤ N, ‖iteratedFDeriv ℝ i g x‖ ≤ B)
    (i : ℕ) (hi : i ≤ N) :
    ‖iteratedFDeriv ℝ i (fun y => f y • g y) x‖ ≤ A * B * 2^N := by
  have h := relativeEntry_wickShell_smul_bound (hf.of_le (by simp)) (hg.of_le (by simp))
    (m := i) hA hB zero_le_one (L := 1)
    (fun j hj => by simpa using hF j (hj.trans hi)) (fun j hj => by simpa using hG j (hj.trans hi))
  simpa only [mul_one] using h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2*1) hi) (mul_nonneg hA hB))

/-- Every unit-shell derivative of the actual real cutoff through order N is bounded by a
polynomial independent of ℏ and of the shell. The estimate includes the globally zero
regions near singular legs. -/
theorem relativeEntry_wickShell_unitCutoffJet_bound (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h ℓ : ℝ}, 0 < h → 1 ≤ ℓ → ∀ i ≤ N, ∀ q : WickShellMomenta E,
      ‖iteratedFDeriv ℝ i (relativeEntry_wickShellGapCutoff R ρ h ℓ 1) q‖ ≤ C * ℓ^(5*N+1) := by
  obtain ⟨D,hD,hGapInput⟩ := relativeEntry_wickShell_normalizedGapJet_bound (E := E) N
  obtain ⟨A,hA,hInv⟩ := relativeEntry_wickShell_radiusJet_bound (E := E) (f := fun v => v⁻¹)
    (fun v hv => contDiffAt_id.inv (show v ≠ 0 by linarith [hv.1])) N
  obtain ⟨B,hB,hRad⟩ := relativeEntry_wickShell_radiusJet_bound (E := E) (f := ρ)
    (fun _ _ => hρ.contDiffAt) N
  obtain ⟨G,hG,hGap⟩ := relativeEntry_wickShell_gapComp_bounds (X := WickShellMomenta E) R N
  obtain ⟨L,hL,hLeg⟩ := relativeEntry_wickShell_legComp_bounds (X := WickShellMomenta E) (E := E)
    R (a := 1/4) (b := 1) (by norm_num) N
  obtain ⟨X₁,hX₁,hLeg₁⟩ := relativeEntry_wickShell_legMapJet_bound (E := E) wickShell_p₁ N
  obtain ⟨X₂,hX₂,hLeg₂⟩ := relativeEntry_wickShell_legMapJet_bound (E := E) wickShell_p₂ N
  obtain ⟨X₃,hX₃,hLeg₃⟩ := relativeEntry_wickShell_legMapJet_bound (E := E) wickShell_p₃ N
  let K := B * (A*G*(2*D)^N) * (L*X₁^N) * (L*X₂^N) * (L*X₃^N) * (2:ℝ)^(4*N)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro h ℓ hh hℓ i hi q
  have hℓp : 0 < ℓ := by linarith
  have hℓD : 1 ≤ D * ℓ := (le_mul_of_one_le_left hℓp.le hD).trans' hℓ
  by_cases hActive : q ∈ WickShellUnitShell E ∧
      relativeEntry_wickShellShellRadius q / ℓ ≤ ‖q.1‖ ∧
      relativeEntry_wickShellShellRadius q / ℓ ≤ ‖q.2.1‖ ∧
      relativeEntry_wickShellShellRadius q / ℓ ≤ ‖q.2.2‖
  · obtain ⟨hq,h₁,h₂,h₃⟩ := hActive
    let v : WickShellMomenta E → ℝ := relativeEntry_wickShellShellRadius
    let U := fun y => (v y)⁻¹
    let T := fun y : WickShellMomenta E => (‖y.1‖ + ‖y.2.1‖ - ‖y.2.2‖) / v y
    let radial := ρ ∘ v
    let gap := fun y => (ℓ * U y) * relativeEntry_wickShellGapProfile R (ℓ * T y)
    let leg (P : WickShellMomenta E →L[ℝ] E) := fun y => R.μ (ℓ * ‖P y‖ / v y)
    have hPos : 0 < v q := by linarith [hq.1]
    have hRatio : 0 < v q / ℓ := div_pos hPos hℓp
    have hV := relativeEntry_wickShell_radius_smooth q hPos
    have hU : ContDiffAt ℝ ∞ U q := hV.inv hPos.ne'
    have hT : ContDiffAt ℝ ∞ T q := by
      exact (((contDiffAt_fst.norm ℝ (norm_pos_iff.mp (hRatio.trans_le h₁))).add
        ((contDiffAt_fst.comp q contDiffAt_snd).norm ℝ (norm_pos_iff.mp (hRatio.trans_le h₂)))).sub
          ((contDiffAt_snd.comp q contDiffAt_snd).norm ℝ (norm_pos_iff.mp (hRatio.trans_le h₃)))).div
            hV hPos.ne'
    have hGS : ContDiffAt ℝ ∞ gap q :=
      (contDiffAt_const.mul hU).mul ((relativeEntry_wickShell_gapProfile_smooth R).contDiffAt.comp q
        (contDiffAt_const.mul hT))
    have hRS : ContDiffAt ℝ ∞ radial q := hρ.contDiffAt.comp q hV
    have hLS (P : WickShellMomenta E →L[ℝ] E) (hP : P q ≠ 0) :
        ContDiffAt ℝ ∞ (leg P) q := R.smooth.contDiffAt.comp q
      ((contDiffAt_const.mul (P.contDiff.contDiffAt.norm ℝ hP)).div hV hPos.ne')
    have hLS₁ := hLS wickShell_p₁ (norm_pos_iff.mp (hRatio.trans_le h₁))
    have hLS₂ := hLS wickShell_p₂ (norm_pos_iff.mp (hRatio.trans_le h₂))
    have hLS₃ := hLS wickShell_p₃ (norm_pos_iff.mp (hRatio.trans_le h₃))
    have hGB (j : ℕ) (hj : j ≤ N) :
        ‖iteratedFDeriv ℝ j gap q‖ ≤ A*G*(2*D)^N * ℓ^(2*N+1) := by
      have h := hGap hℓ hℓD (by linarith : 0 ≤ A) hj (hT.of_le (by simp))
        (hU.of_le (by simp)) (fun k hk hkj => hGapInput hℓ q hq h₁ h₂ h₃ k hk (hkj.trans hj))
        (fun k hkj => (hInv k (hkj.trans hj) q hq).trans
          (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hℓD)))
      refine h.trans ?_
      calc
        _ ≤ (ℓ*A)*G*(2*ℓ*(D*ℓ))^N := by
          gcongr
          exact (le_mul_of_one_le_left (by linarith) (show 1 ≤ 2*ℓ by linarith)).trans' hℓD
        _ = _ := by
          rw [show 2*ℓ*(D*ℓ) = (2*D)*ℓ^2 by ring, mul_pow, ← pow_mul, pow_succ]
          ring
    have hLB (P : WickShellMomenta E →L[ℝ] E) {X : ℝ} (hX : 1 ≤ X)
        (hPX : ∀ j ≤ N, ‖iteratedFDeriv ℝ j (fun y => (P y, v y)) q‖ ≤ X) (j : ℕ) (hj : j ≤ N) :
        ‖iteratedFDeriv ℝ j (leg P) q‖ ≤ L*X^N * ℓ^N := by
      have h := hLeg hℓ (by linarith : 0 ≤ X) hj
        ((P.contDiff.contDiffAt.prodMk hV).of_le (by simp)) hq
        (fun k hk hkj => (hPX k (hkj.trans hj)).trans
          (by simpa only [pow_one] using pow_le_pow_right₀ hX hk))
      refine h.trans ?_
      calc
        _ ≤ L*(ℓ*X)^N := by gcongr; exact (le_mul_of_one_le_left (by linarith) hℓ).trans' hX
        _ = _ := by rw [mul_pow]; ring
    have hRBound (j : ℕ) (hj : j ≤ N) : ‖iteratedFDeriv ℝ j radial q‖ ≤ B := hRad j hj q hq
    have hLB₁ := hLB wickShell_p₁ hX₁ (fun j hj => hLeg₁ j hj q hq)
    have hLB₂ := hLB wickShell_p₂ hX₂ (fun j hj => hLeg₂ j hj q hq)
    have hLB₃ := hLB wickShell_p₃ hX₃ (fun j hj => hLeg₃ j hj q hq)
    have hRG := relativeEntry_wickShell_smul_uniform hRS hGS (by linarith) (by positivity) hRBound hGB
    have h12 := relativeEntry_wickShell_smul_uniform hLS₁ hLS₂ (by positivity) (by positivity) hLB₁ hLB₂
    have h123 := relativeEntry_wickShell_smul_uniform (hLS₁.mul hLS₂) hLS₃
      (by positivity) (by positivity) h12 hLB₃
    have hAll := relativeEntry_wickShell_smul_uniform (hRS.mul hGS) ((hLS₁.mul hLS₂).mul hLS₃)
      (by positivity) (by positivity) hRG h123 i hi
    have hEv : relativeEntry_wickShellGapCutoff R ρ h ℓ 1 =ᶠ[𝓝 q]
          fun y => (radial y * gap y) * ((leg wickShell_p₁ y * leg wickShell_p₂ y) * leg wickShell_p₃ y) := by
      have hOpen : IsOpen {y : WickShellMomenta E | 0 < v y} :=
        isOpen_lt continuous_const wickShell_radius_continuous
      filter_upwards [hOpen.mem_nhds hPos] with y hy
      simpa [radial, gap, leg, T, U, v, div_eq_mul_inv] using
        (relativeEntry_wickShell_cutoff_profile R ρ hh hℓp y hy (r := 1))
    rw [(hEv.iteratedFDeriv ℝ i).eq_of_nhds]
    refine hAll.trans_eq ?_
    dsimp only [K]
    rw [show 5*N+1 = (2*N+1)+N+N+N by omega, show 4*N = N+N+N+N by omega]
    simp only [pow_add]
    ring
  · have hz := wickShell_unit_cutoff_flat R ρ hρ₀ hρ₁ hℓp q hActive (h := h)
    rw [(hz.iteratedFDeriv ℝ i).eq_of_nhds]
    cases i with
    | zero => simp [K]; positivity
    | succ i => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; positivity

end QG.Scalar.Fields
