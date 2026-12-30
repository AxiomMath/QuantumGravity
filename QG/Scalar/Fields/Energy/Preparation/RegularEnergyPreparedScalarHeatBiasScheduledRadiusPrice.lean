import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledSixPrice

/-! Finite derivative costs for the selected implicit radius. -/

noncomputable section

open Filter Function Set
open scoped ContDiff Nat Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeRadialRatio OuterSixSphereDifferential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def inwardPartial :
    ((E × ℝ) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  -(ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)

private def radialPartial : ((E × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (0, 1)

private theorem inwardPartial_norm : ‖(inwardPartial (E := E))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
  change ‖-(T.comp (ContinuousLinearMap.inl ℝ E ℝ))‖ ≤ 1 * ‖T‖
  rw [norm_neg, one_mul]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E ℝ))

private theorem radialPartial_norm : ‖(radialPartial (E := E))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
  have h : ‖((0, 1) : E × ℝ)‖ = 1 := by simp [Prod.norm_def]
  simpa [radialPartial, h, one_mul] using T.le_opNorm ((0, 1) : E × ℝ)

private theorem scheduled_partial_price {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : ((E × ℝ) →L[ℝ] ℝ) →L[ℝ] V) (hT : ‖T‖ ≤ 1)
    {F : E × ℝ → ℝ} {O : Set (E × ℝ)} (hO : IsOpen O)
    {n : ℕ} (hF : ContDiffOn ℝ (n + 1 : ℕ) F O) :
    ContDiffOn ℝ n (T ∘ fderiv ℝ F) O ∧
      ∀ i ≤ n, ∀ x ∈ O, ‖iteratedFDeriv ℝ i (T ∘ fderiv ℝ F) x‖ ≤
        ‖iteratedFDeriv ℝ (i + 1) F x‖ := by
  have hFd : ContDiffOn ℝ n (fderiv ℝ F) O := hF.fderiv_of_isOpen hO (by simp)
  refine ⟨T.contDiff.comp_contDiffOn hFd, fun i hi x hx => ?_⟩
  calc
    _ ≤ ‖T‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ F) x‖ :=
      T.norm_iteratedFDeriv_comp_left ((hFd x hx).contDiffAt (hO.mem_nhds hx)) (by exact_mod_cast hi)
    _ ≤ ‖iteratedFDeriv ℝ i (fderiv ℝ F) x‖ := mul_le_of_le_one_left (norm_nonneg _) hT
    _ = _ := norm_iteratedFDeriv_fderiv

private theorem scheduled_implicit_fderiv {U : Set E} (hU : IsOpen U)
    {F : E × ℝ → ℝ} {ρ : E → ℝ} {p : E} (hp : p ∈ U)
    (hF : DifferentiableAt ℝ F (p, ρ p)) (hρ : DifferentiableAt ℝ ρ p)
    (hEq : ∀ q ∈ U, F (q, ρ q) = 0)
    (hd : radialPartial (fderiv ℝ F (p, ρ p)) ≠ 0) :
    fderiv ℝ ρ p =
      (radialPartial (fderiv ℝ F (p, ρ p)))⁻¹ • inwardPartial (fderiv ℝ F (p, ρ p)) := by
  have hev : (fun q => F (q, ρ q)) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hp] with q hq using hEq q hq
  have hZero := ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).congr_of_eventuallyEq hev).fderiv
  have hComp := (hF.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk hρ.hasFDerivAt)).fderiv
  ext v
  have h := congrArg (fun L : E →L[ℝ] ℝ => L v) (hComp.symm.trans hZero)
  change fderiv ℝ F (p, ρ p) (v, fderiv ℝ ρ p v) = 0 at h
  rw [show (v, fderiv ℝ ρ p v) = (v, 0) + (fderiv ℝ ρ p v) • ((0, 1) : E × ℝ) by simp,
    map_add, map_smul, smul_eq_mul] at h
  change fderiv ℝ ρ p v = (fderiv ℝ F (p, ρ p) (0, 1))⁻¹ * -(fderiv ℝ F (p, ρ p) (v, 0))
  change fderiv ℝ F (p, ρ p) (0, 1) ≠ 0 at hd
  rw [← div_eq_inv_mul, eq_div_iff hd]
  linarith only [h]

private theorem scheduled_partial_graph_price {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set E} {O : Set (E × ℝ)} (hU : IsOpen U) (hO : IsOpen O) {n : ℕ}
    {F : E × ℝ → ℝ} {ρ : E → ℝ}
    (hF : ContDiffOn ℝ (n + 1 : ℕ) F O) (hρ : ContDiffOn ℝ (n + 1 : ℕ) ρ U)
    (hGraph : MapsTo (fun p => (p, ρ p)) U O) {B C : ℝ} (hB : 1 ≤ B)
    (hFPrice : ∀ i, 1 ≤ i → i ≤ n + 1 → ∀ p ∈ U,
      ‖iteratedFDeriv ℝ i F (p, ρ p)‖ ≤ C)
    (hρPrice : ∀ i, 1 ≤ i → i ≤ n → ∀ p ∈ U, ‖iteratedFDeriv ℝ i ρ p‖ ≤ B ^ i)
    (T : ((E × ℝ) →L[ℝ] ℝ) →L[ℝ] V) (hT : ‖T‖ ≤ 1) :
    ContDiffOn ℝ n (fun p => T (fderiv ℝ F (p, ρ p))) U ∧
      ∀ i ≤ n, ∀ p ∈ U,
        ‖iteratedFDeriv ℝ i (fun q => T (fderiv ℝ F (q, ρ q))) p‖ ≤ (i ! : ℝ) * C * B ^ i := by
  obtain ⟨hP, hPrice⟩ := scheduled_partial_price T hT hO hF
  have hρ' : ContDiffOn ℝ n ρ U := hρ.of_le (by simp)
  have hBound (i : ℕ) (hi : i ≤ n) (p : E) (hp : p ∈ U) :
      ‖iteratedFDeriv ℝ i (T ∘ fderiv ℝ F) (p, ρ p)‖ ≤ C :=
    (hPrice i hi _ (hGraph hp)).trans (hFPrice (i + 1) (by omega) (by omega) p hp)
  simpa only [Function.comp_apply, max_eq_right hB] using
    regularHeatScheduled_graph_comp_price hU hO hρ' hP hGraph (zero_le_one.trans hB) hρPrice hBound

set_option maxHeartbeats 1000000 in
/-- The implicit derivative step uses composition through the currently
bounded radius graph and the inverse of the radial partial derivative. -/
theorem regularHeatScheduled_implicit_step {U : Set E} {O : Set (E × ℝ)}
    (hU : IsOpen U) (hO : IsOpen O) {n : ℕ} {F : E × ℝ → ℝ} {ρ : E → ℝ}
    (hF : ContDiffOn ℝ (n + 1 : ℕ) F O) (hρ : ContDiffOn ℝ (n + 1 : ℕ) ρ U)
    (hGraph : MapsTo (fun p => (p, ρ p)) U O) (hEq : ∀ p ∈ U, F (p, ρ p) = 0)
    {δ B C : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hFloor : ∀ p ∈ U, δ ≤ fderiv ℝ F (p, ρ p) (0, 1))
    (hFPrice : ∀ i, 1 ≤ i → i ≤ n + 1 → ∀ p ∈ U,
      ‖iteratedFDeriv ℝ i F (p, ρ p)‖ ≤ C)
    (hρPrice : ∀ i, 1 ≤ i → i ≤ n → ∀ p ∈ U, ‖iteratedFDeriv ℝ i ρ p‖ ≤ B ^ i) :
    ∀ p ∈ U, ‖iteratedFDeriv ℝ (n + 1) ρ p‖ ≤
      regularHeatScheduledQuotientPrice δ (max 1 ((n ! : ℝ) * C) * B)
        (fun i => (i ! : ℝ) * C * B ^ i) n := by
  let W (i : ℕ) : ℝ := (i ! : ℝ) * C * B ^ i
  let b := max 1 ((n ! : ℝ) * C) * B
  let g (p : E) := radialPartial (fderiv ℝ F (p, ρ p))
  let f (p : E) := inwardPartial (fderiv ℝ F (p, ρ p))
  obtain ⟨hg, hgPrice⟩ := scheduled_partial_graph_price hU hO hF hρ hGraph hB hFPrice hρPrice radialPartial radialPartial_norm
  obtain ⟨hf, hfPrice⟩ := scheduled_partial_graph_price hU hO hF hρ hGraph hB hFPrice hρPrice inwardPartial inwardPartial_norm
  have hgPower (i : ℕ) (hi₁ : 1 ≤ i) (hi : i ≤ n) (p : E) (hp : p ∈ U) :
      ‖iteratedFDeriv ℝ i g p‖ ≤ b ^ i := by
    refine (hgPrice i hi p hp).trans ?_
    have hP : (i ! : ℝ) * C ≤ max 1 ((n ! : ℝ) * C) ^ i := calc
      _ ≤ (n ! : ℝ) * C := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hC
      _ ≤ max 1 ((n ! : ℝ) * C) := le_max_right _ _
      _ ≤ _ := by simpa only [pow_one] using pow_le_pow_right₀ (le_max_left _ _) hi₁
    rw [show b ^ i = max 1 ((n ! : ℝ) * C) ^ i * B ^ i by exact mul_pow _ _ _]
    exact mul_le_mul_of_nonneg_right hP (pow_nonneg (zero_le_one.trans hB) _)
  obtain ⟨hInv, hInvPrice⟩ := regularHeatScheduled_reciprocal_bound hU hg hδ hFloor hgPower
  intro p hp
  have hIdentity : fderiv ℝ ρ =ᶠ[𝓝 p] fun q => (g q)⁻¹ • f q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    have hn : (↑(n + 1 : ℕ) : ℕ∞ω) ≠ 0 := by positivity
    exact scheduled_implicit_fderiv hU hq
      (((hF _ (hGraph hq)).contDiffAt (hO.mem_nhds (hGraph hq))).differentiableAt hn)
      (((hρ q hq).contDiffAt (hU.mem_nhds hq)).differentiableAt hn) hEq
      (hδ.trans_le (hFloor q hq)).ne'
  rw [← norm_iteratedFDeriv_fderiv, (hIdentity.iteratedFDeriv ℝ n).eq_of_nhds]
  have hProduct := norm_iteratedFDerivWithin_smul_le hInv hf hU.uniqueDiffOn hp (n := n) le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ hU hp] at hProduct
  refine hProduct.trans ?_
  conv_rhs => rw [regularHeatScheduledQuotientPrice, ← Finset.sum_range_reflect]
  refine Finset.sum_le_sum fun i hi => ?_
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hin, Nat.choose_symm hin]
  calc
    _ ≤ (n.choose i : ℝ) * regularHeatScheduledReciprocalPrice δ b i * W (n - i) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hInvPrice i hin p hp) (Nat.cast_nonneg _))
        (hfPrice (n - i) (Nat.sub_le _ _) p hp) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hInvPrice i hin p hp)))
    _ = _ := mul_right_comm _ _ _

/-- A nondecreasing base for the finite implicit derivative profile. Each step
uses the bound at lower orders in the area-radius equation. -/
def regularHeatScheduledImplicitBase (δ C : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    let B := regularHeatScheduledImplicitBase δ C n
    max B (regularHeatScheduledQuotientPrice δ (max 1 ((n ! : ℝ) * C) * B)
      (fun i => (i ! : ℝ) * C * B ^ i) n)

/-- The implicit derivative base is at least one at every order. -/
theorem regularHeatScheduled_implicit_base_one_le (δ C : ℝ) (n : ℕ) :
    1 ≤ regularHeatScheduledImplicitBase δ C n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

/-- Every positive derivative order through k of an existing implicit branch
is bounded by the corresponding power of the displayed common base. -/
theorem regularHeatScheduled_implicit_profile {U : Set E} {O : Set (E × ℝ)}
    (hU : IsOpen U) (hO : IsOpen O) {k : ℕ} {F : E × ℝ → ℝ} {ρ : E → ℝ}
    (hF : ContDiffOn ℝ k F O) (hρ : ContDiffOn ℝ k ρ U)
    (hGraph : MapsTo (fun p => (p, ρ p)) U O) (hEq : ∀ p ∈ U, F (p, ρ p) = 0)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hFloor : ∀ p ∈ U, δ ≤ fderiv ℝ F (p, ρ p) (0, 1))
    (hFPrice : ∀ i, 1 ≤ i → i ≤ k → ∀ p ∈ U, ‖iteratedFDeriv ℝ i F (p, ρ p)‖ ≤ C) :
    ∀ i, 1 ≤ i → i ≤ k → ∀ p ∈ U,
      ‖iteratedFDeriv ℝ i ρ p‖ ≤ regularHeatScheduledImplicitBase δ C k ^ i := by
  induction k with
  | zero => intro i hi₁ hi; omega
  | succ n ih =>
    have hOld := ih (hF.of_le (by simp)) (hρ.of_le (by simp))
      (fun i hi₁ hi => hFPrice i hi₁ (hi.trans (Nat.le_succ n)))
    let B := regularHeatScheduledImplicitBase δ C n
    let B' := regularHeatScheduledImplicitBase δ C (n + 1)
    have hB : 1 ≤ B := regularHeatScheduled_implicit_base_one_le δ C n
    have hB' : 1 ≤ B' := regularHeatScheduled_implicit_base_one_le δ C (n + 1)
    have hB_le : B ≤ B' := le_max_left _ _
    intro i hi₁ hi p hp
    by_cases hin : i ≤ n
    · exact (hOld i hi₁ hin p hp).trans (pow_le_pow_left₀ (zero_le_one.trans hB) hB_le i)
    · have heq : i = n + 1 := by omega
      subst i
      have hNext := regularHeatScheduled_implicit_step hU hO hF hρ hGraph hEq
        hδ hB hC hFloor hFPrice hOld p hp
      refine hNext.trans ((le_max_right B _).trans ?_)
      change B' ≤ B' ^ (n + 1)
      simpa only [pow_one] using pow_le_pow_right₀ hB' (Nat.succ_pos n)

end QG.Scalar.Fields
