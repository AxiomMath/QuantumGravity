import QG.Scalar.Fields.Returns.Closing.RareReturnColourInstalledFlows
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicGraphStage
import QG.Scalar.Scattering.Products.PoleRotation

/-! The same two strong limits used in the physical pole give the
scaled flows on all fixed energy graphs under the original count cap. -/

noncomputable section

open Filter Set MeasureTheory NormedSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open scoped ContDiff Topology InnerProductSpace

/-- The strong limits of the original window forms fix the inverse of each
time-one group on the same carrier. -/
private theorem splitting_timeOne_inverse {N : ℕ} (C : WickVertexCubeFamily N)
    {c : Constants} (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (hd : 25 ≤ w.d) {H : Hilbert} (S : Sectors H) (i : Fin 2)
    (U : ℕ → ℕ → Op H) (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H) :
    let r (n : ℕ) := (2 : ℝ)^(w.d+n)
    let ℓ n := wickVertexDyadicStageLength (w.J n)
    let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
    (∀ j n u v, ⟪u, U j n v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ
      (r n) (ℓ n) (w.I n) S (w.cap n) (w.F n) (D j) u v) →
    (∀ M (t : ℝ) (u : H.E),
      let A (j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
        wickVertexDyadic_projectedShell S c.hbar (w.C₁/r n) (w.C₂/(r n)^2)
          (U j n + (U j n).adjoint)
      Tendsto (fun j => exp (((t : ℂ) * Complex.I) • A j) u) atTop (𝓝 (W M t u))) →
    (∀ u : H.E, TendstoUniformly (fun M t => W M (-t/c.hbar) u) (fun t => V t u) atTop) →
    (V 1).symm = V (-1) := by
  intro r ℓ D hU hW hV
  obtain ⟨U', hU', W', V', _, hW', hLaw, _, _, _, hV', _, _⟩ :=
    wickVertexDyadic_physicalColourGroup C c R hρ hρ₀ hρ₁ S hd w.J w.stage
      w.I w.cap w.F w.bounded w.cutoff w.energy w.square i w.meets w.covers
  have hUU : U' = U := by
    funext j n
    ext v
    apply ext_inner_left ℂ
    intro u
    exact (hU' j n u v).trans (hU j n u v).symm
  subst U'
  have hWW (M : ℕ) (t : ℝ) (u : H.E) : W M t u = W' M t u :=
    tendsto_nhds_unique (hW M t u) (hW' M t u)
  have hVV (t : ℝ) (u : H.E) : V t u = V' t u := by
    refine tendsto_nhds_unique ((hV u).tendsto_at t) (((hV' u).tendsto_at t).congr ?_)
    exact fun M => (hWW M (-t/c.hbar) u).symm
  have hZero (u : H.E) : V' 0 u = u :=
    (V' 0).injective (by simpa only [add_zero] using hLaw 0 0 u)
  ext u
  apply (V 1).injective
  rw [LinearIsometryEquiv.apply_symm_apply, hVV (-1), hVV 1, hLaw]
  simpa only [add_neg_cancel] using (hZero u).symm

private theorem splitting_stagePrice_bound (m : ℕ) :
    ∃ B > (0 : ℝ), ∀ j ≥ (3 : ℝ),
      wickVertexDyadicStageLength j ^ m * (Real.sqrt 3 * j^(-1/16 : ℝ)) ≤ B := by
  obtain ⟨u, hu⟩ := eventually_atTop.mp
    ((wickVertexDyadic_graphStage_tendsto m).eventually_le_const (by norm_num : (0 : ℝ) < 1))
  let T := max 3 u
  let B := max 1 (wickVertexDyadicStageLength T ^ m * Real.sqrt 3)
  refine ⟨B, zero_lt_one.trans_le (le_max_left _ _), fun j hj => ?_⟩
  rcases le_total T j with h | h
  · exact (hu j ((le_max_right (3 : ℝ) u).trans h)).trans (le_max_left _ _)
  · have hj₁ : 1 ≤ j := by linarith
    have hT : 1 ≤ T := (by norm_num : (1 : ℝ) ≤ 3).trans (le_max_left _ _)
    have hlj := Real.log_nonneg hj₁
    have hlT := Real.log_nonneg hT
    have hlen : wickVertexDyadicStageLength j ≤ wickVertexDyadicStageLength T := by
      unfold wickVertexDyadicStageLength
      have hlog : Real.log j ≤ Real.log T := Real.log_le_log (by linarith) h
      have hlog' : Real.log (1 + Real.log j) ≤ Real.log (1 + Real.log T) :=
        Real.log_le_log (by positivity) (add_le_add le_rfl hlog)
      exact add_le_add le_rfl hlog'
    have hlen₀ : 0 ≤ wickVertexDyadicStageLength j := by
      unfold wickVertexDyadicStageLength
      linarith [Real.log_nonneg (show 1 ≤ 1+Real.log j by linarith)]
    have hpow : j^(-1/16 : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hj₁
        (by norm_num : (-1/16 : ℝ) ≤ 0)
    have hpos : 0 ≤ Real.sqrt 3 * j^(-1/16 : ℝ) := by positivity
    have hle : Real.sqrt 3 * j^(-1/16 : ℝ) ≤ Real.sqrt 3 :=
      mul_le_of_le_one_right (Real.sqrt_nonneg _) hpow
    exact (mul_le_mul (pow_le_pow_left₀ hlen₀ hlen m) hle hpos
      (pow_nonneg (hlen₀.trans hlen) _)).trans (le_max_right _ _)

/-- The paid scale graph is recovered from the original window forms and
both strong limits. The all-orders statement keeps the window and the
count multiplier fixed as the energy order varies. -/
theorem rareReturn_splittingWindow_scaledFlows {N : ℕ} (C : WickVertexCubeFamily N)
    {c : Constants} (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (hd : 25 ≤ w.d)
    (hcap : ∀ n, w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊)
    {H : Hilbert} (S : Sectors H) (Z : Unitary H H) (hZ : w.Rotation C R ρ S Z) :
    ∃ V : Fin 2 → ℝ → Unitary H H, Z = (V 0 1).trans (V 1 1) ∧
      (∀ i, (V i 1).symm = V i (-1)) ∧
      ∀ p : ℝ, 0 ≤ p → ∃ D > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ i,
        RareReturnOrderedPowerFlow (S.fock (L*c.hbar)).energy (V i) p D := by
  obtain ⟨U, W, V, hU, hW, hV, hZ⟩ := hZ
  refine ⟨V, hZ, fun i => splitting_timeOne_inverse C R hρ hρ₀ hρ₁ w hd S i
    (U i) (W i) (V i) (hU i) (hW i) (hV i), ?_⟩
  intro p hp
  obtain ⟨q, hq⟩ := exists_nat_ge p
  obtain ⟨B, hB, hPrice⟩ := splitting_stagePrice_bound (123+q)
  obtain ⟨K, hK, hFlow⟩ := rareReturn_physicalColour_scaledFlows C c R hρ hρ₀ hρ₁
    w.energy w.square q
  refine ⟨2^p * (1+Real.exp (K*B)), by positivity, ?_⟩
  intro L hL i
  have hb (n : ℕ) :
      wickVertexDyadicStageLength (w.J n)^(123+q)*Real.sqrt ((w.cap n : ℝ)+1)/
        ((2 : ℝ)^(w.d+n)) ≤ B := by
    let r := (2 : ℝ)^(w.d+n)
    have hr : 2 ≤ r := by
      simpa only [r, pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by omega : 1 ≤ w.d+n)
    have hj := (w.stage n).1
    have hlen : 0 ≤ wickVertexDyadicStageLength (w.J n) := by
      have hlog := Real.log_nonneg (show 1 ≤ w.J n by linarith)
      unfold wickVertexDyadicStageLength
      linarith [Real.log_nonneg (show 1 ≤ 1+Real.log (w.J n) by linarith)]
    have hc := Nat.cast_le (α := ℝ).mpr (hcap n)
    push_cast at hc
    have hcap' : (w.cap n : ℝ) ≤ 2*r^2*(w.J n)^(-1/8 : ℝ) := by
      refine hc.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left
      (wickVertexDyadic_capStageBound hr hj (w.stage n).2 hcap') (pow_nonneg hlen _)).trans
      (hPrice _ hj)
  exact hFlow S hd w.J w.stage w.I w.cap w.F w.bounded w.cutoff i hB.le w.meets w.covers hb
    (U i) (W i) (V i) (hU i) (hW i) (hV i) (zero_lt_one.trans_le hL) hp hq

end QG.Scalar.Fields
