import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutReference
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedWindow

/-! Applied bounds on the finite projected defect for the original cells and cap. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {N : ℕ} {H : Hilbert}

private theorem idealColourCut_row_price
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) :
    ∃ A ≥ (0 : ℝ), ∀ n (d : ℝ), 0 ≤ d → ∀ cap (F : ℕ → ℝ),
      (∀ a, |F a| ≤ 1) → (∀ a, cap < a → F a = 0) →
      ∃ U : Op H, IdealColourCutRow P R ρ w S d n cap F U ∧
        ‖idealColourCutShell w S n U‖ ≤
          A * wickVertexDyadicStageLength (w.J n)^121 * Real.sqrt ((cap : ℝ)+1) * d ∧
        ∀ x : ℝ, let E := (S.fock c.hbar).energy
          let Q := E.P (Iic x)
          (E.P (Iic (x + 2*w.C₁/idealColourCutRadius w n))).comp
            ((idealColourCutShell w S n U).comp Q) = (idealColourCutShell w S n U).comp Q := by
  obtain ⟨K, hK, hWindow⟩ := wickVertexDyadic_projectedWindowOperator P c R hρ hρ₀ hρ₁
  let W := (∫ t, ‖wickVertexPlateauWindow t‖)^2
  have hC : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  refine ⟨W*(2*K), mul_nonneg (sq_nonneg _) (by positivity), ?_⟩
  intro n d hd cap F hF hCut
  let r := idealColourCutRadius w n
  have hr : 0 < r := zero_lt_one.trans_le (idealColourCut_radius_one w n)
  obtain ⟨U, _, hU, hPrice, hTransfer, _⟩ := hWindow hr (idealColourCut_stage w n).1
    (w.I n) (w.meets n) (w.covers n) S hd cap F hF hCut
    (div_le_div_of_nonneg_right w.energy hr.le)
    (div_le_div_of_nonneg_right w.square (sq_nonneg r))
  refine ⟨U, hU, ?_, ?_⟩
  · refine hPrice.trans_eq ?_
    change W * (2 * (K * wickVertexDyadicStageLength (w.J n)^121 *
      Real.sqrt ((cap : ℝ)+1) * d)) = _
    generalize wickVertexDyadicStageLength (w.J n)^121 = z
    ring
  · intro x
    rw [show 2*w.C₁/idealColourCutRadius w n = 2*(w.C₁/r) by dsimp only [r]; ring]
    exact wickVertexDyadic_outputWindow (S.fock c.hbar).energy (idealColourCutShell w S n U)
      (by positivity) hTransfer x

theorem idealColourCut_reference_rows
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (d : ℝ) (hd : 0 ≤ d) :
    ∃ V : ℕ → Op H, ∀ n, IdealColourCutRow P R ρ w S d n
      (idealColourCutReferenceCap w d n) (idealColourCutReferenceProfile w d n) (V n) := by
  obtain ⟨_, _, hRows⟩ := idealColourCut_row_price P R hρ hρ₀ hρ₁ w S
  choose V hV _ _ using fun n => hRows n d hd _ _
    (idealColourCut_reference_bounded w d n) (idealColourCut_reference_cutoff w d n)
  exact ⟨V, hV⟩

private theorem idealColourCut_row_unique
    {P : WickVertexCubeFamily N} {R : WickShellRamp} {ρ : ℝ → ℝ}
    {w : SplittingWindows N c} {S : Sectors H} {d : ℝ} {n cap : ℕ} {F : ℕ → ℝ}
    {U V : Op H} (hU : IdealColourCutRow P R ρ w S d n cap F U)
    (hV : IdealColourCutRow P R ρ w S d n cap F V) : U = V := by
  ext v
  apply ext_inner_left ℂ
  intro u
  exact (hU u v).trans (hV u v).symm

/-- The defect on a bounded input energy window has a uniform operator
norm for every finite collection of rows and every compression width. -/
theorem idealColourCut_finite_norm
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H)
    (hCap : ∀ n, w.cap n ≤ 2*idealColourCutCount w n)
    (hOne : ∀ n a : ℕ, (a : ℝ) < idealColourCutCount w n → w.F n a = 1) :
    ∃ C ≥ (0 : ℝ), ∀ d D : ℝ, 0 ≤ d → 0 ≤ D →
      ∀ (U V : ℕ → Op H),
        (∀ n, IdealColourCutRow P R ρ w S d n (w.cap n) (w.F n) (U n)) →
        (∀ n, IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
          (idealColourCutReferenceProfile w d n) (V n)) →
      ∀ J : Finset ℕ,
        ‖(∑ n ∈ J, (idealColourCutShell w S n (U n) - idealColourCutShell w S n (V n))).comp
          ((S.fock c.hbar).energy.P (Iic D))‖ ≤ C*(1+D)^250 := by
  obtain ⟨A, hA, hRows⟩ := idealColourCut_row_price P R hρ hρ₀ hρ₁ w S
  obtain ⟨B, hB, hRadius⟩ := idealColourCut_active_radius w
  let z := 2*w.C₁
  have hz : 0 ≤ z := by dsimp only [z]; linarith [w.energy, c.quantum]
  let Y := 2*(4 + 48*(1+z)/c.hbar)
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity [c.quantum]
  let K := A*2^121*(1+z)*Y
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨(B+1)*K*B^123, by positivity, ?_⟩
  intro d D hd hD U V hU hV J
  let E := (S.fock c.hbar).energy
  let Q := E.P (Iic D)
  let T (n : ℕ) := (idealColourCutShell w S n (U n) -
    idealColourCutShell w S n (V n)).comp Q
  have hFloor (n : ℕ) (hn : T n ≠ 0) :
      idealColourCutEdge w n * ((idealColourCutCount w n : ℝ)+1) ≤ D := by
    apply le_of_not_gt
    intro h
    exact hn (wickVertexDyadic_zero_energy_window E _ h
      (idealColourCut_shell_floors P R ρ w S hOne d n (U n) (V n) (hU n) (hV n)).1)
  have hSmall (n : ℕ) : ‖T n‖ ≤ K*(1+idealColourCutRadius w n)^123*(1+D)^2 := by
    let r := idealColourCutRadius w n
    let ℓ := wickVertexDyadicStageLength (w.J n)
    let e := idealColourCutEdge w n
    let m := idealColourCutCount w n
    let b := D+z/r
    let a := min d b
    let k := ⌈b/e⌉₊
    have hr := idealColourCut_radius_one w n
    have hr₀ : 0 < r := zero_lt_one.trans_le hr
    have hDb : D ≤ b := le_add_of_nonneg_right (div_nonneg hz hr₀.le)
    have hb : 0 ≤ b := hD.trans hDb
    have ha : 0 ≤ a := le_min hd hb
    have hab : a ≤ b := min_le_right _ _
    have hBr : a ≤ (1+z)*(1+D) := hab.trans (by
      dsimp only [b]
      nlinarith [div_le_self hz hr, mul_nonneg hz hD])
    obtain ⟨U', hU', hUN, _⟩ := hRows n a ha (w.cap n) (w.F n) (w.bounded n) (w.cutoff n)
    obtain ⟨V', hV', hVN, _⟩ := hRows n a ha _ _
      (idealColourCut_reference_bounded w a n) (idealColourCut_reference_cutoff w a n)
    have hT : T n = (idealColourCutShell w S n U' - idealColourCutShell w S n V').comp Q := by
      by_cases h : d ≤ b
      · have ha' : a = d := min_eq_left h
        rw [ha'] at hU' hV'
        rw [idealColourCut_row_unique hU' (hU n), idealColourCut_row_unique hV' (hV n)]
      · have hb' : b ≤ d := le_of_not_ge h
        have ha' : a = b := min_eq_right hb'
        obtain ⟨U₀, hU₀, _, hUOut⟩ := hRows n d hd (w.cap n) (w.F n) (w.bounded n) (w.cutoff n)
        obtain ⟨V₀, hV₀, _, hVOut⟩ := hRows n d hd _ _
          (idealColourCut_reference_bounded w d n) (idealColourCut_reference_cutoff w d n)
        rw [idealColourCut_row_unique hU₀ (hU n)] at hUOut
        rw [idealColourCut_row_unique hV₀ (hV n)] at hVOut
        rw [ha'] at hU' hV'
        have hUC :
            (E.P (Iic b)).comp ((idealColourCutShell w S n (U n)).comp (E.P (Iic b))) =
              idealColourCutShell w S n U' :=
          wickVertexDyadic_projectedWindowCompatibility P c R ρ r ℓ (w.I n) S
            (w.cap n) (w.F n) _ _ hb' U' (U n) hU' (hU n)
        have hVC := idealColourCut_reference_compatibility P R ρ w S n hb' V' (V n) hV' (hV n)
        unfold T
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.sub_comp,
          wickVertexDyadic_windowApplication E _ _ hDb (hUOut D) hUC,
          wickVertexDyadic_windowApplication E _ _ hDb (hVOut D) hVC]
    have hProfileCap : idealColourCutReferenceCap w a n ≤ max k m :=
      max_le_max_right m (Nat.ceil_mono (div_le_div_of_nonneg_right hab (idealColourCut_edge_pos w n).le))
    have hRefMax : Real.sqrt (((max k m : ℕ) : ℝ)+1) ≤
        Real.sqrt ((2*m : ℕ)+1 : ℝ) + Real.sqrt ((k : ℝ)+1) := by
      rw [max_def]
      split
      · have hm : (m : ℝ) ≤ ((2*m : ℕ) : ℝ) :=
          Nat.cast_le.mpr (by omega : m ≤ 2*m)
        exact (Real.sqrt_le_sqrt (add_le_add_left hm 1)).trans
          (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      · exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have hCount := Real.sqrt_le_sqrt (add_le_add_left (Nat.cast_le.mpr (hCap n)) (1 : ℝ))
    have hRef := Real.sqrt_le_sqrt (add_le_add_left (Nat.cast_le.mpr hProfileCap) (1 : ℝ))
    have hPrice := (wickVertexDyadic_referencePrice c.quantum hr (w.stage n).1
      (w.stage n).2 hD hz).2
    have hSqrt : Real.sqrt ((w.cap n : ℝ)+1) +
        Real.sqrt ((idealColourCutReferenceCap w a n : ℝ)+1) ≤ Y*(1+r)^2*(1+D) := by
      change Real.sqrt ((2*m : ℕ)+1 : ℝ) + Real.sqrt ((k : ℝ)+1) ≤
        (4 + 48*(1+z)/c.hbar)*(1+r)^2*(1+D) at hPrice
      dsimp only [Y]
      linarith [hRef.trans hRefMax, Real.sqrt_nonneg ((k : ℝ)+1)]
    have hℓ : 1 ≤ ℓ ∧ ℓ ≤ 2*(1+r) := idealColourCut_stage w n
    calc
      ‖T n‖ ≤ ‖idealColourCutShell w S n U' - idealColourCutShell w S n V'‖ * ‖Q‖ := by
        rw [hT]; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖idealColourCutShell w S n U' - idealColourCutShell w S n V'‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (wickVertexDyadic_proj_norm E measurableSet_Iic)
      _ ≤ ‖idealColourCutShell w S n U'‖ + ‖idealColourCutShell w S n V'‖ := norm_sub_le _ _
      _ ≤ A*ℓ^121*a*(Real.sqrt ((w.cap n : ℝ)+1) +
          Real.sqrt ((idealColourCutReferenceCap w a n : ℝ)+1)) := (add_le_add hUN hVN).trans_eq (by
        change A*ℓ^121*_ * a + A*ℓ^121*_ * a = _
        generalize ℓ^121 = l
        ring)
      _ ≤ A*(2*(1+r))^121*((1+z)*(1+D))*(Y*(1+r)^2*(1+D)) := by
        have hℓ₀ : 0 ≤ ℓ := zero_le_one.trans hℓ.1
        gcongr
        exact hℓ.2
      _ = K*(1+r)^123*(1+D)^2 := by
        dsimp only [K]
        generalize 1+r = x
        generalize 1+D = y
        rw [mul_pow, show (123 : ℕ) = 121+2 by decide, pow_add]
        ring
  have hEach (n : ℕ) : ‖T n‖ ≤ K*B^123*(1+D)^248 := by
    by_cases h : T n = 0
    · rw [h, norm_zero]; positivity
    have hR := hRadius hD n (hFloor n h)
    have hr : 0 ≤ 1 + idealColourCutRadius w n := by linarith [idealColourCut_radius_one w n]
    calc
      _ ≤ K*(1+idealColourCutRadius w n)^123*(1+D)^2 := hSmall n
      _ ≤ K*(B*(1+D)^2)^123*(1+D)^2 := by gcongr
      _ = _ := by
        rw [mul_pow, ← pow_mul]
        generalize 1+D = a
        rw [show (248 : ℕ) = 2*123+2 by decide, pow_add]
        ring
  let J' := J.filter fun n => T n ≠ 0
  let k := ⌈B*(1+D)^2⌉₊
  have hPow (n : ℕ) : (n : ℝ)+1 ≤ (2 : ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : 1 ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
      rw [Nat.cast_succ, pow_succ]
      linarith
  have hCard : J'.card ≤ k := by
    rw [← Finset.card_range k]
    apply Finset.card_le_card
    intro n hn
    have hR := hRadius hD n (hFloor n (Finset.mem_filter.mp hn).2)
    have hN : (n : ℝ)+1 ≤ idealColourCutRadius w n :=
      (hPow n).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
    apply Finset.mem_range.mpr
    have hk : B*(1+D)^2 ≤ (k : ℝ) := Nat.le_ceil _
    have hnk : (n : ℝ) < (k : ℝ) := by linarith
    exact Nat.cast_lt.mp hnk
  have hKBound : (k : ℝ) ≤ (B+1)*(1+D)^2 := by
    have hCeil := Nat.ceil_lt_add_one (show 0 ≤ B*(1+D)^2 by positivity)
    have hD₁ : 1 ≤ (1+D)^2 := one_le_pow₀ (by linarith)
    exact hCeil.le.trans (by nlinarith only [hD₁])
  have hComp : (∑ n ∈ J, (idealColourCutShell w S n (U n) -
      idealColourCutShell w S n (V n))).comp Q = ∑ n ∈ J', T n := by
    let F := (ContinuousLinearMap.compL ℂ H.E H.E H.E).flip Q
    change F (∑ n ∈ J, (idealColourCutShell w S n (U n) -
      idealColourCutShell w S n (V n))) = _
    rw [map_sum]
    change ∑ n ∈ J, T n = _
    symm
    exact Finset.sum_filter_ne_zero _
  calc
    _ = ‖∑ n ∈ J', T n‖ := congrArg norm hComp
    _ ≤ ∑ n ∈ J', ‖T n‖ := norm_sum_le _ _
    _ ≤ (J'.card : ℝ)*(K*B^123*(1+D)^248) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (fun n _ => hEach n)
    _ ≤ ((B+1)*(1+D)^2)*(K*B^123*(1+D)^248) := by
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hCard).trans hKBound) (by positivity)
    _ = _ := by
      generalize 1+D = a
      rw [show (250 : ℕ) = 2+248 by decide, pow_add]
      ring

end QG.Scalar.Dynamics.Radiation
