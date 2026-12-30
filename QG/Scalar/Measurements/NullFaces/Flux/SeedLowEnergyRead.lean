import QG.Scalar.Measurements.NullFaces.Flux.SeedLowEnergyPivots

/-! First-derivative bounds for the original weighted low reads. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Duo Dlow)
open QG.Canonical.Null (Strict φu φr c₁ lowW)
open scoped ContDiff Interval Topology

namespace QG.Scalar.Laboratory

open private lowEnergy_positive from QG.Scalar.Measurements.NullFaces.Flux.SeedLowEnergyPivots

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

/-- A factored weight `r^p U` gives a signed smooth low-read representative.
The estimate uses only the derivative of the supplied representative of the input. -/
theorem seedLowEnergy_factoredRead {R : ℝ} (hR : 0 < R) (p : ℕ) {U : ℝ → ℝ}
    (hU : ∀ r ∈ Icc 0 R, ∀ m : ℕ, ContDiffAt ℝ m U r)
    (hUne : ∀ r ∈ Icc 0 R, U r ≠ 0) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {w Y y : ℝ → ℝ} {L : ℝ}, 0 ≤ L →
      EqOn w (fun r => r^p * U r) (Ioc 0 R) → EqOn y Y (Ioc 0 R) →
      (∀ r ∈ Icc 0 R, ∀ m : ℕ, ContDiffAt ℝ m Y r) →
      (∀ r ∈ Icc 0 R, ‖deriv Y r‖ ≤ L) →
      ∃ F : ℝ → ℝ, F 0 = Y 0 ∧ EqOn (Dlow w y) F (Ioc 0 R) ∧
        (∀ r ∈ Icc 0 R, ∀ m : ℕ, ContDiffAt ℝ m F r) ∧
        ∀ r ∈ Icc 0 R, ‖deriv F r‖ ≤ A*L := by
  let V (r : ℝ) := (U r)⁻¹
  have hV (r : ℝ) (hr : r ∈ Icc 0 R) (m : ℕ) : ContDiffAt ℝ m V r :=
    (hU r hr m).inv (hUne r hr)
  obtain ⟨K,hK,hKB⟩ := seedEvenEnergy_compact_bound (A := Icc 0 R) (f := U) isCompact_Icc
    (fun r hr => (hU r hr 0).continuousAt.continuousWithinAt)
  obtain ⟨S,hS,hSB⟩ := seedEvenEnergy_compact_bound (A := Icc 0 R) (f := V) isCompact_Icc
    (fun r hr => (hV r hr 0).continuousAt.continuousWithinAt)
  obtain ⟨Q,hQ,hQB⟩ := seedEvenEnergy_compact_bound (A := Icc 0 R) (f := deriv V) isCompact_Icc
    (fun r hr => ((hV r hr 1).fderiv_right (m := 0) (by norm_num) |>.clm_apply contDiffAt_const).continuousAt.continuousWithinAt)
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hS₀ : 0 ≤ S := zero_le_one.trans hS
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  let A := 1+2*((1+(p : ℝ))*K*S+R*K*Q)
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  refine ⟨A,hA,?_⟩
  intro w Y y L hL hWeight hAgree hY hYd
  let Z (r : ℝ) := U r * deriv Y r
  let M := seedTraceRadiusMean p Z
  let T (r : ℝ) := r * M r
  let F (r : ℝ) := Y r - 2 * (T r * V r)
  have hZ (r : ℝ) (hr : r ∈ Icc 0 R) (m : ℕ) : ContDiffAt ℝ m Z r :=
    (hU r hr m).mul (((hY r hr (m+1)).fderiv_right (by norm_cast)).clm_apply contDiffAt_const)
  have hM (r : ℝ) (hr : r ∈ Icc 0 R) (m : ℕ) : ContDiffAt ℝ m M r :=
    (seedEvenEnergy_mean_jet (p := p) hr (fun s hs => hZ s hs m)).1
  have hT (r : ℝ) (hr : r ∈ Icc 0 R) (m : ℕ) : ContDiffAt ℝ m T r :=
    contDiffAt_id.mul (hM r hr m)
  have hF (r : ℝ) (hr : r ∈ Icc 0 R) (m : ℕ) : ContDiffAt ℝ m F r :=
    (hY r hr m).sub (contDiffAt_const.mul ((hT r hr m).mul (hV r hr m)))
  have hZB (r : ℝ) (hr : r ∈ Icc 0 R) : ‖Z r‖ ≤ K*L := by
    change ‖U r * deriv Y r‖ ≤ K*L
    rw [norm_mul]
    exact mul_le_mul (hKB r hr) (hYd r hr) (norm_nonneg _) hK₀
  have hMB (r : ℝ) (hr : r ∈ Icc 0 R) : ‖M r‖ ≤ K*L := seedEvenEnergy_mean_bound hr hZB
  have hTB (r : ℝ) (hr : r ∈ Icc 0 R) : ‖T r‖ ≤ (R*K)*L := by
    change ‖r * M r‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg hr.1,mul_assoc]
    exact mul_le_mul hr.2 (hMB r hr) (norm_nonneg _) hR.le
  refine ⟨F,by simp [F,T],?_,hF,?_⟩
  · intro r hr
    have hInt : (∫ s in (0 : ℝ)..r, w s * deriv y s) = ∫ s in (0 : ℝ)..r, s^p * Z s := by
      apply intervalIntegral.integral_congr_Ioo_of_le hr.1.le
      intro s hs
      have hs' : s ∈ Ioc 0 R := ⟨hs.1,hs.2.le.trans hr.2⟩
      have hNear : ∀ᶠ t in 𝓝 s, t ∈ Ioo 0 r := Ioo_mem_nhds hs.1 hs.2
      have hG : y =ᶠ[𝓝 s] Y := hNear.mono fun t ht => hAgree ⟨ht.1,ht.2.le.trans hr.2⟩
      change w s * deriv y s = s^p * Z s
      have hW : w s = s^p * U s := hWeight hs'
      rw [hW,hG.deriv_eq]
      dsimp [Z]
      ring
    have hMean := flatFaceRayMean_eq_integral p (fun a => Z a.1.2) 0 r (0 : Space3)
    change r^(p+1)*M r = ∫ s in (0 : ℝ)..r, s^p * Z s at hMean
    change Dlow w y r = F r
    rw [Dlow,hAgree hr,hWeight hr,hInt,← hMean,pow_succ]
    dsimp only [F,T,V]
    field_simp [hr.1.ne',hUne r (Ioc_subset_Icc_self hr)]
  · have hInterior (r : ℝ) (hr : r ∈ Ioc 0 R) : ‖deriv F r‖ ≤ A*L := by
      have hr' := Ioc_subset_Icc_self hr
      have hTd := (hT r hr' 1).differentiableAt_one.hasDerivAt
      have hPow := ((hasDerivAt_id' r).fun_pow p).fun_mul hTd
      have hPow' : HasDerivAt (fun s => s^(p+1)*M s) _ r :=
        hPow.congr_of_eventuallyEq (.of_forall fun s => by dsimp only [T]; rw [pow_succ,mul_assoc])
      have hPd := (seedEvenEnergy_mean_jet (p := p) hr' (fun s hs => hZ s hs 0)).2
      have hEq := hPow'.deriv.symm.trans hPd.deriv
      have hSplit : (p : ℝ)*r^(p-1)*T r = r^p * ((p : ℝ)*M r) := by
        cases p with
        | zero => simp
        | succ p => simp [T,pow_succ]; ring
      have hDer : deriv T r = Z r - p * M r := by
        simp only [mul_one] at hEq
        rw [hSplit,← mul_add] at hEq
        have hh := mul_left_cancel₀ (pow_ne_zero p hr.1.ne') hEq
        linarith only [hh]
      have hTDer : ‖deriv T r‖ ≤ ((1+(p : ℝ))*K)*L := by
        rw [hDer]
        refine (norm_sub_le _ _).trans ?_
        have hPM : ‖(p : ℝ)*M r‖ ≤ (p : ℝ)*(K*L) := by
          rw [norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hMB r hr') (Nat.cast_nonneg _)
        calc
          ‖Z r‖ + ‖(p : ℝ)*M r‖ ≤ K*L + (p : ℝ)*(K*L) := add_le_add (hZB r hr') hPM
          _ = _ := by ring
      have hFd := ((hY r hr' 1).differentiableAt_one.hasDerivAt).fun_sub
        (hasDerivAt_const r (2 : ℝ) |>.fun_mul (hTd.fun_mul (hV r hr' 1).differentiableAt_one.hasDerivAt))
      rw [show deriv F r = deriv Y r - 2*(deriv T r*V r+T r*deriv V r) by simpa [F] using hFd.deriv]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,show ‖(2 : ℝ)‖ = 2 by norm_num]
      refine (add_le_add (hYd r hr') (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num))).trans ?_
      rw [norm_mul,norm_mul]
      have h1 := mul_le_mul (hTDer) (hSB r hr') (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul (hTB r hr') (hQB r hr') (norm_nonneg _) (by positivity)
      calc
        L + 2*(‖deriv T r‖*‖V r‖ + ‖T r‖*‖deriv V r‖)
          ≤ L + 2*((((1+(p : ℝ))*K)*L)*S + ((R*K)*L)*Q) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num))
        _ = _ := by dsimp [A]; ring
    intro r hr
    rcases hr.1.eq_or_lt with hr₀ | hr₀
    · subst r
      have hc : ContinuousAt (deriv F) 0 :=
        ((hF 0 ⟨le_rfl,hR.le⟩ 1).fderiv_right (m := 0) (by norm_num) |>.clm_apply contDiffAt_const).continuousAt
      exact le_of_tendsto_of_tendsto (hc.norm.tendsto.mono_left nhdsWithin_le_nhds)
        tendsto_const_nhds ((lowEnergy_positive R hR).mono hInterior)
    · exact hInterior r ⟨hr₀,hr.2⟩

/-- One derivative bound applies to the literal monopole and double dipole transforms. -/
theorem SeedDiamondRawInputs.lowEnergy_read (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D B true → ∃ A : ℝ, 1 ≤ A ∧ ∀ {Y y : ℝ → ℝ} {L : ℝ},
      0 ≤ L → EqOn y Y (Ioc 0 D.rim) → (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m Y r) →
      (∀ r ∈ Icc 0 D.rim, ‖deriv Y r‖ ≤ L) → ∀ isMonopole : Prop, [Decidable isMonopole] →
      ∃ F : ℝ → ℝ, F 0 = Y 0 ∧ EqOn
        (if isMonopole then Dlow (fun r => r*φu D r) y
          else Dlow (fun r => -lowW D r/c₁ D r) (Dlow (c₁ D) y)) F (Ioc 0 D.rim) ∧
        ∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 1 F r ∧ ‖deriv F r‖ ≤ A*L := by
  intro D hStrict
  obtain ⟨U,hUs,hUne,hUW⟩ := P.lowEnergy_pivots hχ hz hStrict
  obtain ⟨A₀,hA₀,hMon⟩ := seedLowEnergy_factoredRead P.rim_pos 1
    (fun r hr m => (hUs r hr m).1) (fun r hr => (hUne r hr).1)
  obtain ⟨A₁,hA₁,hInner⟩ := seedLowEnergy_factoredRead P.rim_pos 2
    (fun r hr m => (hUs r hr m).2.1) (fun r hr => (hUne r hr).2.1)
  obtain ⟨A₂,hA₂,hOuter⟩ := seedLowEnergy_factoredRead P.rim_pos 3
    (fun r hr m => (hUs r hr m).2.2) (fun r hr => (hUne r hr).2.2)
  refine ⟨max A₀ (A₂*A₁), hA₀.trans (le_max_left _ _),?_⟩
  intro Y y L hL hEq hY hYd isMonopole dec
  by_cases hm : isMonopole
  · have hWeight : EqOn (fun r => r*φu D r) (fun r => r^1*φu D r) (Ioc 0 D.rim) := fun r _ => by simp
    obtain ⟨F,hF₀,hEqF,hF,hFd⟩ := hMon hL hWeight hEq hY hYd
    refine ⟨F,hF₀,by rwa [ite_eq_left hm],fun r hr => ⟨hF r hr 1,?_⟩⟩
    exact (hFd r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL)
  · have hWeight : EqOn (c₁ D) (fun r => r^2*φr D r) (Ioc 0 D.rim) := fun _ _ => rfl
    obtain ⟨G,hG₀,hEqG,hG,hGd⟩ := hInner hL hWeight hEq hY hYd
    obtain ⟨F,hF₀,hEqF,hF,hFd⟩ := hOuter (mul_nonneg (zero_le_one.trans hA₁) hL) hUW hEqG hG hGd
    refine ⟨F,hF₀.trans hG₀,by rwa [ite_eq_right hm],fun r hr => ⟨hF r hr 1,?_⟩⟩
    exact (hFd r hr).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hL)

end QG.Scalar.Laboratory
