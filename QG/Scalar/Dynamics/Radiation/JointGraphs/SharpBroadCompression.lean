import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadCount
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadCap
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadProjection
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicAnnularShellForm

/-! The signed raw shell on a low annular count projection. -/

noncomputable section

open Set MeasureTheory
open scoped Classical ContDiff InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The signed raw window shell has a uniform three-halves annular count bound. -/
theorem broad_raw_compression {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {s ℓ : ℝ}, 0 < s → 1 ≤ ℓ →
    ∀ (I : Finset (WickVertexShellCell N)),
      (∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ) →
    ∀ {H : Hilbert} (S : Sectors H) {D : ℝ}, 0 ≤ D →
    ∀ (cap : ℕ) (F : ℕ → ℝ), (∀ a, |F a| ≤ 1) →
    ∀ U : Op H,
      (∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) →
    ∀ q : ℕ,
      let N := (relativeEntry_countBandNumber (wickVertexDyadic_annulus s ℓ)
        (wickVertexDyadic_annulus_measurable s ℓ)).spectral S
      ‖(U + U.adjoint).comp (N.P (Iic (q : ℝ)))‖ ≤
        K * ℓ^120 * s⁻¹ * ((q : ℝ)^(3/2 : ℝ)) := by
  obtain ⟨K, hK, hWindow⟩ := wickVertexDyadic_windowForm_annularBound C c R hρ hρ₀ hρ₁
  refine ⟨4*K, by positivity, ?_⟩
  intro s ℓ hs hℓ I hI H S D hD cap F hF U hU q Nband
  let P (a : ℝ) := Nband.P (Iic a)
  let r : ℝ := q
  let G := K * ℓ^120 * s⁻¹
  let B (v : H.E) := Real.sqrt (wickVertexDyadic_annularMass S
    (wickVertexDyadic_annulus_measurable s ℓ) ((S.fock c.hbar).energy.P (Iic D) v))
  have hr : 0 ≤ r := Nat.cast_nonneg q
  have hG : 0 ≤ G := by unfold G; positivity
  have hSelf (a : ℝ) : (P a).adjoint = P a := (Nband.symm _ measurableSet_Iic).adjoint_eq
  have hPP {a b : ℝ} (hab : a ≤ b) : (P a).comp (P b) = P a := by
    change P a * P b = P a
    unfold P
    rw [← Nband.inter _ _ measurableSet_Iic measurableSet_Iic,
      inter_eq_left.mpr (Iic_subset_Iic.mpr hab)]
  have hNorm (a : ℝ) : ‖P a‖ ≤ 1 := by
    unfold P
    rw [← boundedInd Nband measurableSet_Iic]
    exact boundedNorm Nband (indBB measurableSet_Iic) zero_le_one
      (fun x => by by_cases hx : x ∈ Iic a <;> simp [ind, hx])
  have hFixed (a : ℝ) (v : H.E) : P a (P a v) = P a v :=
    DFunLike.congr_fun (hPP (le_refl a)) v
  have hMass (a : ℝ) (ha : 0 ≤ a) (v : H.E) : B (P a v) ≤ Real.sqrt a * ‖v‖ := by
    refine (broad_annular_mass S c.quantum hs (zero_lt_one.trans_le hℓ) ha _
      (hFixed a v)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    simpa only [one_mul] using (P a).le_of_opNorm_le (hNorm a) v
  have hShift (a : ℝ) : (P (a+1)).comp U = U.comp (P a) :=
    broad_raw_count_shift C c R ρ hs hℓ I hI S cap F D U hU a
  have hCap : ((min cap q : ℕ) : ℝ) ≤ r := by
    change ((min cap q : ℕ) : ℝ) ≤ (q : ℝ)
    exact_mod_cast min_le_right cap q
  have hRoot : r * Real.sqrt r = r^(3/2 : ℝ) := by
    rw [mul_comm, Real.sqrt_eq_rpow, ← Real.rpow_add_one' hr (by norm_num)]
    norm_num
  have hCost : (r+1) * Real.sqrt r ≤ 2 * r^(3/2 : ℝ) := by
    rw [← hRoot, ← mul_assoc]
    by_cases hq : q = 0
    · simp [r, hq]
    · have hOne : 1 ≤ r := by
        have hq' : 1 ≤ q := Nat.pos_of_ne_zero hq
        change 1 ≤ (q : ℝ)
        exact_mod_cast hq'
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hPair (u v : H.E) : ‖⟪u, U (P r v)⟫_ℂ‖ ≤
      (2*G*r^(3/2 : ℝ)) * ‖u‖ * ‖v‖ := by
    have hRange : P (r+1) (U (P r v)) = U (P r v) := by
      calc
        _ = U (P r (P r v)) := DFunLike.congr_fun (hShift r) (P r v)
        _ = _ := by rw [hFixed]
    have hb := hWindow hs hℓ I hI S hD (min cap q) F hF (P (r+1) u) (P r v)
    change ‖wickVertexDyadic_windowForm C c R ρ s ℓ I S (min cap q) F D (P (r+1) u) (P r v)‖ ≤
      G * Real.sqrt (((min cap q : ℕ) : ℝ)+1) * (B (P (r+1) u) * B (P r v)) at hb
    calc
      ‖⟪u, U (P r v)⟫_ℂ‖ =
          ‖wickVertexDyadic_windowForm C c R ρ s ℓ I S (min cap q) F D (P (r+1) u) (P r v)‖ := by
        conv_lhs => rw [← hRange, ← ContinuousLinearMap.adjoint_inner_left, hSelf, hU]
        rw [broad_windowForm_cap C c R ρ hs hℓ I hI S cap F D (P (r+1) u) (P r v) q
          (hFixed r v)]
      _ ≤ G * Real.sqrt (((min cap q : ℕ) : ℝ)+1) * (B (P (r+1) u) * B (P r v)) := hb
      _ ≤ G * Real.sqrt (r+1) * ((Real.sqrt (r+1) * ‖u‖) * (Real.sqrt r * ‖v‖)) := by
        have hB (z : H.E) : 0 ≤ B z := Real.sqrt_nonneg _
        have hRootCap := Real.sqrt_le_sqrt (add_le_add hCap (le_refl (1 : ℝ)))
        have hMassProduct := mul_le_mul (hMass (r+1) (by positivity) u) (hMass r hr v)
          (hB (P r v)) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hRootCap hG) hMassProduct
          (mul_nonneg (hB _) (hB _)) (mul_nonneg hG (Real.sqrt_nonneg _))
      _ = (G * ((r+1) * Real.sqrt r)) * ‖u‖ * ‖v‖ := by
        calc
          _ = (G * ((Real.sqrt (r+1))^2 * Real.sqrt r)) * ‖u‖ * ‖v‖ := by ring
          _ = _ := by rw [Real.sq_sqrt (by positivity)]
      _ ≤ _ := by
        calc
          _ ≤ (G * (2 * r^(3/2 : ℝ))) * ‖u‖ * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCost hG) (norm_nonneg u))
              (norm_nonneg v)
          _ = _ := by ring
  have hUp : ‖U.comp (P r)‖ ≤ 2*G*r^(3/2 : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    let z := U (P r v)
    change ‖z‖ ≤ _
    by_cases hz : ‖z‖ = 0
    · rw [hz]
      positivity
    · have hzPair := hPair z v
      change ‖⟪z, z⟫_ℂ‖ ≤ _ at hzPair
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _)] at hzPair
      have hMul : ‖z‖ * ‖z‖ ≤ ((2*G*r^(3/2 : ℝ)) * ‖v‖) * ‖z‖ := by
        simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using hzPair
      exact le_of_mul_le_mul_right hMul (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  have hShiftBack : (P r).comp U = U.comp (P (r-1)) := by
    simpa only [sub_add_cancel] using hShift (r-1)
  have hCompress : (P r).comp (U.comp (P r)) = (P r).comp U := by
    rw [← ContinuousLinearMap.comp_assoc, hShiftBack, ContinuousLinearMap.comp_assoc,
      hPP (sub_le_self _ zero_le_one)]
  have hAdj : (U.comp (P r)).adjoint.comp (P r) = U.adjoint.comp (P r) := by
    simpa only [ContinuousLinearMap.adjoint_comp, hSelf] using
      congrArg ContinuousLinearMap.adjoint hCompress
  have hDown : ‖U.adjoint.comp (P r)‖ ≤ 2*G*r^(3/2 : ℝ) := by
    rw [← hAdj]
    calc
      _ ≤ ‖(U.comp (P r)).adjoint‖ * ‖P r‖ := (U.comp (P r)).adjoint.opNorm_comp_le (P r)
      _ ≤ ‖(U.comp (P r)).adjoint‖ * 1 :=
        mul_le_mul_of_nonneg_left (hNorm r) (norm_nonneg _)
      _ = ‖U.comp (P r)‖ := by rw [mul_one, ContinuousLinearMap.adjoint.norm_map]
      _ ≤ _ := hUp
  change ‖(U + U.adjoint).comp (P r)‖ ≤ _
  rw [ContinuousLinearMap.add_comp]
  calc
    _ ≤ ‖U.comp (P r)‖ + ‖U.adjoint.comp (P r)‖ := norm_add_le _ _
    _ ≤ (2*G*r^(3/2 : ℝ)) + (2*G*r^(3/2 : ℝ)) := add_le_add hUp hDown
    _ = _ := by unfold G r; ring

end QG.Scalar.Dynamics.Radiation
