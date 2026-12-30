import QG.Scalar.Scattering.PhaseSpace.CollisionRadii
import QG.Scalar.Scattering.Collision.Mixed.WeightedPhysicalExitAllOrders
import QG.Scalar.Scattering.Collision.Mixed.TrialAngularAllOrders
import QG.Scalar.Scattering.Collision.Mixed.ExactDressedPhysicalExitLogJetBounds
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedBounds

/-! One physical mass chart and occupation reserve for all signed endpoint jets. -/

noncomputable section
open Filter MeasureTheory NormedSpace Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private RestHilbert ExitColumn from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn
open private markedExitMass from QG.Scalar.Scattering.Collision.Occupation.MarkedMeasuredExitLogJet
open private physicalRestLogCentre exitNormedAlgebraReal exitContinuousSMulReal
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitLogDerivative
attribute [local instance] exitNormedAlgebraReal exitContinuousSMulReal
open private isOpen_dressedExitLogChart exitOperatorRestrictScalars contDiff_exp_exitOperator
  contDiff_exitOperatorRestrictScalars
  from QG.Scalar.Scattering.Collision.Mixed.ExactDressedPhysicalExitLogSmooth
open private iteratedDeriv_eq_prescribed exists_exp_deriv_bound norm_iteratedDeriv_exp_of_prescribed
  norm_iteratedDeriv_signedExit_product markedExitMass_cubic_logPrice contDiffOn_timeSlice
  from QG.Scalar.Scattering.Collision.Mixed.ExactDressedPhysicalExitLogJetBounds
open private angularAllOrdersCap angularAllOrdersCap_mem from QG.Scalar.Scattering.Collision.Mixed.TrialAngularAllOrders
open private trialMixedRestColumnOperator_selfAdjoint
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedBounds

private abbrev ExitOp := ExitColumn →L[ℂ] ExitColumn

private local instance : IsBoundedSMul ℝ ExitOp :=
  IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le

private theorem norm_iteratedDeriv_exitOp_mul
    {S : Set ℝ} (hS : IsOpen S) {m k : ℕ} (hk : k ≤ m)
    {f g : ℝ → ExitOp}
    (hf : ContDiffOn ℝ m f S) (hg : ContDiffOn ℝ m g S)
    (x : ℝ) (hx : x ∈ S) {D E : ℝ} (hD : 0 ≤ D)
    (hF : ∀ j ≤ k, ‖iteratedDeriv j f x‖ ≤ D)
    (hG : ∀ j ≤ k, ‖iteratedDeriv j g x‖ ≤ E) :
    ‖iteratedDeriv k (fun y => f y * g y) x‖ ≤ (2 : ℝ)^k * D * E := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hS.uniqueDiffOn hx (by exact_mod_cast hk)
  simp only [iteratedFDerivWithin_of_isOpen _ hS hx, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * D * E := by
      apply Finset.sum_le_sum
      intro j hj
      gcongr
      · exact hF j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      · exact hG (k-j) (Nat.sub_le _ _)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      norm_num

private theorem norm_iteratedDeriv_exitOp_pow
    {S : Set ℝ} (hS : IsOpen S) (m N : ℕ) (f : ℝ → ExitOp)
    (hf : ContDiffOn ℝ m f S) (x : ℝ) (hx : x ∈ S)
    {D : ℝ} (hD : 0 ≤ D) (hF : ∀ j ≤ m, ‖iteratedDeriv j f x‖ ≤ D) :
    ∀ k ≤ m, ‖iteratedDeriv k (fun y => f y ^ N) x‖ ≤ ((2 : ℝ)^m * D)^N := by
  induction N with
  | zero =>
    intro k hk
    rcases k with _ | k
    · rw [pow_zero, iteratedDeriv_zero, pow_zero]
      change ‖ContinuousLinearMap.id ℂ ExitColumn‖ ≤ 1
      exact ContinuousLinearMap.norm_id_le
    · rw [show (fun y => f y ^ 0) = fun _ => (1 : ExitOp) by simp only [pow_zero]]
      rw [iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero k), norm_zero, pow_zero]
      exact zero_le_one
  | succ N ih =>
    intro k hk
    simp only [pow_succ]
    refine (norm_iteratedDeriv_exitOp_mul hS hk (hf.pow N) hf x hx (by positivity)
      (fun j hj => ih j (hj.trans hk)) (fun j hj => hF j (hj.trans hk))).trans ?_
    rw [show ((2:ℝ)^m * D)^N * ((2:ℝ)^m * D) =
      (2:ℝ)^m * ((2:ℝ)^m * D)^N * D by ring]
    gcongr
    norm_num

set_option maxHeartbeats 1000000 in
private theorem exists_norm_iteratedDeriv_signedAngularExp_bounded (m : ℕ) {D : ℝ}
    (hD : 0 ≤ D) :
    ∃ G ≥ (0 : ℝ), ∀ {S : Set ℝ} (_ : IsOpen S) (J : ℕ → ℝ → ExitOp),
      ContDiffOn ℝ m (J 0) S →
      (∀ k < m, ∀ x ∈ S, HasDerivAt (J k) (J (k+1) x) x) →
      (∀ k ≤ m, ∀ x ∈ S, ‖J k x‖ ≤ D) →
      (∀ x ∈ S, IsSelfAdjoint (J 0 x)) →
      ∀ s : ℝ, |s| ≤ 1 → ∀ k ≤ m, ∀ x ∈ S,
        ‖iteratedDeriv k (fun y => exp (s • (Complex.I • J 0 y))) x‖ ≤ G := by
  obtain ⟨ε,hε,F,hF,hExp⟩ := exists_exp_deriv_bound (𝔸 := ExitOp) m
  let δ := min (ε/2) 1
  have hδ : 0 < δ := lt_min (half_pos hε) zero_lt_one
  obtain ⟨N,hN⟩ := exists_nat_gt (D / δ)
  have hNpos : (0 : ℝ) < N := (div_nonneg hD hδ.le).trans_lt hN
  have hScaled : D / N ≤ δ := (div_le_iff₀ hNpos).2
    (by rw [mul_comm δ]; exact (div_le_iff₀ hδ).1 hN.le)
  let E := max 1 ((m.factorial : ℝ) * F)
  have hE : 0 ≤ E := zero_le_one.trans (le_max_left _ _)
  refine ⟨((2 : ℝ)^m * E)^N,by positivity,?_⟩
  intro S hS J hJ hJD hJB hSelf s hs k hk x hx
  let t := s / (N : ℝ)
  let L : ExitOp →L[ℝ] ExitOp :=
    (((t : ℂ) • (Complex.I • ContinuousLinearMap.id ℂ ExitOp))).restrictScalars ℝ
  let V (j : ℕ) (y : ℝ) := L (J j y)
  have hV : ContDiffOn ℝ m (V 0) S := L.contDiff.comp_contDiffOn hJ
  have hVD : ∀ j < m, ∀ y ∈ S, HasDerivAt (V j) (V (j+1) y) y :=
    fun j hj y hy => L.hasFDerivAt.comp_hasDerivAt y (hJD j hj y hy)
  have hVB (j : ℕ) (hj : j ≤ m) (y : ℝ) (hy : y ∈ S) : ‖V j y‖ ≤ δ := by
    change ‖((s / N : ℝ) : ℂ) • (Complex.I • J j y)‖ ≤ _
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_I, one_mul,
      Real.norm_eq_abs, abs_div, Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_left (hJB j hj y hy)
      (div_nonneg (abs_nonneg s) hNpos.le)).trans ?_
    calc
      _ ≤ (1 / (N : ℝ)) * D :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs hNpos.le) hD
      _ = D / N := by ring
      _ ≤ δ := hScaled
  let f (y : ℝ) := exp (V 0 y)
  have hf : ContDiffOn ℝ m f S := (contDiff_exp_exitOperator m).comp_contDiffOn hV
  have hfj (j : ℕ) (hj : j ≤ m) : ‖iteratedDeriv j f x‖ ≤ E := by
    cases j with
    | zero =>
      rw [iteratedDeriv_zero]
      refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_).trans
        (le_max_left _ _)
      change ‖exp (t • (Complex.I • J 0 x)) v‖ ≤ 1 * ‖v‖
      rw [one_mul]
      exact (norm_exp_imag_selfAdjoint_apply (J 0 x) (hSelf x hx) t v).le
    | succ j =>
      exact (norm_iteratedDeriv_exp_of_prescribed hS m V hV hVD hε hExp hVB hj x hx).trans
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hF).trans
          (le_max_right _ _))
  have hEq (y : ℝ) : exp (s • (Complex.I • J 0 y)) = f y ^ N := by
    let : NormedAlgebra ℚ ExitOp := NormedAlgebra.restrictScalars ℚ ℂ ExitOp
    rw [← exp_nsmul]
    congr 1
    change s • (Complex.I • J 0 y) = N • (t • (Complex.I • J 0 y))
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    dsimp only [t]
    field_simp
  simp_rw [hEq]
  exact norm_iteratedDeriv_exitOp_pow hS m N f hf x hx hE hfj k hk

set_option maxHeartbeats 1500000 in
/-- Every finite order uses the same physical reserve and geometric mass
cap. At each order the endpoint bound is uniform over all trial profiles
satisfying the displayed coefficient bound, and over both signed times. -/
theorem exists_exact_dressedPhysicalExit_atAngularCap (A₀ : CollisionData)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), A.χ = A₀.χ → (∀ d, A.R d ≤ R d) →
        ∀ (c : Constants), OrderedChargeEquation c A →
        let a := angularAllOrdersCap A
        ∀ (α : ℝ) (hα : 0 ≤ α) (hA : A.Rs ≤ 1/2),
          ∃ (hR : ∀ n, A.R (2+(2+n)) ≤ Real.exp (-2)), ∀ (m : ℕ) (B : ℝ), 0 ≤ B →
          ∃ C ≥ (0 : ℝ), ∃ b : ℕ,
          ∀ (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)),
            ContDiff ℝ m (fun y => β (Real.exp y)) →
            (∀ k ≤ m, ∀ x, x < 0 →
              ‖iteratedDeriv k (fun y => Real.exp y * β (Real.exp y)) x‖ ≤ B * Real.exp x) →
            let S := {x | Real.exp x < a ∧ markedExitMass c x < 1}
            let J := weightedPhysicalExitLogJet A c α hA hR
            let U := signedPhysicalAngularDressing A c β hβ
            (∀ x ∈ S, ∀ s, (fixedTotalWeightDecode α hα).compLp (U x s (J 0 x)) =
              fixedTotalDressedPhysicalMixedColumn A c β hβ (physicalRestLogCentre c x) s) ∧
            ContDiffOn ℝ m (fun p : ℝ × ℝ => U p.1 p.2 (J 0 p.1)) (Prod.fst ⁻¹' S) ∧
            ContDiffOn ℝ m (fun p : ℝ × ℝ =>
              fixedTotalDressedPhysicalMixedColumn A c β hβ (physicalRestLogCentre c p.1) p.2)
                (Prod.fst ⁻¹' S) ∧
            ∀ j ≤ m, ∀ x ∈ S, ∀ s : ℝ, |s| ≤ 1 →
              ‖iteratedDeriv j (fun y => U y s (J 0 y)) x‖ ≤
                C * Real.exp ((3/2 : ℝ)*x) * (1+|x|)^b ∧
              ‖iteratedDeriv j (fun y => fixedTotalDressedPhysicalMixedColumn A c β hβ
                  (physicalRestLogCentre c y) s) x‖ ≤
                C * Real.exp ((3/2 : ℝ)*x) * (1+|x|)^b := by
  obtain ⟨R,hRa,hRp,hRc,hBare⟩ := exists_weightedPhysicalExit_allOrders A₀ cap hcap
  refine ⟨R,hRa,hRp,hRc,?_⟩
  intro A hχ hR c hCharge a α hα hA
  obtain ⟨hCut,hJ,hDecode,hColumn,hBarePrice⟩ := hBare A hχ hR c α hα hA
  refine ⟨hCut,?_⟩
  intro m B hB
  obtain ⟨D,hD,b,hCubic⟩ := hBarePrice m
  obtain ⟨M,hM,hPrice⟩ := markedExitMass_cubic_logPrice c b
  obtain ⟨E,hE,hKJ⟩ := exists_trialAngularOperatorLogJets_allOrders A c hCharge m hB
  obtain ⟨G,hG,hExp⟩ := exists_norm_iteratedDeriv_signedAngularExp_bounded m hE
  refine ⟨(2 : ℝ)^m * G * (D*M),by positivity,b,?_⟩
  intro β hβ hβLog hProfile S J U
  obtain ⟨K,hZero,hKD,hSmall,hK⟩ := hKJ β hβ hβLog hProfile
  have hS := isOpen_dressedExitLogChart c a
  have hJ₀ : ContDiffOn ℝ m (J 0) S := (hColumn m).mono (fun _ hx => hx.2)
  let V (k : ℕ) (x : ℝ) := (K k x).columnOperator (H := RestHilbert.E) angularPhase
  have hV : ContDiffOn ℝ m (V 0) S := hK.mono (fun _ hx => hx.1)
  have hVD : ∀ k < m, ∀ x ∈ S, HasDerivAt (V k) (V (k+1) x) x :=
    fun k hk x hx => hKD k hk x hx.1
  have hVS : ∀ k ≤ m, ∀ x ∈ S, ‖V k x‖ ≤ E :=
    fun k hk x hx => hSmall k hk x hx.1
  have hSelf (x : ℝ) (_ : x ∈ S) : IsSelfAdjoint (V 0 x) := by
    dsimp only [V]
    rw [hZero]
    exact trialMixedRestColumnOperator_selfAdjoint A c β hβ _
  have hEq (x : ℝ) (hx : x ∈ S) (s : ℝ) :
      (fixedTotalWeightDecode α hα).compLp (U x s (J 0 x)) =
        fixedTotalDressedPhysicalMixedColumn A c β hβ (physicalRestLogCentre c x) s :=
    fixedTotalDressedPhysicalMixedColumn_decode A c β hβ (physicalRestLogCentre c x) s hα (J 0 x)
      (hDecode x hx.2)
  have hK' : ContDiffOn ℝ m (fun p : ℝ × ℝ => V 0 p.1) (Prod.fst ⁻¹' S) :=
    hV.comp contDiff_fst.contDiffOn (fun _ hp => hp)
  let I := ((Complex.I : ℂ) • ContinuousLinearMap.id ℂ ExitOp).restrictScalars ℝ
  have hI := I.contDiff.contDiffOn.comp hK' (mapsTo_univ _ _)
  have hU : ContDiffOn ℝ m (fun p : ℝ × ℝ => U p.1 p.2) (Prod.fst ⁻¹' S) := by
    have ht : ContDiffOn ℝ m (fun p : ℝ × ℝ => p.2) (Prod.fst ⁻¹' S) := contDiff_snd.contDiffOn
    have h := (contDiff_exp_exitOperator m).comp_contDiffOn (ht.smul hI)
    refine h.congr ?_
    intro p _
    change U p.1 p.2 = exp (p.2 • I (V 0 p.1))
    simp only [V,hZero]
    rfl
  have hc : ContDiffOn ℝ m (fun p : ℝ × ℝ => J 0 p.1) (Prod.fst ⁻¹' S) :=
    hJ₀.comp contDiff_fst.contDiffOn (fun _ hp => hp)
  let Res : ExitOp →L[ℝ] (ExitColumn →L[ℝ] ExitColumn) := exitOperatorRestrictScalars
  have hRes : ContDiff ℝ m Res := contDiff_exitOperatorRestrictScalars m
  have hReal : ContDiffOn ℝ m (fun p : ℝ × ℝ => Res (U p.1 p.2)) (Prod.fst ⁻¹' S) :=
    hRes.comp_contDiffOn hU
  have hWeighted : ContDiffOn ℝ m (fun p : ℝ × ℝ => U p.1 p.2 (J 0 p.1)) (Prod.fst ⁻¹' S) :=
    hReal.clm_apply hc
  let dec₀ := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) α hα
  let dec : ExitColumn →L[ℝ] ExitColumn := (dec₀.compLpL 2 angularPhase).restrictScalars ℝ
  have hPhysical := (dec.contDiff.comp_contDiffOn hWeighted).congr (fun p hp => (hEq p.1 hp p.2).symm)
  refine ⟨hEq,hWeighted,hPhysical,?_⟩
  intro j hj x hx s hs
  have hAtTime : ContDiffOn ℝ m (fun y => U y s) S := contDiffOn_timeSlice hU s
  have hUJ (k : ℕ) (hk : k ≤ j) : ‖iteratedDeriv k (fun y => U y s) x‖ ≤ G := by
    have he : (fun y => U y s) = fun y => exp (s • (Complex.I • V 0 y)) := by
      funext y
      simp only [V,hZero,U,signedPhysicalAngularDressing]
    rw [he]
    exact hExp hS V hV hVD hVS hSelf s hs k (hk.trans hj) x hx
  let P := (D*M)*Real.exp ((3/2 : ℝ)*x)*(1+|x|)^b
  have hJP (k : ℕ) (hk : k ≤ j) : ‖iteratedDeriv k (J 0) x‖ ≤ P := by
    rw [iteratedDeriv_eq_prescribed hS J m (fun i _ y hy => hJ i y hy.2) k (hk.trans hj) x hx]
    exact (hCubic k (hk.trans hj) x hx.2).trans (by
      rw [mul_assoc D, show P = D * (M * Real.exp ((3/2 : ℝ)*x) * (1+|x|)^b) by dsimp [P]; ring]
      exact mul_le_mul_of_nonneg_left (hPrice x hx.2) hD)
  have hPaid : ‖iteratedDeriv j (fun y => U y s (J 0 y)) x‖ ≤
      (2 : ℝ)^m * G * (D*M) * Real.exp ((3/2 : ℝ)*x) * (1+|x|)^b := by
    refine (norm_iteratedDeriv_signedExit_product hS m _ (J 0)
      hAtTime hJ₀ x hx hj hG (by dsimp [P]; positivity) hUJ hJP).trans ?_
    calc
      _ ≤ (2 : ℝ)^m * G * P := by
        gcongr
        norm_num
      _ = _ := by dsimp [P]; ring
  refine ⟨hPaid,?_⟩
  let f (y : ℝ) := U y s (J 0 y)
  let g (y : ℝ) := fixedTotalDressedPhysicalMixedColumn A c β hβ (physicalRestLogCentre c y) s
  have hDec : ‖dec‖ ≤ 1 := by
    rw [show dec = (dec₀.compLpL 2 angularPhase).restrictScalars ℝ from rfl,
      ContinuousLinearMap.norm_restrictScalars]
    refine (ContinuousLinearMap.norm_compLpL_le dec₀).trans
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_)
    simpa only [one_mul] using norm_fixedTotalWeightDecode_apply_le α hα u
  have hf : ContDiffOn ℝ m f S := contDiffOn_timeSlice hWeighted s
  have he : g =ᶠ[𝓝 x] dec ∘ f :=
    (show ∀ᶠ y in 𝓝 x, y ∈ S from hS.mem_nhds hx).mono fun y hy => (hEq y hy s).symm
  have he' := (he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds
  have hNorm := dec.norm_iteratedFDeriv_comp_left (hf.contDiffAt (hS.mem_nhds hx))
    (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ m)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hNorm
  change ‖iteratedDeriv j g x‖ ≤ _
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, he', norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hNorm.trans ((mul_le_of_le_one_left (norm_nonneg _) hDec).trans hPaid)

theorem exists_exact_dressedPhysicalExit_allOrders_uniform (A₀ : CollisionData)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (base : CollisionData), base.χ = A₀.χ →
        ∀ (c : Constants), OrderedChargeEquation c base →
        ∃ a ∈ Ioc (0 : ℝ) 1, ∀ (widths : CollisionData), (∀ d, widths.R d ≤ R d) →
          let A := withExitRadii base widths
          ∀ (α : ℝ) (hα : 0 ≤ α) (hA : A.Rs ≤ 1/2),
          ∃ (hR : ∀ n, A.R (2+(2+n)) ≤ Real.exp (-2)), ∀ (m : ℕ) (B : ℝ), 0 ≤ B →
          ∃ C ≥ (0 : ℝ), ∃ b : ℕ,
          ∀ (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)),
            ContDiff ℝ m (fun y => β (Real.exp y)) →
            (∀ k ≤ m, ∀ x, x < 0 →
              ‖iteratedDeriv k (fun y => Real.exp y * β (Real.exp y)) x‖ ≤ B * Real.exp x) →
            let S := {x | Real.exp x < a ∧ markedExitMass c x < 1}
            let J := weightedPhysicalExitLogJet A c α hA hR
            let U := signedPhysicalAngularDressing A c β hβ
            (∀ x ∈ S, ∀ s, (fixedTotalWeightDecode α hα).compLp (U x s (J 0 x)) =
              fixedTotalDressedPhysicalMixedColumn A c β hβ (physicalRestLogCentre c x) s) ∧
            ContDiffOn ℝ m (fun p : ℝ × ℝ => U p.1 p.2 (J 0 p.1)) (Prod.fst ⁻¹' S) ∧
            ContDiffOn ℝ m (fun p : ℝ × ℝ =>
              fixedTotalDressedPhysicalMixedColumn A c β hβ (physicalRestLogCentre c p.1) p.2)
                (Prod.fst ⁻¹' S) ∧
            ∀ j ≤ m, ∀ x ∈ S, ∀ s : ℝ, |s| ≤ 1 →
              ‖iteratedDeriv j (fun y => U y s (J 0 y)) x‖ ≤
                C * Real.exp ((3/2 : ℝ)*x) * (1+|x|)^b ∧
              ‖iteratedDeriv j (fun y => fixedTotalDressedPhysicalMixedColumn A c β hβ
                  (physicalRestLogCentre c y) s) x‖ ≤
                C * Real.exp ((3/2 : ℝ)*x) * (1+|x|)^b := by
  obtain ⟨R,hRa,hRp,hRc,hExit⟩ := exists_exact_dressedPhysicalExit_atAngularCap A₀ cap hcap
  refine ⟨R,hRa,hRp,hRc,fun base hχ c hCharge => ?_⟩
  refine ⟨angularAllOrdersCap base,angularAllOrdersCap_mem base,fun widths hR => ?_⟩
  exact hExit (withExitRadii base widths) hχ hR c hCharge

theorem exists_exact_dressedPhysicalExit_allOrders (A₀ : CollisionData)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), A.χ = A₀.χ → (∀ d, A.R d ≤ R d) →
        ∀ (c : Constants), OrderedChargeEquation c A →
        ∃ a ∈ Ioc (0 : ℝ) 1, ∀ (α : ℝ) (hα : 0 ≤ α) (hA : A.Rs ≤ 1/2),
          ∃ (hR : ∀ n, A.R (2+(2+n)) ≤ Real.exp (-2)), ∀ (m : ℕ) (B : ℝ), 0 ≤ B →
          ∃ C ≥ (0 : ℝ), ∃ b : ℕ,
          ∀ (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)),
            ContDiff ℝ m (fun y => β (Real.exp y)) →
            (∀ k ≤ m, ∀ x, x < 0 →
              ‖iteratedDeriv k (fun y => Real.exp y * β (Real.exp y)) x‖ ≤ B * Real.exp x) →
            let S := {x | Real.exp x < a ∧ markedExitMass c x < 1}
            let J := weightedPhysicalExitLogJet A c α hA hR
            let U := signedPhysicalAngularDressing A c β hβ
            (∀ x ∈ S, ∀ s, (fixedTotalWeightDecode α hα).compLp (U x s (J 0 x)) =
              fixedTotalDressedPhysicalMixedColumn A c β hβ (physicalRestLogCentre c x) s) ∧
            ContDiffOn ℝ m (fun p : ℝ × ℝ => U p.1 p.2 (J 0 p.1)) (Prod.fst ⁻¹' S) ∧
            ContDiffOn ℝ m (fun p : ℝ × ℝ =>
              fixedTotalDressedPhysicalMixedColumn A c β hβ (physicalRestLogCentre c p.1) p.2)
                (Prod.fst ⁻¹' S) ∧
            ∀ j ≤ m, ∀ x ∈ S, ∀ s : ℝ, |s| ≤ 1 →
              ‖iteratedDeriv j (fun y => U y s (J 0 y)) x‖ ≤
                C * Real.exp ((3/2 : ℝ)*x) * (1+|x|)^b ∧
              ‖iteratedDeriv j (fun y => fixedTotalDressedPhysicalMixedColumn A c β hβ
                  (physicalRestLogCentre c y) s) x‖ ≤
                C * Real.exp ((3/2 : ℝ)*x) * (1+|x|)^b := by
  obtain ⟨R,hRa,hRp,hRc,hExit⟩ := exists_exact_dressedPhysicalExit_allOrders_uniform A₀ cap hcap
  refine ⟨R,hRa,hRp,hRc,fun A hχ hR c hCharge => ?_⟩
  obtain ⟨a,ha,hA⟩ := hExit A hχ c hCharge
  exact ⟨a,ha,hA A hR⟩

end QG.Scalar.Scattering
