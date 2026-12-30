import QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceCoefficient
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Lift the finite projected quotient and its jets to bounded spatial profiles. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap Metric Set
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Fields

universe u
variable {Y E S V : Type u} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup V] [NormedSpace ℝ V]

/- Compose a bounded family of projected-coordinate differentials with
the original projection in its input slot. -/
omit [FiniteDimensional ℝ S] in
private theorem physicalTrace_LInf_precompose (P : Y → E →L[ℝ] S)
    (hPMeas : AEStronglyMeasurable P μ) {K : ℝ} (hK : 0 ≤ K)
    (hP : ∀ y, ‖P y‖ ≤ K) :
    ∃ C : Lp (S →L[ℝ] V) ⊤ μ →L[ℝ] E →L[ℝ] Lp V ⊤ μ,
      ‖C‖ ≤ K ∧ ∀ d h, ⇑(C d h) =ᵐ[μ] fun y => d y (P y h) := by
  have hEval (x : E) : AEStronglyMeasurable (fun y => P y x) μ :=
    (ContinuousLinearMap.apply ℝ S x).continuous.comp_aestronglyMeasurable hPMeas
  obtain ⟨J, hJ, hJRep⟩ := registeredTrace_LInf_clm P hK hEval hP
  let B : (S →L[ℝ] V) →L[ℝ] S →L[ℝ] V := (ContinuousLinearMap.apply ℝ V).flip
  let H := B.holderL μ ⊤ ⊤ ⊤
  let C := ((compL ℝ E (Lp S ⊤ μ) (Lp V ⊤ μ)).flip J).comp H
  have hB : ‖B‖ ≤ 1 := by
    change ‖ContinuousLinearMap.id ℝ (S →L[ℝ] V)‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  refine ⟨C, opNorm_le_bound C hK fun d => ?_, fun d h => ?_⟩
  · refine opNorm_le_bound _ (by positivity) fun h => ?_
    change ‖B.holder ⊤ d (J h)‖ ≤ (K * ‖d‖) * ‖h‖
    calc
      _ ≤ ‖B‖ * ‖d‖ * ‖J h‖ := norm_holder_apply_apply_le B d (J h)
      _ ≤ 1 * ‖d‖ * (K * ‖h‖) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
          ((J.le_opNorm h).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _)))
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · filter_upwards [coeFn_holder (r := ⊤) B d (J h), hJRep h] with y he hy
    change (B.holder ⊤ d (J h)) y = d y (P y h)
    rw [he, hy]
    rfl

omit [NormedSpace ℝ V] in
private theorem physicalTrace_projectedLp_continuous (b : S → V) (hb : Continuous b)
    (P : Y → E →L[ℝ] S) {K : ℝ} (hP : ∀ y, ‖P y‖ ≤ K)
    {c : E → Lp V ⊤ μ} (hc : ∀ z, ⇑(c z) =ᵐ[μ] fun y => b (P y z)) :
    Continuous c := by
  refine continuous_iff_continuousAt.mpr fun z => Metric.continuousAt_iff.mpr fun ε hε => ?_
  let A := max 1 K
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hOp (y : Y) (x : E) : ‖P y x‖ ≤ A * ‖x‖ :=
    ((P y).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ((hP y).trans (le_max_right _ _)) (norm_nonneg _))
  let R := A * (1 + ‖z‖)
  have hUnif := (isCompact_closedBall (0 : S) R).uniformContinuousOn_of_continuous hb.continuousOn
  obtain ⟨δ, hδ, hMod⟩ := Metric.uniformContinuousOn_iff.mp hUnif (ε / 2) (by positivity)
  refine ⟨min 1 (δ / A), lt_min zero_lt_one (div_pos hδ hA), fun x hx => ?_⟩
  rw [dist_eq_norm] at hx ⊢
  have hxN : ‖x‖ ≤ 1 + ‖z‖ := by
    rw [← sub_add_cancel x z]
    exact (norm_add_le _ _).trans (add_le_add_left (hx.le.trans (min_le_left _ _)) _)
  have hzN : ‖z‖ ≤ 1 + ‖z‖ := by linarith
  have hNear (y : Y) : dist (P y x) (P y z) < δ := by
    rw [dist_eq_norm, ← map_sub]
    apply (hOp y (x - z)).trans_lt
    rw [mul_comm, ← lt_div_iff₀ hA]
    exact hx.trans_le (min_le_right _ _)
  refine (registeredTrace_LInf_bound (by positivity : 0 ≤ ε / 2) ?_).trans_lt (by linarith)
  filter_upwards [Lp.coeFn_sub (c x) (c z), hc x, hc z] with y hd hcx hcz
  have hxP : P y x ∈ closedBall (0 : S) R :=
    mem_closedBall_zero_iff.mpr ((hOp y x).trans (mul_le_mul_of_nonneg_left hxN hA.le))
  have hzP : P y z ∈ closedBall (0 : S) R :=
    mem_closedBall_zero_iff.mpr ((hOp y z).trans (mul_le_mul_of_nonneg_left hzN hA.le))
  simpa only [hd, Pi.sub_apply, hcx, hcz, ← dist_eq_norm] using (hMod _ hxP _ hzP (hNear y)).le

private theorem physicalTrace_projectedLp_fderiv (b : S → V) (hb : ContDiff ℝ 1 b)
    (P : Y → E →L[ℝ] S) (hPMeas : AEStronglyMeasurable P μ)
    {K M M₁ : ℝ} (hK : 0 ≤ K) (hP : ∀ y, ‖P y‖ ≤ K)
    (hM : ∀ p, ‖b p‖ ≤ M) (hM₁ : ∀ p, ‖fderiv ℝ b p‖ ≤ M₁)
    {c : E → Lp V ⊤ μ} (hc : ∀ z, ⇑(c z) =ᵐ[μ] fun y => b (P y z))
    {d : E → Lp (S →L[ℝ] V) ⊤ μ} (hd : ∀ z, ⇑(d z) =ᵐ[μ] fun y => fderiv ℝ b (P y z)) :
    ∃ C : Lp (S →L[ℝ] V) ⊤ μ →L[ℝ] E →L[ℝ] Lp V ⊤ μ, ‖C‖ ≤ K ∧
      ∀ z, HasFDerivAt c (C (d z)) z := by
  obtain ⟨C, hC, hCRep⟩ := physicalTrace_LInf_precompose (V := V) P hPMeas hK hP
  refine ⟨C, hC, fun z => ?_⟩
  obtain ⟨c', D, hD, hc', _, _, hDRep⟩ :=
    registeredTrace_projected_LInf_hasFDerivAt b hb P hPMeas hK
      ((norm_nonneg _).trans (hM₁ 0)) hP hM hM₁ z
  have he : c' = c := funext fun x => Lp.ext ((hc' x).trans (hc x).symm)
  have heD : D = C (d z) := by
    ext h : 1
    apply Lp.ext
    filter_upwards [hDRep h, hCRep (d z) h, hd z] with y hy he hy'
    exact hy.trans (he.trans (congrArg (fun L : S →L[ℝ] V => L (P y h)) hy')).symm
  rwa [he, heD] at hD

/-- The spatial lift of a bounded finite-dimensional quotient jet has the
same differentiability order. The k-th derivative costs k projection maps. -/
theorem physicalTrace_projectedLp_jets (n : ℕ) (b : S → V) (hb : ContDiff ℝ n b)
    (P : Y → E →L[ℝ] S) (hPMeas : AEStronglyMeasurable P μ)
    {K : ℝ} (hK : 0 ≤ K) (hP : ∀ y, ‖P y‖ ≤ K)
    (M : ℕ → ℝ) (hM : ∀ m ≤ n, ∀ p, ‖iteratedFDeriv ℝ m b p‖ ≤ M m)
    {c : E → Lp V ⊤ μ} (hc : ∀ z, ⇑(c z) =ᵐ[μ] fun y => b (P y z)) :
    ContDiff ℝ n c ∧ ∀ m ≤ n, ∀ z, ‖iteratedFDeriv ℝ m c z‖ ≤ M m * K ^ m := by
  induction n generalizing V M with
  | zero =>
    refine ⟨contDiff_zero.mpr (physicalTrace_projectedLp_continuous b hb.continuous P hP hc), ?_⟩
    intro m hm z
    have hm' : m = 0 := Nat.eq_zero_of_le_zero hm
    subst m
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    have h0 : ∀ p, ‖b p‖ ≤ M 0 := by
      simpa only [norm_iteratedFDeriv_zero] using hM 0 le_rfl
    exact registeredTrace_LInf_bound ((norm_nonneg _).trans (h0 0))
      ((hc z).mono fun y hy => hy ▸ h0 (P y z))
  | succ n ih =>
    have hb₁ : ContDiff ℝ 1 b := hb.of_le (by exact_mod_cast Nat.succ_pos n)
    have hD : ContDiff ℝ n (fderiv ℝ b) := hb.fderiv_right (by
      exact_mod_cast le_rfl (a := n + 1))
    let N (m : ℕ) := M (m + 1)
    have hN (m : ℕ) (hm : m ≤ n) (p : S) :
        ‖iteratedFDeriv ℝ m (fderiv ℝ b) p‖ ≤ N m := by
      rw [norm_iteratedFDeriv_fderiv]
      exact hM _ (Nat.succ_le_succ hm) p
    have h₀ (p : S) : ‖b p‖ ≤ M 0 := by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
      exact hM 0 (Nat.zero_le _) p
    have h₁ (p : S) : ‖fderiv ℝ b p‖ ≤ N 0 := by
      simpa only [norm_iteratedFDeriv_zero] using hN 0 (Nat.zero_le _) p
    have hLp (z : E) : MemLp (fun y => fderiv ℝ b (P y z)) ⊤ μ :=
      memLp_top_of_bound (hD.continuous.comp_aestronglyMeasurable
        ((ContinuousLinearMap.apply ℝ S z).continuous.comp_aestronglyMeasurable hPMeas))
        (N 0) (.of_forall fun y => h₁ (P y z))
    let d (z : E) := (hLp z).toLp (fun y => fderiv ℝ b (P y z))
    have hd (z : E) : ⇑(d z) =ᵐ[μ] fun y => fderiv ℝ b (P y z) :=
      (hLp z).coeFn_toLp
    obtain ⟨hdC, hdB⟩ := ih (fderiv ℝ b) hD N hN hd
    obtain ⟨C, hC, hcD⟩ := physicalTrace_projectedLp_fderiv b hb₁ P hPMeas hK hP h₀ h₁ hc hd
    have hEq : fderiv ℝ c = C ∘ d := funext fun z => (hcD z).fderiv
    have hCd : ContDiff ℝ n (fderiv ℝ c) := hEq ▸ (C.contDiff.comp hdC)
    refine ⟨?_, fun m hm z => ?_⟩
    · have h : ContDiff ℝ ((n : ℕ∞ω) + 1) c := contDiff_succ_iff_fderiv.mpr
        ⟨fun z => (hcD z).differentiableAt, by simp, hCd⟩
      exact_mod_cast h
    · cases m with
      | zero =>
        rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
        exact registeredTrace_LInf_bound ((norm_nonneg _).trans (h₀ 0))
          ((hc z).mono fun y hy => hy ▸ h₀ (P y z))
      | succ m =>
        have hm' : m ≤ n := Nat.le_of_succ_le_succ hm
        rw [← norm_iteratedFDeriv_fderiv (n := m), hEq, pow_succ]
        have hB := C.norm_iteratedFDeriv_comp_left (x := z) hdC.contDiffAt
          (n := m) (by exact_mod_cast hm')
        have hNN := (norm_nonneg _).trans (hN m hm' 0)
        exact (hB.trans (mul_le_mul hC (hdB m hm' z) (norm_nonneg _) hK)).trans_eq (by
          simp only [N]
          ring)

end QG.Scalar.Fields
