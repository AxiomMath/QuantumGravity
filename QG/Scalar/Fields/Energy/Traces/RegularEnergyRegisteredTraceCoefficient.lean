import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Uniform differentiation of translated coefficients in Lebesgue L∞. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap Metric Set
open scoped ENNReal Topology ContDiff

namespace QG.Scalar.Fields

variable {Y E V S : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

omit [NormedSpace ℝ V] in
theorem registeredTrace_LInf_bound {f : Lp V ⊤ μ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ y ∂μ, ‖f y‖ ≤ C) : ‖f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hf)).trans_eq
    (ENNReal.toReal_ofReal hC)

/-- Lift a bounded, measurable family of linear maps into L∞. -/
theorem registeredTrace_LInf_clm (D : Y → E →L[ℝ] V) {K : ℝ} (hK : 0 ≤ K)
    (hDMeas : ∀ h, AEStronglyMeasurable (fun y => D y h) μ) (hD : ∀ y, ‖D y‖ ≤ K) :
    ∃ L : E →L[ℝ] Lp V ⊤ μ, ‖L‖ ≤ K ∧ ∀ h, ⇑(L h) =ᵐ[μ] fun y => D y h := by
  have hb (h : E) (y : Y) : ‖D y h‖ ≤ K * ‖h‖ :=
    ((D y).le_opNorm h).trans (mul_le_mul_of_nonneg_right (hD y) (norm_nonneg h))
  let hLp (h : E) := memLp_top_of_bound (hDMeas h) (K * ‖h‖) (.of_forall (hb h))
  let d (h : E) := (hLp h).toLp (fun y => D y h)
  have he (h : E) : ⇑(d h) =ᵐ[μ] fun y => D y h := (hLp h).coeFn_toLp
  let L₀ : E →ₗ[ℝ] Lp V ⊤ μ :=
    { toFun := d
      map_add' := fun u v => Lp.ext (by
        filter_upwards [he (u + v), he u, he v, Lp.coeFn_add (d u) (d v)] with y huv hu hv hAdd
        simpa only [huv, hu, hv, Pi.add_apply, map_add] using hAdd.symm)
      map_smul' := fun r u => Lp.ext (by
        filter_upwards [he (r • u), he u, Lp.coeFn_smul r (d u)] with y hru hu hSmul
        simpa only [RingHom.id_apply, hru, hu, Pi.smul_apply, map_smul] using hSmul.symm) }
  have hBound (h : E) : ‖L₀ h‖ ≤ K * ‖h‖ :=
    registeredTrace_LInf_bound (by positivity) ((he h).mono fun y hy => hy ▸ hb h y)
  let L := L₀.mkContinuous K hBound
  exact ⟨L, L₀.mkContinuous_norm_le hK hBound, he⟩

/-- A pointwise linear derivative with a uniform little-o remainder gives the
Fréchet derivative of the equivalence classes in L∞, for any measure. -/
theorem registeredTrace_LInf_hasFDerivAt {c : E → Y → V} (hc : ∀ z, MemLp (c z) ⊤ μ)
    (z : E) (D : Y → E →L[ℝ] V) {K : ℝ} (hK : 0 ≤ K)
    (hDMeas : ∀ h, AEStronglyMeasurable (fun y => D y h) μ) (hD : ∀ y, ‖D y‖ ≤ K)
    (hRem : ∀ ε > 0, ∀ᶠ x in 𝓝 z, ∀ y, ‖c x y - c z y - D y (x - z)‖ ≤ ε * ‖x - z‖) :
    ∃ L : E →L[ℝ] Lp V ⊤ μ,
      HasFDerivAt (fun x => (hc x).toLp (c x)) L z ∧ ‖L‖ ≤ K ∧
      ∀ h, ⇑(L h) =ᵐ[μ] fun y => D y h := by
  obtain ⟨L, hL, he⟩ := registeredTrace_LInf_clm D hK hDMeas hD
  refine ⟨L, ?_, hL, he⟩
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [hRem ε hε] with x hx
  let C (w : E) := (hc w).toLp (c w)
  change ‖C x - C z - L (x - z)‖ ≤ ε * ‖x - z‖
  apply registeredTrace_LInf_bound (by positivity)
  filter_upwards [(hc x).coeFn_toLp, (hc z).coeFn_toLp, he (x - z),
    Lp.coeFn_sub (C x) (C z), Lp.coeFn_sub (C x - C z) (L (x - z))] with y hcx hcz hd h₁ h₂
  change C x y = c x y at hcx
  change C z y = c z y at hcz
  simpa only [h₂, h₁, Pi.sub_apply, hcx, hcz, hd] using hx y

omit [MeasurableSpace Y] in
/-- Uniform linearization on the projected energy ball. The modulus may
vary by dyad, while the derivative bound used in the trace stays explicit. -/
theorem registeredTrace_projected_remainder [FiniteDimensional ℝ S]
    (b : S → V) (hb : ContDiff ℝ 1 b) (P : Y → E →L[ℝ] S)
    {K : ℝ} (hP : ∀ y, ‖P y‖ ≤ K) (z : E) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 z, ∀ y,
      ‖b (P y x) - b (P y z) - fderiv ℝ b (P y z) (P y (x - z))‖ ≤ ε * ‖x - z‖ := by
  let A := max 1 K
  have hA : 1 ≤ A := le_max_left _ _
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hOp (y : Y) (w : E) : ‖P y w‖ ≤ A * ‖w‖ :=
    ((P y).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right ((hP y).trans (le_max_right _ _)) (norm_nonneg w))
  let R := A * (‖z‖ + 1) + 1
  have hCont : Continuous (fderiv ℝ b) := (hb.fderiv_right (m := 0) (by decide)).continuous
  have hUnif := (isCompact_closedBall (0 : S) R).uniformContinuousOn_of_continuous hCont.continuousOn
  obtain ⟨δ, hδ, hMod⟩ := Metric.uniformContinuousOn_iff.mp hUnif (ε / A) (div_pos hε hA₀)
  let r := min 1 (min (1 / A) (δ / A))
  have hr : 0 < r := lt_min zero_lt_one (lt_min (one_div_pos.mpr hA₀) (div_pos hδ hA₀))
  filter_upwards [Metric.ball_mem_nhds z hr] with x hx y
  have hx₀ : ‖x - z‖ < r := by simpa only [mem_ball, dist_eq_norm] using hx
  have hΔ : ‖P y x - P y z‖ ≤ A * ‖x - z‖ := by rw [← map_sub]; exact hOp y _
  have hΔδ : A * ‖x - z‖ < δ := by
    rw [mul_comm, ← lt_div_iff₀ hA₀]
    exact hx₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hΔ₁ : A * ‖x - z‖ ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ hA₀]
    exact hx₀.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  let p := P y z
  let q := P y x
  let d := A * ‖x - z‖
  have hBall (w : S) (hw : w ∈ closedBall p d) : w ∈ closedBall (0 : S) R := by
    rw [mem_closedBall_zero_iff]
    have hw' : ‖w - p‖ ≤ d := by simpa only [mem_closedBall, dist_eq_norm] using hw
    calc
      ‖w‖ = ‖(w - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ 1 + A * ‖z‖ := add_le_add (hw'.trans hΔ₁) (hOp y z)
      _ ≤ R := by dsimp [R]; nlinarith only [hA]
  have hp : p ∈ closedBall p d := mem_closedBall_self (by dsimp [d]; positivity)
  have hq : q ∈ closedBall p d := by simpa only [mem_closedBall, dist_eq_norm] using hΔ
  let g : S → V := fun w => b w - fderiv ℝ b p w
  have hg (w : S) : HasFDerivAt g (fderiv ℝ b w - fderiv ℝ b p) w :=
    ((hb.differentiable (by decide) w).hasFDerivAt).sub (fderiv ℝ b p).hasFDerivAt
  have hDiff := (convex_closedBall p d).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w _ => (hg w).hasFDerivWithinAt)
    (fun w hw => (show ‖fderiv ℝ b w - fderiv ℝ b p‖ < ε / A from by
      rw [← dist_eq_norm]
      exact hMod w (hBall w hw) p (hBall p hp) (hw.trans_lt hΔδ)).le) hp hq
  calc
    _ = ‖g q - g p‖ := by
      rw [map_sub]
      dsimp only [g, p, q]
      rw [map_sub]
      congr 1
      abel
    _ ≤ ε / A * ‖q - p‖ := hDiff
    _ ≤ ε / A * (A * ‖x - z‖) := mul_le_mul_of_nonneg_left hΔ (by positivity)
    _ = ε * ‖x - z‖ := by field_simp

/-- Apply the L∞ derivative to a continuously differentiable function on
projected energy labels, with the operator price of the actual projection. -/
theorem registeredTrace_projected_LInf_hasFDerivAt [FiniteDimensional ℝ S]
    (b : S → V) (hb : ContDiff ℝ 1 b) (P : Y → E →L[ℝ] S)
    (hPMeas : AEStronglyMeasurable P μ) {K B B₁ : ℝ} (hK : 0 ≤ K) (hB₁ : 0 ≤ B₁)
    (hP : ∀ y, ‖P y‖ ≤ K) (hB : ∀ p, ‖b p‖ ≤ B) (hD : ∀ p, ‖fderiv ℝ b p‖ ≤ B₁)
    (z : E) :
    ∃ c : E → Lp V ⊤ μ, ∃ L : E →L[ℝ] Lp V ⊤ μ, HasFDerivAt c L z ∧
      (∀ x, ⇑(c x) =ᵐ[μ] fun y => b (P y x)) ∧ (∀ x, ‖c x‖ ≤ max 0 B) ∧
      ‖L‖ ≤ B₁ * K ∧ ∀ h, ⇑(L h) =ᵐ[μ] fun y => fderiv ℝ b (P y z) (P y h) := by
  have hEval (x : E) : AEStronglyMeasurable (fun y => P y x) μ :=
    (ContinuousLinearMap.apply ℝ S x).continuous.comp_aestronglyMeasurable hPMeas
  have hc (x : E) : MemLp (fun y => b (P y x)) ⊤ μ :=
    memLp_top_of_bound (hb.continuous.comp_aestronglyMeasurable (hEval x)) B (.of_forall fun y => hB (P y x))
  let D (y : Y) := (fderiv ℝ b (P y z)).comp (P y)
  have hCont : Continuous (fderiv ℝ b) := (hb.fderiv_right (m := 0) (by decide)).continuous
  have hm (h : E) : AEStronglyMeasurable (fun y => D y h) μ :=
    Continuous.comp_aestronglyMeasurable₂ (g := fun d : S →L[ℝ] V => fun p : S => d p)
      (by fun_prop) (hCont.comp_aestronglyMeasurable (hEval z)) (hEval h)
  have hOp (y : Y) : ‖D y‖ ≤ B₁ * K :=
    (opNorm_comp_le _ _).trans (mul_le_mul (hD _) (hP y) (norm_nonneg _) hB₁)
  obtain ⟨L, hL, hLNorm, hLRep⟩ := registeredTrace_LInf_hasFDerivAt hc z D
    (mul_nonneg hB₁ hK) hm hOp (registeredTrace_projected_remainder b hb P hP z)
  refine ⟨_, L, hL, fun x => (hc x).coeFn_toLp, fun x => ?_, hLNorm, hLRep⟩
  apply registeredTrace_LInf_bound (le_max_left _ _)
  filter_upwards [(hc x).coeFn_toLp] with y hy
  rw [hy]
  exact (hB _).trans (le_max_right _ _)

end QG.Scalar.Fields
