import QG.Scalar.Geometry.ForwardRates.ForwardFourResidual

/-! Uniform second derivatives for the actual completed stationary graph. -/

noncomputable section
open Set Metric ContinuousLinearMap Filter
open scoped ContDiff NNReal Topology InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

private theorem implicit_graph_fderiv_lipschitz
    {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : E × A → A} {Z : E → A} {r R B C : ℝ} {L : ℝ≥0}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hF : ContDiffOn ℝ 2 F (ball 0 R))
    (hSecond : ∀ z ∈ ball 0 R, ‖iteratedFDeriv ℝ 2 F z‖ ≤ B)
    (hZ : ContDiffOn ℝ 2 Z (ball 0 r))
    (hLip : LipschitzOnWith L Z (ball 0 r))
    (hGraph : ∀ x ∈ ball 0 r, (x,Z x) ∈ ball (0 : E × A) R)
    (hRoot : ∀ x ∈ ball 0 r, F (x,Z x) = 0)
    (hLower : ∀ x ∈ ball 0 r, ∀ u : A, ‖u‖ ≤ C * ‖fderiv ℝ F (x,Z x) (0,u)‖) :
    ∀ x ∈ ball 0 r, ‖fderiv ℝ (fderiv ℝ Z) x‖ ≤ C * B * (max 1 (L : ℝ))^2 := by
  let M : ℝ := max 1 (L : ℝ)
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  let D : ℝ≥0 := ⟨C * B * M^2, by positivity⟩
  have hFd (z : E × A) (hz : z ∈ ball 0 R) : DifferentiableAt ℝ (fderiv ℝ F) z :=
    ((hF.contDiffAt (isOpen_ball.mem_nhds hz)).fderiv_right_succ (n := 1)).differentiableAt_one
  have hFb (z : E × A) (hz : z ∈ ball 0 R) : ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ B := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hSecond z hz
  have hZero (x : E) (hx : x ∈ ball 0 r) (v : E) :
      fderiv ℝ F (x,Z x) (v,fderiv ℝ Z x v) = 0 := by
    have hZx := ((hZ.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by decide)).hasFDerivAt
    have hFx := ((hF.contDiffAt (isOpen_ball.mem_nhds (hGraph x hx))).differentiableAt
      (by decide)).hasFDerivAt
    have hd := hFx.comp x ((hasFDerivAt_id x).prodMk hZx)
    have he : (fun q => F (q,Z q)) =ᶠ[𝓝 x] (fun _ => (0 : A)) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with q hq using hRoot q hq
    have hz := (hd.congr_of_eventuallyEq he.symm).unique
      (hasFDerivAt_const (c := (0 : A)) x)
    exact DFunLike.congr_fun hz v
  have hD : LipschitzOnWith D (fderiv ℝ Z) (ball 0 r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg D.2 (norm_nonneg _))
    intro v
    have hDiff : ‖(x,Z x) - (y,Z y)‖ ≤ M * ‖x-y‖ := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
      apply max_le
      · exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
      · exact (by simpa only [dist_eq_norm] using hLip.dist_le_mul x hx y hy :
            ‖Z x - Z y‖ ≤ (L : ℝ) * ‖x-y‖).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hJet : ‖(v,fderiv ℝ Z y v)‖ ≤ M * ‖v‖ := by
      rw [Prod.norm_def]
      apply max_le
      · exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
      · exact ((fderiv ℝ Z y).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right
            ((norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hy) hLip).trans
              (le_max_right _ _)) (norm_nonneg _))
    have hDf := (convex_ball (0 : E × A) R).norm_image_sub_le_of_norm_fderiv_le
      hFd hFb (hGraph y hy) (hGraph x hx)
    have hEq : fderiv ℝ F (x,Z x) (0,(fderiv ℝ Z x - fderiv ℝ Z y) v) =
        (fderiv ℝ F (y,Z y) - fderiv ℝ F (x,Z x)) (v,fderiv ℝ Z y v) := by
      rw [sub_apply, sub_apply, hZero y hy v]
      have hp : (0,fderiv ℝ Z x v - fderiv ℝ Z y v) =
          (v,fderiv ℝ Z x v) - (v,fderiv ℝ Z y v) := by simp
      rw [hp, map_sub, hZero x hx v]
    calc
      _ ≤ C * ‖fderiv ℝ F (x,Z x) (0,(fderiv ℝ Z x - fderiv ℝ Z y) v)‖ := hLower x hx _
      _ ≤ C * ((B * (M * ‖x-y‖)) * (M * ‖v‖)) := by
        rw [hEq]
        apply mul_le_mul_of_nonneg_left _ hC
        exact ((fderiv ℝ F (y,Z y) - fderiv ℝ F (x,Z x)).le_opNorm _).trans
          (mul_le_mul (((norm_sub_rev (fderiv ℝ F (y,Z y)) (fderiv ℝ F (x,Z x))).trans_le hDf).trans
              (mul_le_mul_of_nonneg_left hDiff hB))
            hJet (norm_nonneg _) (by positivity))
      _ = (D : ℝ) * ‖x-y‖ * ‖v‖ := by change _ = (C * B * M^2) * ‖x-y‖ * ‖v‖; ring
  intro x hx
  exact norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hx) hD

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

open private forward_lower_residual_vertical
  from QG.Scalar.Geometry.ForwardRates.ForwardLowerGraph
open private norm_fderiv_sub_ball_of_second_bound
  from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixCompactCriterion

private theorem uniform_quantitativeImplicit
    {I E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (F : I → E × A → A) (hF : ∀ t, ContDiffOn ℝ n (F t) (ball 0 R))
    (hZero : ∀ t, F t 0 = 0)
    (hFirst : ∀ t, ‖fderiv ℝ (F t) 0‖ ≤ B)
    (hSecond : ∀ t z, z ∈ ball 0 R → ‖iteratedFDeriv ℝ 2 (F t) z‖ ≤ B)
    (T : I → A ≃L[ℝ] A)
    (hT : ∀ t, (T t).toContinuousLinearMap = fderiv ℝ (F t) 0 ∘L ContinuousLinearMap.inr ℝ E A)
    (hTBound : ∀ t, ‖(T t).symm.toContinuousLinearMap‖ ≤ C) :
    ∃ r > (0 : ℝ), ∃ ρ > (0 : ℝ), r ≤ ρ ∧ ρ < R ∧
      ∃ Z : I → E → A, UniformFrechetBounds 2 (ball 0 r) Z ∧
        (∀ t, Z t 0 = 0) ∧ (∀ t x, x ∈ ball 0 r → Z t x ∈ closedBall 0 ρ) ∧
        (∀ t x, x ∈ ball 0 r → ∀ u ∈ closedBall 0 ρ, F t (x,u) = 0 ↔ Z t x = u) ∧
        (∀ t, ContDiffOn ℝ n (Z t) (ball 0 r)) ∧
        (∀ t x, x ∈ ball 0 r → ∀ u : A, ‖u‖ ≤ (2*C) * ‖fderiv ℝ (F t) (x,Z t x) (0,u)‖) ∧
        ∃ L : ℝ≥0, ∀ t, LipschitzOnWith L (Z t) (ball 0 r) := by
  have hn₂ : (2 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hF₂ (t : I) := (hF t).of_le hn₂
  have hMod (t : I) (z : (E × A)) (hz : z ∈ ball 0 R) :
      ‖fderiv ℝ (F t) z - fderiv ℝ (F t) 0‖ ≤ B * ‖z‖ :=
    norm_fderiv_sub_ball_of_second_bound hR (hF₂ t) (hSecond t) z hz
  obtain ⟨ε,hε,ρ,hρ,hερ,hρR,L,hGraphs⟩ := phaseSix_quantitativeImplicit_lipschitz F n
    (by omega) hR hC hB hF hZero T hT hTBound hFirst hMod
  choose Z hZ₀ hSmooth hLip hBall hRoot using hGraphs
  let M : ℝ := max 1 (L : ℝ)
  let d := 2 * (1+C) * (1+B) * M
  have hM : 1 ≤ M := le_max_left _ _
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hd : 0 < d := by dsimp [d]; positivity
  let r := min ε (1 / d)
  have hr : 0 < r := lt_min hε (by positivity)
  have hrε : r ≤ ε := min_le_left _ _
  have hSub : ball (0 : E) r ⊆ ball 0 ε := ball_subset_ball hrε
  have hIn (t : I) (x : E) (hx : x ∈ ball 0 r) :
      (x,Z t x) ∈ ball (0 : (E × A)) R := by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨((mem_ball_zero_iff.mp (hSub hx)).trans_le hερ).trans hρR,
      (mem_closedBall_zero_iff.mp (hBall t x (hSub hx))).trans_lt hρR⟩
  have hGraphNorm (t : I) (x : E) (hx : x ∈ ball 0 r) : ‖(x,Z t x)‖ ≤ M * ‖x‖ := by
    apply max_le
    · exact le_mul_of_one_le_left (norm_nonneg _) hM
    · have h := (hLip t).dist_le_mul x (hSub hx) 0 (mem_ball_self hε)
      rw [hZ₀, dist_zero_right, dist_zero_right] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hSmall (t : I) (x : E) (hx : x ∈ ball 0 r) :
      C * (B * ‖(x,Z t x)‖) ≤ 1 / 2 := by
    have hx' : ‖x‖ ≤ 1 / d := (mem_ball_zero_iff.mp hx).le.trans (min_le_right _ _)
    calc
      _ ≤ (1+C) * ((1+B) * (M * ‖x‖)) := by
        gcongr
        · linarith
        · linarith
        · exact hGraphNorm t x hx
      _ = d * ‖x‖ / 2 := by dsimp only [d]; ring
      _ ≤ d * (1 / d) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx' hd.le) (by norm_num)
      _ = _ := by rw [mul_one_div_cancel hd.ne']
  have hLower (t : I) (x : E) (hx : x ∈ ball 0 r) (u : A) :
      ‖u‖ ≤ (2*C) * ‖fderiv ℝ (F t) (x,Z t x) (0,u)‖ := by
    let D₀ := fderiv ℝ (F t) 0
    let D := fderiv ℝ (F t) (x,Z t x)
    have hCenter : ‖u‖ ≤ C * ‖D₀ (0,u)‖ := by
      have h := (T t).symm.toContinuousLinearMap.le_opNorm (T t u)
      rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
      apply h.trans
      have he := DFunLike.congr_fun (hT t) u
      rw [ContinuousLinearEquiv.coe_coe] at he
      exact mul_le_mul (hTBound t) (le_of_eq (congrArg norm he)) (norm_nonneg _) hC
    have hPerturb : ‖(D₀-D) (0,u)‖ ≤ (B * ‖(x,Z t x)‖) * ‖u‖ := by
      have hh := (D₀-D).le_opNorm ((0 : E),u)
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg u)] at hh
      refine hh.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
      exact (norm_sub_rev D₀ D).trans_le (hMod t (x,Z t x) (hIn t x hx))
    have hSum : ‖D₀ (0,u)‖ ≤ ‖D (0,u)‖ + (B * ‖(x,Z t x)‖) * ‖u‖ := by
      have hh := norm_add_le (D (0,u)) ((D₀-D) (0,u))
      rw [← add_apply, add_sub_cancel] at hh
      exact hh.trans (add_le_add_right hPerturb ‖D (0,u)‖)
    have hh : ‖u‖ ≤ C * ‖D (0,u)‖ + (1/2) * ‖u‖ := by
      apply hCenter.trans
      refine (mul_le_mul_of_nonneg_left hSum hC).trans ?_
      rw [mul_add, ← mul_assoc]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (hSmall t x hx) (norm_nonneg u)) _
    linarith only [hh]
  have hZRoot (t : I) (x : E) (hx : x ∈ ball 0 r) : F t (x,Z t x) = 0 :=
    (hRoot t x (hSub hx) (Z t x) (hBall t x (hSub hx))).mpr rfl
  have hHess (t : I) (x : E) (hx : x ∈ ball 0 r) :
      ‖fderiv ℝ (fderiv ℝ (Z t)) x‖ ≤ 2*C * B * M^2 :=
    implicit_graph_fderiv_lipschitz hB (by positivity) (hF₂ t) (hSecond t)
      (((hSmooth t).of_le hn₂).mono hSub) ((hLip t).mono hSub) (hIn t) (hZRoot t) (hLower t) x hx
  refine ⟨r,hr,ρ,hρ,hrε.trans hερ,hρR,Z,?_,hZ₀,
    fun t x hx => hBall t x (hSub hx),fun t x hx => hRoot t x (hSub hx),
    fun t => (hSmooth t).mono hSub, hLower, L, fun t => (hLip t).mono hSub⟩
  refine ⟨fun t => ((hSmooth t).of_le hn₂).mono hSub,ρ + M + 2*C * B * M^2,by positivity,?_⟩
  intro t x hx j hj
  rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx]
  have hVal := mem_closedBall_zero_iff.mp (hBall t x (hSub hx))
  have hDer : ‖fderiv ℝ (Z t) x‖ ≤ M :=
    (norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds (hSub hx)) (hLip t)).trans
      (le_max_right _ _)
  interval_cases j
  · rw [norm_iteratedFDeriv_zero]
    linarith [show 0 ≤ 2*C * B * M^2 by positivity]
  · rw [norm_iteratedFDeriv_one]
    linarith [show 0 ≤ 2*C * B * M^2 by positivity]
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    linarith [hHess t x hx]


set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 4)

open private dense_includeCompactWeak from QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse

@[reducible] private local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)
@[reducible] private local instance : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

/-- The exact order-four stationary graph and its first two parameter
derivatives are uniformly bounded on an open ball for compact dates.
The graph returns the strong equation and uniqueness in its original
auxiliary ball. The residual retains the physical compact-test pairing. -/
theorem radial_forward_orderFour_stationary_graph_uniform
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ R > (0 : ℝ), ∃ r > (0 : ℝ), ∃ ρ > (0 : ℝ), r ≤ ρ ∧ ρ < R ∧
      ∃ (F : K → StrongPhaseFourParameter → StrongAux) (Z : K → Phase → StrongAux),
        (∀ t : K, ForwardLowerResidualOn 1 (A.y t) (A.a t) 2 R (F t)) ∧
        UniformFrechetBounds 2 (ball 0 r) Z ∧
        (∀ t : K, Z t 0 = 0) ∧
        (∀ t : K, ∀ x ∈ ball (0 : Phase) r, Z t x ∈ closedBall 0 ρ) ∧
        (∀ (t : K) x, x ∈ ball (0 : Phase) r → ∀ u ∈ closedBall 0 ρ,
          F t (x,u) = 0 ↔ Z t x = u) ∧
        (∀ (t : K) x, x ∈ ball (0 : Phase) r → ∀ u ∈ closedBall 0 ρ,
          ∀ Y, SmoothEnergy Y → coordinates 4 (A.y t) + x = coordinates 4 Y →
            (Z t x = u ↔ ∀ v : TestAux, compactAux v →
              weakVariation units Y (phaseFourAuxiliary (A.a t) (x,u)) (testAux v) = 0)) := by
  obtain ⟨R,hR,F,hF,hPhys⟩ := continuationCentre_phaseFourUniformResidual_on_compact A hK 2
  obtain ⟨B,hB,h⟩ := hF.bounds
  have hFirst (t : K) : ‖fderiv ℝ (F t) 0‖ ≤ B := by
    have H := h t 0 (mem_ball_self hR) 1 (by decide)
    rwa [iteratedFDerivWithin_of_isOpen _ isOpen_ball (mem_ball_self hR),norm_iteratedFDeriv_one] at H
  have hSecond (t : K) (z : StrongPhaseFourParameter) (hz : z ∈ ball 0 R) :
      ‖iteratedFDeriv ℝ 2 (F t) z‖ ≤ B := by
    have H := h t z hz 2 le_rfl
    rwa [iteratedFDerivWithin_of_isOpen _ isOpen_ball hz] at H
  obtain ⟨C,hC,hInv⟩ := radial_forward_lower_hessian_inverse_on_compact A hK
    (show 1+1+2 ≤ 6 by decide)
  have hEquiv (t : K) : ∃ T : StrongAux ≃L[ℝ] StrongAux,
      T.toContinuousLinearMap = fderiv ℝ (F t) 0 ∘L ContinuousLinearMap.inr ℝ Phase StrongAux ∧
      ‖T.symm.toContinuousLinearMap‖ ≤ C := by
    obtain ⟨T,hT,hTBound⟩ := hInv t t.2
    refine ⟨T, ?_, hTBound⟩
    ext u : 1
    apply forwardStrongForget_injective
    exact (hT u).trans (forward_lower_residual_vertical A t 1 (by decide) hR (F t) (hPhys t) u).symm
  choose T hT hTBound using hEquiv
  obtain ⟨r,hr,ρ,hρ,hrρ,hρR,Z,hZ,hZero,hBall,hRoot,_,_,_⟩ := uniform_quantitativeImplicit
    (by decide : 2 ≤ 2) hR hB hC F hF.smooth (fun t => (hPhys t).2.1) hFirst hSecond T hT hTBound
  refine ⟨R,hR,r,hr,ρ,hρ,hrρ,hρR,F,Z,hPhys,hZ,hZero,hBall,hRoot,?_⟩
  intro t x hx u hu Y hY hYeq
  have hxu : (x,u) ∈ ball (0 : StrongPhaseFourParameter) R := by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨((mem_ball_zero_iff.mp hx).trans_le hrρ).trans hρR,
      (mem_closedBall_zero_iff.mp hu).trans_lt hρR⟩
  have hPair (v : TestAux) (hv : compactAux v) :
      ⟪forwardStrongForget (F t (x,u)),includeWeakAux v⟫_ℝ =
        weakVariation units Y (phaseFourAuxiliary (A.a t) (x,u)) (testAux v) := by
    simpa only [phaseFourAuxiliary_eq_forward] using (hPhys t).2.2 (x,u) hxu Y hY hYeq v hv
  rw [← hRoot t x hx u hu]
  refine ⟨fun hz v hv => ?_,fun hz => ?_⟩
  · rw [← hPair v hv, hz, map_zero (forwardStrongForget (m := 4)), inner_zero_left]
  · apply forwardStrongForget_injective
    rw [map_zero (forwardStrongForget (m := 4))]
    apply ext_inner_right ℝ
    intro w
    refine dense_includeCompactWeak.induction_on w
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
    intro w
    change ⟪forwardStrongForget (F t (x,u)),includeWeakAux w.val⟫_ℝ = ⟪0,includeWeakAux w.val⟫_ℝ
    rw [inner_zero_left, hPair w.val w.property]
    exact hz w.val w.property

end QG.Scalar.Geometry.Dirichlet
