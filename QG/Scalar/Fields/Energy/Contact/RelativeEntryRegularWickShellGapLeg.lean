import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapScalar
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Prod

/-! Lower leg ramps with independent momentum and shell radius. -/

noncomputable section

open Filter Set Metric
open scoped Topology ContDiff

namespace QG.Scalar.Fields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lower leg cutoff at a positive shell radius. The two arguments are
kept independent, so the derivatives include derivatives in the radius. -/
def relativeEntry_wickShellLegProfile (R : WickShellRamp) (x : E × ℝ) : ℝ :=
  R.μ (‖x.1‖ / x.2)

theorem relativeEntry_wickShell_legProfile_smooth (R : WickShellRamp) (x : E × ℝ)
    (hx : 0 < x.2) :
    ContDiffAt ℝ ∞ (relativeEntry_wickShellLegProfile R) x := by
  by_cases h0 : x.1 = 0
  · have hGap : ‖x.1‖ < x.2 := by simpa [h0]
    have hOpen : IsOpen {p : E × ℝ | ‖p.1‖ < p.2} :=
      isOpen_lt continuous_fst.norm continuous_snd
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hOpen.mem_nhds hGap] with p hp
    have hPos : 0 < p.2 := (norm_nonneg p.1).trans_lt hp
    exact R.zero _ ((div_le_iff₀ hPos).mpr (by simpa using (show ‖p.1‖ < p.2 from hp).le))
  · unfold relativeEntry_wickShellLegProfile
    exact R.smooth.contDiffAt.comp x ((contDiffAt_fst.norm ℝ h0).div contDiffAt_snd hx.ne')

/-- Uniform bounds in both variables on a fixed positive radius band.
The active part is compact in momentum, and the complement is a
constant plateau. -/
theorem relativeEntry_wickShell_legProfile_bounds [FiniteDimensional ℝ E]
    (R : WickShellRamp) {a b : ℝ} (ha : 0 < a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ N, ∀ (x : E × ℝ), x.2 ∈ Icc a b →
      ‖iteratedFDeriv ℝ m (relativeEntry_wickShellLegProfile R) x‖ ≤ C := by
  let K : Set (E × ℝ) := closedBall (0 : E) (2*b) ×ˢ Icc a b
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hCont (m : ℕ) : ContinuousOn
      (iteratedFDeriv ℝ m (relativeEntry_wickShellLegProfile R)) K := by
    intro x hx
    have h := relativeEntry_wickShell_legProfile_smooth R x (ha.trans_le hx.2.1)
    exact (h.continuousAt_iteratedFDeriv (k := m) (by simp)).continuousWithinAt
  choose C hC using fun m => hK.exists_bound_of_continuousOn (hCont m)
  refine ⟨(∑ i ∈ Finset.range (N+1), (|C i| + 1)), by positivity, ?_⟩
  intro m hm x hx
  have hSum : |C m|+1 ≤ ∑ i ∈ Finset.range (N+1), (|C i|+1) :=
    Finset.single_le_sum (f := fun i : ℕ => |C i|+1) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (by omega))
  refine le_trans ?_ hSum
  by_cases hx' : ‖x.1‖ ≤ 2*b
  · exact (hC m x ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hx', hx⟩).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  · have hp : 0 < x.2 := ha.trans_le hx.1
    have hHigh : 2*x.2 < ‖x.1‖ := (mul_le_mul_of_nonneg_left hx.2 (by norm_num)).trans_lt
      (lt_of_not_ge hx')
    have hOpen : IsOpen {p : E × ℝ | 0 < p.2 ∧ 2*p.2 < ‖p.1‖} :=
      (isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_const.mul continuous_snd) continuous_fst.norm)
    have hEq : relativeEntry_wickShellLegProfile R =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hOpen.mem_nhds (show x ∈ {p : E × ℝ | 0 < p.2 ∧ 2*p.2 < ‖p.1‖}
        from ⟨hp,hHigh⟩)] with p hp'
      exact R.one _ ((le_div_iff₀ hp'.1).mpr hp'.2.le)
    rw [(hEq.iteratedFDeriv ℝ m).eq_of_nhds]
    have hOne : ‖iteratedFDeriv ℝ m (fun _ : E × ℝ => (1 : ℝ)) x‖ ≤ 1 := by
      cases m with
      | zero => rw [norm_iteratedFDeriv_zero, norm_one]
      | succ m => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; norm_num
    exact hOne.trans (le_add_of_nonneg_left (abs_nonneg _))

private def wickShell_legScaleCLM (ℓ : ℝ) : (E × ℝ) →L[ℝ] (E × ℝ) :=
  (ℓ • ContinuousLinearMap.fst ℝ E ℝ).prod (ContinuousLinearMap.snd ℝ E ℝ)

private theorem wickShell_legScaleCLM_norm {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    ‖(wickShell_legScaleCLM ℓ : (E × ℝ) →L[ℝ] (E × ℝ))‖ ≤ ℓ := by
  rw [wickShell_legScaleCLM, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  apply max_le
  · rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ ℓ)]
    exact mul_le_of_le_one_right (by linarith) (ContinuousLinearMap.norm_fst_le _ _ _)
  · exact (ContinuousLinearMap.norm_snd_le _ _ _).trans hℓ

/-- A lower leg ramp at scale `ℓ`, with the physical radius left as its
second argument. This estimates all mixed derivatives in momentum and
radius, including the flat region at zero momentum. -/
theorem relativeEntry_wickShell_scaledLeg_bounds [FiniteDimensional ℝ E]
    (R : WickShellRamp) {a b : ℝ} (ha : 0 < a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ℓ : ℝ}, 1 ≤ ℓ → ∀ m ≤ N, ∀ (x : E × ℝ),
      x.2 ∈ Icc a b →
      ‖iteratedFDeriv ℝ m (fun p : E × ℝ => R.μ (ℓ * ‖p.1‖ / p.2)) x‖ ≤ C * ℓ^m := by
  obtain ⟨C, hC, hBound⟩ := relativeEntry_wickShell_legProfile_bounds (E := E) R (b := b) ha N
  refine ⟨C, hC, ?_⟩
  intro ℓ hℓ m hm x hx
  let s : Set (E × ℝ) := {p | 0 < p.2}
  let L : (E × ℝ) →L[ℝ] (E × ℝ) := wickShell_legScaleCLM ℓ
  have hs : IsOpen s := isOpen_lt continuous_const continuous_snd
  have hx₀ : x ∈ s := ha.trans_le hx.1
  have hLx : L x ∈ s := hx₀
  have hPre : L ⁻¹' s = s := rfl
  have hSmooth : ContDiffOn ℝ ∞ (relativeEntry_wickShellLegProfile R : E × ℝ → ℝ) s :=
    fun p hp => (relativeEntry_wickShell_legProfile_smooth R p hp).contDiffWithinAt
  have hEq : (fun p : E × ℝ => R.μ (ℓ * ‖p.1‖ / p.2)) =
      relativeEntry_wickShellLegProfile R ∘ L := by
    funext p
    change _ = R.μ (‖ℓ • p.1‖ / p.2)
    rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ ℓ)]
  rw [hEq]
  have hComp := L.iteratedFDerivWithin_comp_right hSmooth hs.uniqueDiffOn
    (by rw [hPre]; exact hs.uniqueDiffOn) (show x ∈ L ⁻¹' s from hx₀)
    (show (m : ℕ∞ω) ≤ ∞ by simp)
  rw [hPre, iteratedFDerivWithin_of_isOpen m hs hx₀,
    iteratedFDerivWithin_of_isOpen m hs hLx] at hComp
  rw [hComp]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_fin]
  exact mul_le_mul (hBound m hm (L x) hx) (pow_le_pow_left₀ (norm_nonneg _)
    (wickShell_legScaleCLM_norm hℓ) m) (by positivity) hC

end QG.Scalar.Fields
