import QG.Scalar.Geometry.ForwardRates.ForwardLowerUniformInverse
import QG.Scalar.Geometry.Radial.Evolution.RadialForwardWeakChart
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixCompactCriterion

/-! The quantitative lower graph criterion for the actual stationary action. -/

noncomputable section
open Filter Set Metric ContinuousLinearMap MeasureTheory
open scoped ContDiff NNReal InnerProductSpace Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

open private dense_includeCompactWeak includeCompactWeak testSlot_value
  from QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse
open private dense_lowerStrongCompactSlots from QG.Scalar.Geometry.Radial.Evolution.RadialForwardWeakChart
open private norm_fderiv_sub_ball_of_second_bound
  from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixCompactCriterion

@[reducible] private local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)
@[reducible] private local instance : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

local notation "Slots[" s "]" => (AuxiliarySlot → ScalarCompletion (s+1+2))

/-- Read the actual spatial fields of the lower Dirichlet slots. -/
def forwardAuxiliary (s : ℕ) (a : Aux) (u : Slots[s]) : Aux :=
  a + (((dirichletValue (s+1) (u (false,none)) : Function3),
    fun i => (dirichletValue (s+1) (u (false,some i)) : Function3)),
    (dirichletValue (s+1) (u (true,none)) : Function3),
    fun i => (dirichletValue (s+1) (u (true,some i)) : Function3))

private theorem forwardAuxiliary_test (s : ℕ) (a : Aux) (v : TestAux) (r : ℝ) :
    forwardAuxiliary s a (r • (fun q => includeScalar (s+1+2) (testSlot q v))) =
      a + r • testAux v := by
  suffices h : ∀ q : AuxiliarySlot,
      auxiliarySlot (forwardAuxiliary s a (r • (fun q => includeScalar (s+1+2) (testSlot q v)))) q =
        auxiliarySlot (a + r • testAux v) q by
    exact Prod.ext (Prod.ext (h (false,none)) (funext fun i => h (false,some i)))
      (Prod.ext (h (true,none)) (funext fun i => h (true,some i)))
  intro q
  have he : auxiliarySlot (forwardAuxiliary s a (r • (fun q => includeScalar (s+1+2) (testSlot q v)))) q =
      auxiliarySlot a q + (dirichletValue (s+1) (r • includeScalar (s+1+2) (testSlot q v)) : Function3) := by
    rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl
  rw [he, map_smul]
  funext x
  simp only [Pi.add_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul, dirichletValue_test,
    testSlot_value]
  rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl

/-- The required lower residual has the original compact weak pairings
on a ball of independent free and auxiliary increments. -/
def ForwardLowerResidualOn (s : ℕ) (y : Amp) (a : Aux) (n : ℕ) (R : ℝ)
    (F : Phase × Slots[s] → Slots[s]) : Prop :=
  ContDiffOn ℝ n F (ball 0 R) ∧ F 0 = 0 ∧
    ∀ z ∈ ball 0 R, ∀ Y, SmoothEnergy Y → coordinates (s+1+2) y + z.1 = coordinates (s+1+2) Y →
      ∀ v : TestAux, compactAux v →
        ⟪forwardStrongForget (F z), includeWeakAux v⟫_ℝ =
          weakVariation units Y (forwardAuxiliary s a z.2) (testAux v)

private theorem forward_lower_residual_vertical
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (s : ℕ) {n : ℕ} (hn : n ≠ 0)
    {R : ℝ} (hR : 0 < R) (F : Phase × Slots[s] → Slots[s])
    (hF : ForwardLowerResidualOn s (A.y t) (A.a t) n R F) :
    ∀ u : Slots[s],
      forwardStrongForget ((fderiv ℝ F 0 ∘L ContinuousLinearMap.inr ℝ Phase (Slots[s])) u) =
        weakHessianOperator (continuationCentreHessianCoefficients A t) (forwardStrongForget u) := by
  obtain ⟨_,hy,_,_,_,ha,_⟩ := A.lift t
  let T := (forwardStrongForget.comp (fderiv ℝ F 0)).comp (ContinuousLinearMap.inr ℝ Phase (Slots[s]))
  let S := (weakHessianOperator (continuationCentreHessianCoefficients A t)).comp (forwardStrongForget (m := s+1+2))
  intro u
  change T u = S u
  refine (dense_lowerStrongCompactSlots s).induction_on u (isClosed_eq T.continuous S.continuous) ?_
  intro v
  apply ext_inner_right ℝ
  intro w
  refine dense_includeCompactWeak.induction_on w
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro w
  let d := fun q => includeScalar (s+1+2) (testSlot q v.val)
  let w₀ := includeWeakAux w.val
  change ⟪T d,w₀⟫_ℝ = ⟪S d,w₀⟫_ℝ
  let L : Slots[s] →L[ℝ] ℝ := (innerSL ℝ w₀).comp forwardStrongForget
  let line (r : ℝ) : Phase × Slots[s] := (0,r • d)
  have hline : HasDerivAt line (0,d) 0 := by
    simpa only [line, one_smul] using
      (hasDerivAt_const (0 : ℝ) (0 : Phase)).prodMk ((hasDerivAt_id' (0 : ℝ)).smul_const d)
  have hline₀ : line 0 = 0 := by simp [line]
  have hD := ((hF.1.contDiffAt (ball_mem_nhds 0 hR)).differentiableAt
    (by exact_mod_cast hn)).hasFDerivAt
  have hDLine := hD.comp_hasDerivAt_of_eq 0 hline hline₀.symm
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 hDLine
  change HasDerivAt (fun r => ⟪w₀,forwardStrongForget (F (line r))⟫_ℝ) ⟪w₀,T d⟫_ℝ 0 at hd
  simp_rw [← real_inner_comm w₀] at hd
  have hd' := weakVariation_hasDerivAt_auxiliary (Energy.regularPoint_of_stationary ha hy) hy
    (fun f hf => (ha.regular f hf).1 2) (fun f hf => (v.property f hf).2 2) w.property
  have hp : (fun r => ⟪forwardStrongForget (F (line r)),w₀⟫_ℝ) =ᶠ[𝓝 0]
      (fun r => weakVariation units (A.y t) (A.a t + r • testAux v.val) (testAux w.val)) := by
    have hball : ball (0 : Phase × Slots[s]) R ∈ 𝓝 (line 0) := by rw [hline₀]; exact ball_mem_nhds 0 hR
    filter_upwards [hline.continuousAt.eventually hball] with r hr
    have h := hF.2.2 (line r) hr (A.y t) hy (add_zero _) w.val w.property
    rw [forwardAuxiliary_test s (A.a t) v.val r] at h
    exact h
  have hn' := (hd.congr_of_eventuallyEq hp.symm).unique hd'
  have hforget : forwardStrongForget d = includeWeakAux v.val := by
    apply PiLp.ext
    intro i
    exact dirichletForget_test (Nat.zero_le _) _
  have hKernel := weakHessianOperator_apply_compact (continuationCentreHessianCoefficients A t)
    v.val w.val v.property w.property
  have he : (∫ x, auxiliaryKernelDensity (continuationCentreHessianCoefficients A t).kernel
      (testAux v.val) (testAux w.val) x) =
      ∫ x, auxiliaryKernelDensity (canonicalHessianKernel units (A.y t) (A.a t))
        (testAux v.val) (testAux w.val) x := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (continuationCentreHessianCoefficients_ae A t i)]
      with x hx
    simp only [auxiliaryKernelDensity, hx]
  change ⟪T d,w₀⟫_ℝ = ⟪weakHessianOperator (continuationCentreHessianCoefficients A t)
    (forwardStrongForget d),includeWeakAux w.val⟫_ℝ
  rw [hforget,hKernel,he]
  exact hn'

/-- An exact lower residual with common derivative bounds gives one
compact-date smooth Lipschitz graph at the chosen order through six.
The roots solve the physical weak equation on all compact tests. -/
theorem radial_forward_lower_graph_of_residual
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    (s n : ℕ) (hs : s+1+2 ≤ 6) {R : ℝ} (hR : 0 < R)
    (F : K → Phase × Slots[s] → Slots[s])
    (hF : ∀ t : K, ForwardLowerResidualOn s (A.y t) (A.a t) (max n 2) R (F t))
    {B : ℝ} (hB : 0 ≤ B)
    (hFirst : ∀ t, ‖fderiv ℝ (F t) 0‖ ≤ B)
    (hSecond : ∀ t z, z ∈ ball 0 R → ‖iteratedFDeriv ℝ 2 (F t) z‖ ≤ B) :
    ∃ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ε ≤ ρ ∧ ρ < R ∧
      ∃ L : ℝ≥0, ∀ t : K, ∃ Z : Phase → Slots[s], Z 0 = 0 ∧
        ContDiffOn ℝ n Z (ball 0 ε) ∧ LipschitzOnWith L Z (ball 0 ε) ∧
        (∀ x ∈ ball (0 : Phase) ε, Z x ∈ closedBall (0 : Slots[s]) ρ) ∧
        ∀ x ∈ ball (0 : Phase) ε, ∀ u ∈ closedBall (0 : Slots[s]) ρ,
          ∀ Y, SmoothEnergy Y → coordinates (s+1+2) (A.y t) + x = coordinates (s+1+2) Y →
            (Z x = u ↔ ∀ v : TestAux, compactAux v →
              weakVariation units Y (forwardAuxiliary s (A.a t) u) (testAux v) = 0) := by
  have hn : max n 2 ≠ 0 := by omega
  obtain ⟨C,hC,hInv⟩ := radial_forward_lower_hessian_inverse_on_compact A hK hs
  have hT (t : K) : ∃ T : Slots[s] ≃L[ℝ] Slots[s],
      T.toContinuousLinearMap = fderiv ℝ (F t) 0 ∘L ContinuousLinearMap.inr ℝ Phase (Slots[s]) ∧
      ‖T.symm.toContinuousLinearMap‖ ≤ C := by
    obtain ⟨T,hT,hBound⟩ := hInv t t.2
    refine ⟨T, ?_, hBound⟩
    ext u : 1
    apply forwardStrongForget_injective
    exact (hT u).trans (forward_lower_residual_vertical A t s hn hR (F t) (hF t) u).symm
  choose T hT hInv using hT
  have hMod (t : K) (z : Phase × Slots[s]) (hz : z ∈ ball 0 R) :
      ‖fderiv ℝ (F t) z - fderiv ℝ (F t) 0‖ ≤ B * ‖z‖ :=
    norm_fderiv_sub_ball_of_second_bound hR ((hF t).1.of_le (by exact_mod_cast le_max_right n 2))
      (hSecond t) z hz
  obtain ⟨ε,hε,ρ,hρ,hερ,hρR,L,h⟩ := phaseSix_quantitativeImplicit_lipschitz F (max n 2)
    hn hR hC hB (fun t => (hF t).1) (fun t => (hF t).2.1) T hT hInv hFirst hMod
  refine ⟨ε,hε,ρ,hρ,hερ,hρR,L,fun t => ?_⟩
  obtain ⟨Z,hZ₀,hZ,hLip,hBall,hRoot⟩ := h t
  refine ⟨Z,hZ₀,hZ.of_le (by exact_mod_cast le_max_left n 2),hLip,hBall,fun x hx u hu Y hY he => ?_⟩
  have hxu : (x,u) ∈ ball (0 : Phase × Slots[s]) R := by
    rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    rw [mem_ball,dist_zero_right] at hx
    rw [mem_closedBall,dist_zero_right] at hu
    exact ⟨hx.trans_le (hερ.trans hρR.le),hu.trans_lt hρR⟩
  rw [← hRoot x hx u hu]
  refine ⟨fun hz v hv => ?_, fun hz => ?_⟩
  · rw [← (hF t).2.2 (x,u) hxu Y hY he v hv, hz, map_zero (forwardStrongForget (m := s+1+2)), inner_zero_left]
  · apply forwardStrongForget_injective
    rw [map_zero (forwardStrongForget (m := s+1+2))]
    apply ext_inner_right ℝ
    intro w
    refine dense_includeCompactWeak.induction_on w
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
    intro w
    change ⟪forwardStrongForget (F t (x,u)), includeWeakAux w.val⟫_ℝ = ⟪0, includeWeakAux w.val⟫_ℝ
    rw [inner_zero_left, (hF t).2.2 (x,u) hxu Y hY he w.val w.property]
    exact hz w.val w.property

end QG.Scalar.Geometry.Dirichlet
