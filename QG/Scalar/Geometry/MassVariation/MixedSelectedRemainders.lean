import QG.Scalar.Geometry.MassVariation.MixedSelectedActionJets
import QG.Scalar.Geometry.MassVariation.MixedSelectedCalibration
import QG.Scalar.Geometry.MassVariation.SignedTaylor

/-! The quadratic load remainder and cubic covariance remainder on the
original signed packets and the literal selected calibration branch. -/

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.Calibration QG.Geometry

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- The exact selected mass on a compact collection of entrance dates
has one Taylor price for all smooth amplitude directions. Each original
signed packet uses its own chart length (r / \mathrm{covarianceScale}(v)).
The cubic estimate uses the integral Hessian of its original density. -/
theorem continuation_selected_mixed_packet_remainders
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ r > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ a ∈ K,
      ∃ M : Branch (A.y a) (A.a a), M.lift = A.solve a ∧
        ∀ v, Amplitude v → SmoothEnergy (toEnergy units v) →
          let f := M.energy ∘ packet (A.y a) v
          let H := ∫ x, deriv (deriv (massRayDensity (A.y a) (A.solve a) v · x)) 0
          M.hessian v = H ∧
          ∀ s : ℝ, |s| < r / covarianceScale v →
            |f s - (f 0+s*deriv f 0)| ≤ C*(covarianceScale v*|s|)^2 ∧
            |f s - (f 0+s*deriv f 0+s^2*H/2)| ≤ C*(covarianceScale v*|s|)^3/2 := by
  obtain ⟨r,hr,hRays⟩ := continuation_selected_mixed_action_uniformJets A hK
  obtain ⟨C,hC,hBounds⟩ := hRays.bounds
  obtain ⟨_,_,_,hBranches⟩ := continuation_selected_mixed_calibration A hK
  refine ⟨r,hr,C,hC,fun a ha => ?_⟩
  obtain ⟨M,hM,hHess⟩ := (hBranches a ha).2
  refine ⟨M,hM,fun v hv hw => ⟨hHess v hv hw,?_⟩⟩
  intro s hs
  let i : K × MixedUnitDirection :=
    (⟨a,ha⟩,⟨toEnergy units (normalizedCovariance v),normalizedCovariance_smooth hw,
      normalizedCovariance_xNorm hw⟩)
  let G (u : ℝ) :=
    let Y := A.y a + u • i.2.val
    Energy.action units Y 0 (A.solve a Y)
  let c := covarianceScale v
  let f := M.energy ∘ packet (A.y a) v
  have hc : 0 < c := covarianceScale_pos v
  have hG : ContDiffOn ℝ 3 G (ball 0 r) := hRays.smooth i
  have hGPrice (u : ℝ) (hu : u ∈ ball (0 : ℝ) r) (k : ℕ) (hk : k = 2 ∨ k = 3) :
      ‖iteratedDeriv k G u‖ ≤ C := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedFDerivWithin_of_isOpen _ isOpen_ball hu]
    exact hBounds i u hu k (by omega)
  have hf : (fun u => G (c*u)) = f := by
    funext u
    change Energy.action units (packet (A.y a) (normalizedCovariance v) (c*u)) 0
      (A.solve a (packet (A.y a) (normalizedCovariance v) (c*u))) = f u
    rw [packet_normalizedCovariance]
    simp only [f, Function.comp_apply, Branch.energy, hM]
  have h₀ : c*0 ∈ ball (0 : ℝ) r := by simpa only [mul_zero] using mem_ball_self hr
  have hFirst : deriv f 0 = c*deriv G 0 := by
    have h := iteratedDeriv_comp_scale_on_open isOpen_ball
      (hG.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)) h₀
    rwa [hf,iteratedDeriv_one,iteratedDeriv_one,pow_one,mul_zero] at h
  have hSecond : M.hessian v = c^2*iteratedDeriv 2 G 0 := by
    have h := iteratedDeriv_comp_scale_on_open isOpen_ball
      (hG.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)) h₀
    rw [hf,mul_zero] at h
    exact h
  have hSmall : c*s ∈ ball (0 : ℝ) r := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hc,mul_comm]
    exact (lt_div_iff₀ hc).mp hs
  obtain ⟨hLinear,hQuadratic⟩ := signedTaylor_remainders hG hGPrice hSmall
  rw [abs_mul,abs_of_pos hc] at hLinear hQuadratic
  have hAtS : G (c*s) = f s := congrFun hf s
  have hAt0 : G 0 = f 0 := by simpa only [mul_zero] using congrFun hf 0
  rw [hAtS,hAt0,show c*s*deriv G 0 = s*deriv f 0 by rw [hFirst]; ring] at hLinear hQuadratic
  rw [show (c*s)^2*iteratedDeriv 2 G 0 =
    s^2*∫ x, deriv (deriv (massRayDensity (A.y a) (A.solve a) v · x)) 0 by
      rw [← hHess v hv hw, hSecond]
      ring] at hQuadratic
  exact ⟨hLinear,hQuadratic⟩

/-- At a fixed stage, a uniformly bounded load direction and its
given base slope give the receiver's classical subtraction uniformly
on the compact date set. The amplitude is the entire loaded direction,
including any signed calibration multiplier. The test can use any
subset of the compact dates, including the nonblank entrances. -/
theorem continuation_selected_loaded_packetSlope_eventually
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    (M : ∀ a : K, Branch (A.y a) (A.a a)) (v : K → Amp) (slope : K → ℝ) {S : Set K}
    (hSelected : ∀ a ∈ S, (M a).lift = A.solve a)
    (hRegular : ∀ a ∈ S, Amplitude (v a) ∧ SmoothEnergy (toEnergy units (v a)))
    {L : ℝ} (hScale : ∀ a ∈ S, covarianceScale (v a) ≤ L)
    (hBase : ∀ a ∈ S, deriv ((M a).energy ∘ packet (A.y a) (v a)) 0 = slope a) :
    ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ a ∈ S,
      |R^2 * ((M a).energy (packet (A.y a) (v a) (R⁻¹^2)) - (M a).energy (A.y a)) -
        slope a| ≤ ε := by
  obtain ⟨r,hr,C,hC,hRemainder⟩ := continuation_selected_mixed_packet_remainders A hK
  have hSmall : Tendsto (fun R : ℝ => R⁻¹^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have hRadius := hSmall.const_mul L
  have hPrice := hSmall.const_mul (C*L^2)
  rw [mul_zero] at hRadius hPrice
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), hRadius.eventually (gt_mem_nhds hr),
    hPrice.eventually (eventually_le_nhds hε)] with R hR hRange hErr
  intro a ha
  let u := R⁻¹^2
  let c := covarianceScale (v a)
  let f := (M a).energy ∘ packet (A.y a) (v a)
  have hu : 0 ≤ u := sq_nonneg _
  have hc : 0 < c := covarianceScale_pos _
  have hNear : |u| < r/c := by
    rw [abs_of_nonneg hu,lt_div_iff₀ hc]
    exact (mul_le_mul_of_nonneg_left (hScale a ha) hu).trans_lt (by simpa only [mul_comm] using hRange)
  obtain ⟨M',hM',hTaylor⟩ := hRemainder a a.2
  have hEq : M'.energy ∘ packet (A.y a) (v a) = f := by
    funext s
    simp only [f, Function.comp_apply, Branch.energy, hM', hSelected a ha]
  have hq := ((hTaylor (v a) (hRegular a ha).1 (hRegular a ha).2).2 u hNear).1
  rw [hEq, hBase a ha, abs_of_nonneg hu] at hq
  have hInv : R^2*u = 1 := by
    dsimp only [u]
    rw [← mul_pow,mul_inv_cancel₀ hR.ne',one_pow]
  have hAlgebra : R^2 * (f u - (f 0+u*slope a)) = R^2*(f u-f 0)-slope a := by
    rw [show R^2 * (f u - (f 0+u*slope a)) =
      R^2*(f u-f 0)-(R^2*u)*slope a by ring, hInv, one_mul]
  have hF₀ : f 0 = (M a).energy (A.y a) := by simp [f,packet]
  rw [← hF₀]
  change |R^2*(f u-f 0)-slope a| ≤ ε
  rw [← hAlgebra,abs_mul,abs_of_nonneg (sq_nonneg R)]
  calc
    _ ≤ R^2 * (C*(c*u)^2) := mul_le_mul_of_nonneg_left hq (sq_nonneg R)
    _ = C*c^2*u := by calc
      _ = C*c^2*(R^2*u)*u := by ring
      _ = _ := by rw [hInv,mul_one]
    _ ≤ C*L^2*u := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le (hScale a ha) 2) hC) hu
    _ ≤ ε := hErr

/-- The covariance contraction retains the original signed weights and
uses the scaled radius for each of its finite directions. -/
theorem continuation_selected_mixed_covariance_remainder
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {prior : ScalarModel.BH.Composite.Prior} (D : ∀ a n, Difference prior n (A.tangent a prior.date)) :
    ∃ r > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ a ∈ K,
      ∃ M : Branch (A.y a) (A.a a), M.lift = A.solve a ∧
        ∀ n (s : ℝ), (∀ i, |s| < r / covarianceScale ((D a n).dir i)) →
          |(D a n).contract (fun v =>
            let f := M.energy ∘ packet (A.y a) v
            f s - (f 0+s*deriv f 0+s^2*M.hessian v/2))| ≤
            ∑ i, |(D a n).weight i| * (C*(covarianceScale ((D a n).dir i)*|s|)^3/2) := by
  obtain ⟨r,hr,C,hC,hRemainder⟩ := continuation_selected_mixed_packet_remainders A hK
  refine ⟨r,hr,C,hC,fun a ha => ?_⟩
  obtain ⟨M,hM,hTaylor⟩ := hRemainder a ha
  refine ⟨M,hM,fun n s hs => ?_⟩
  unfold Difference.contract
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hH,hBound⟩ := hTaylor ((D a n).dir i) ((D a n).regular i).1 ((D a n).regular i).2
  rw [abs_mul]
  dsimp only
  rw [hH]
  exact mul_le_mul_of_nonneg_left (hBound s (hs i)).2 (abs_nonneg _)

end QG.Scalar.Geometry.Dirichlet
