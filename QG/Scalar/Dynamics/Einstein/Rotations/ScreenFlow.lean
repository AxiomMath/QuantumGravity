import QG.Scalar.Dynamics.Radiation.SoftModes.BroadTangentEndpoint
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTangentDensity
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointEvolution

/-! Strong identity convergence and Weyl covariance of the joint flow on the screen. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Radiation QG.Spectral
open QG.Scalar.Geometry (amplitudeSpace amplitudePoint)

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- The joint evolution has a symplectic screen implementer with uniformly
bounded inverses converging strongly to the identity. -/
def ScreenFlow {H : Hilbert} (S : Sectors H) (V : ℕ → Unitary H H) : Prop :=
  ∃ T : ℕ → amplitudeSpace ≃L[ℝ] amplitudeSpace,
    (∀ n u v, (⟪T n u, T n v⟫_ℂ).im = (⟪u, v⟫_ℂ).im) ∧
    (∀ u, Tendsto (fun n => (T n).symm u) atTop (𝓝 u)) ∧
    (∀ᶠ n in atTop, ‖(T n).symm.toContinuousLinearMap‖ ≤ 2) ∧
    ∀ᶠ n in atTop, ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      T n (amplitudePoint hf) = amplitudePoint hg →
      ∀ v, S.displacement g (V n v) = V n (S.displacement f v)

variable {c : Constants} {L : ℕ → ℝ} {a : ℝ}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ (movingEnergyCore Jc)

/-- The endpoint of the given joint flow supplies the screen implementer.
The finitely many exceptional indices use the identity. -/
theorem screen_flow {t : ℝ} {A : ℕ → ℝ → EndJ}
    {V : ℕ → ℝ → ℝ → Unitary completedHilbert completedHilbert}
    (hV : BroadJointFlow Jc L t a A V) {R : ℕ → ℝ → ValidAmp → Amp}
    (hR : ∀ᶠ n in atTop, BroadDifferential (uIcc 0 t) (R n) ∧
      ∀ s ∈ uIcc 0 t, BroadHessianAt c (R n s) (A n s))
    (hP : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t, BroadTangentBound (R n s) ε) :
    ScreenFlow completedSectors (fun n => V n 0 t) := by
  classical
  obtain ⟨n₀, h₀⟩ := eventually_atTop.mp (hV.orbit.and hR)
  choose endpoint hSym hCov hControl using fun n hn =>
    broad_tangent_endpoint (c := c) (A := A n) (V := V n) (a := a)
      (h₀ n hn).1.1 (h₀ n hn).1.2.1 (h₀ n hn).1.2.2 (h₀ n hn).2.1 (h₀ n hn).2.2
  let T (n : ℕ) : amplitudeSpace ≃L[ℝ] amplitudeSpace :=
    if hn : n₀ ≤ n then endpoint n hn else ContinuousLinearEquiv.refl ℝ amplitudeSpace
  have hControlT (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      ‖(T n).symm.toContinuousLinearMap‖ ≤ 2 ∧
      ∀ x : ValidAmp, Amplitude (weightAmp (labelWeight 2) x.1) →
        ‖(T n).symm (amplitudePoint x.2) - amplitudePoint x.2‖ ≤
          ε * (normAmp x.1 + normAmp (weightAmp (labelWeight 2) x.1)) := by
    let P := min ε 1 / (4 * |t| * |a| + 1)
    have hPos : 0 < P := by dsimp only [P]; positivity
    have hSmall : 4 * |t| * (|a| * P) ≤ min ε 1 := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hPos.le).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    filter_upwards [eventually_ge_atTop n₀, hP P hPos] with n hn h
    obtain ⟨hBound, hDist⟩ := hControl n hn P hPos.le (hSmall.trans (min_le_right ..)) h
    simp only [T, dite_eq_left hn]
    refine ⟨hBound, fun x hx => (hDist x hx).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (hSmall.trans (min_le_left ..))
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hBound : ∀ᶠ n in atTop, ‖(T n).symm.toContinuousLinearMap‖ ≤ 2 :=
    (hControlT 1 zero_lt_one).mono fun _ h => h.1
  refine ⟨T, ?_, ?_, hBound, ?_⟩
  · intro n u v
    by_cases hn : n₀ ≤ n
    · simpa only [T, dite_eq_left hn] using hSym n hn u v
    · simp only [T, dite_eq_right hn, ContinuousLinearEquiv.refl_apply]
  · intro u
    apply broad_tangent_limit hBound _ u
    intro f hf hw
    rw [Metric.tendsto_nhds]
    intro ε hε
    let W := normAmp f + normAmp (weightAmp (labelWeight 2) f)
    have hW : 0 ≤ W := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    let δ := ε / (W + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [hControlT δ hδ] with n hn
    rw [dist_eq_norm]
    refine (hn.2 ⟨f, hf⟩ (hw 2)).trans_lt ?_
    change δ * W < ε
    calc
      _ < δ * (W + 1) := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) hδ
      _ = ε := div_mul_cancel₀ _ (by positivity)
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    intro f g hf hg hPoint v
    exact hCov n hn hf hg (by simpa only [T, dite_eq_left hn] using hPoint) v

end QG.Scalar.Dynamics.Einstein
