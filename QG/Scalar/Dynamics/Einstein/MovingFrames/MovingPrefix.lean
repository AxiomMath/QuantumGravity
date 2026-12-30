import QG.Scalar.Dynamics.Einstein.MovingFrames.ScalePrefix
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleMoving

/-! Compose the ideal moving waits along a signed history, removing each kick phase. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein
open private cutImpulse from QG.Scalar.Dynamics.Einstein.Fluctuations.SignedProduct
open private response_clock_take_succ from QG.Scalar.Dynamics.Einstein.MovingFrames.ScalePrefix

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}

/-- A moving ideal wait at each step gives the moving ideal prefix in both orientations. -/
theorem response_moving_prefix (w : Field x) (W : ℝ → Unitary x.H x.H)
    (s : ResponseScale) (b : ℕ → ℝ) (d : History) (Y : ℕ → History → ℝ → Amp)
    (hx : x.θ.boundary = A.boundary S B)
    (hEntry :
      let U := fun n => (x.F.scaling (s.L n)).trans (cutEntry x (s.L n)).symm
      ScaleTransport x.F.energy s U U)
    (hZero : ∀ n t, Y n [] t = 0)
    (hy : ∀ i ≤ d.length, ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0 : ℝ),
      Amplitude (toAmp c (Y n (d.take i) (b n + t))))
    (hStep : ∀ i < d.length,
      ScaleMoving x.F.energy s (fun n t =>
        let h := scaled (b n + t) d
        responseCutStep w W (s.L n) (waitTime h i)
          (Y n (d.take i) (b n + t) + energyData c (h[i]?.getD (0, 0)).1)
          (Y n (d.take (i + 1)) (b n + t)))) :
    ScaleMoving x.F.energy s (fun n t =>
      responseCutPrefix w W (s.L n) (b n + t) d (Y n d (b n + t))) := by
  let P (i n : ℕ) (t : ℝ) :=
    responseCutPrefix w W (s.L n) (b n + t) (d.take i) (Y n (d.take i) (b n + t))
  have hPrefix (i : ℕ) (hi : i ≤ d.length) : ScaleMoving x.F.energy s (P i) := by
    induction i with
    | zero =>
      apply (ScaleMoving.fixed hEntry).congr
      exact .of_forall fun n => .of_forall fun t => by
        simp only [P, List.take_zero, hZero, responseCutPrefix, responseClockFrame, scaled,
          List.map_nil, List.foldl_nil, cutFrame_zero w A S B hx]
        rfl
    | succ i ih =>
      have hi' : i < d.length := hi
      let h (n : ℕ) (t : ℝ) := scaled (b n + t) d
      let z (n : ℕ) (t : ℝ) := ((h n t)[i]?.getD (0, 0)).1
      let K (n : ℕ) (t : ℝ) := cutImpulse w (s.L n) (Y n (d.take i) (b n + t)) (z n t)
      let D (n : ℕ) (t : ℝ) := responseCutStep w W (s.L n) (waitTime (h n t) i)
        (Y n (d.take i) (b n + t) + energyData c (z n t)) (Y n (d.take (i + 1)) (b n + t))
      have hK : ScaleMoving x.F.energy s K := by
        apply ScaleMoving.phase
        filter_upwards [s.large.eventually_gt_atTop (0 : ℝ), hy i hi'.le] with n hL hY
        filter_upwards [hY] with t ht
        obtain ⟨ω, hω, hKick⟩ := cutFrame_kick w A S B hx hL ht (z n t)
        refine ⟨ω, hω, fun v => ?_⟩
        simp only [K, cutImpulse, LinearIsometryEquiv.trans_apply, hKick, map_smul,
          LinearIsometryEquiv.symm_apply_apply]
      have hD : ScaleMoving x.F.energy s D := hStep i hi'
      apply (((ih hi'.le).trans hK).trans hD).congr
      exact .of_forall fun n => .of_forall fun t => by
        ext v
        simp only [P, K, D, responseCutPrefix, cutImpulse, responseCutStep,
          LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
          response_clock_take_succ w W (s.L n) (b n + t) d hi', z, h]
  simpa only [P, List.take_length] using hPrefix d.length le_rfl

end QG.Scalar.Fields
