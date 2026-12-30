import QG.Scalar.Fields.Operators.LabelDual
import QG.Scalar.Fields.Newton.Activation.NewtonStrictCone
import QG.Scalar.Laboratory.Newton.Flow.NewtonOrderedPlateau
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointCentre

/-! Vanishing amplitude at a compact limit on the boundary of the free cone. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open private flux_component from QG.Scalar.Laboratory.Newton.Flow.NewtonOrderedPlateau
open private endpoint_energy_charge_tendsto from QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointCentre

set_option autoImplicit false

/-- A vanishing rescaled cone defect on an amplitude family with totally
bounded `L²` range forces the amplitude norm to tend to zero. -/
theorem orbit_cone_limit {L : ℕ → ℝ} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : ∀ n, Amplitude (y n))
    (hCompact : TotallyBounded (Set.range fun n => ampLp (y n)))
    (hGap : ∀ᶠ n in atTop, L n * xNorm 0 (y n)^2 - ‖L n • flux (y n)‖ ≤ L n ^ (95/100 : ℝ)) :
    Tendsto (fun n => normAmp (y n)) atTop (𝓝 0) := by
  have hScaled : ∀ᶠ n in atTop, normAmp (y n)^2 - ‖flux (y n)‖ ≤ L n ^ (-(5/100) : ℝ) := by
    filter_upwards [hL.eventually_gt_atTop 0, hGap] with n hPos hn
    rw [xNorm_zero_eq_normAmp, norm_smul, Real.norm_of_nonneg hPos.le, ← mul_sub] at hn
    rw [show (-(5/100) : ℝ) = 95/100 - 1 by norm_num, Real.rpow_sub_one hPos.ne']
    exact (le_div_iff₀ hPos).mpr (by simpa only [mul_comm] using hn)
  have hDecay : Tendsto (fun n => L n ^ (-(5/100) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5/100)).comp hL
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun n => ha.trans_le (Real.sqrt_nonneg _), ?_⟩
  intro ε hε
  by_contra hNot
  let s := closure (Set.range fun n => ampLp (y n))
  have hs : IsCompact s := hCompact.closure.isCompact_of_isClosed isClosed_closure
  have hScreen : s ⊆ (screenSpace : Set RealFrameAmbient) := by
    apply screen_closed.closure_subset_iff.mpr
    rintro _ ⟨n, rfl⟩
    change ∀ᵐ k ∂MeasureTheory.volume, Screen k (frameRep (ampLp (y n)) k)
    filter_upwards [frameRep_ampLp (hy n), (hy n).2] with k hRep hk
    rwa [hRep]
  have hBad : ∃ᶠ n in atTop, ampLp (y n) ∈ s ∩ {a : RealFrameAmbient | ε ≤ ‖a‖} := by
    apply (not_eventually.mp hNot).mono
    intro n hn
    refine ⟨subset_closure (mem_range_self n), ?_⟩
    change ε ≤ ‖ampLp (y n)‖
    rw [ampLp_norm (hy n)]
    exact le_of_not_gt hn
  have hK : IsCompact (s ∩ {a : RealFrameAmbient | ε ≤ ‖a‖}) :=
    hs.inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨z, hz, φ, hφ, hLp⟩ := hK.tendsto_subseq' hBad
  let w : screenSpace := ⟨z, hScreen hz.1⟩
  let Y := frameRep w
  have hY : Amplitude Y := screen_valid w
  have hEq : ampLp Y = z := screen_rep w
  have hNormPos : 0 < normAmp Y := by
    rw [← ampLp_norm hY, hEq]
    exact hε.trans_le hz.2
  have hNorm : Tendsto (fun n => normAmp (y (φ n) - Y)) atTop (𝓝 0) :=
    (ampLp_tendsto (fun n => hy (φ n)) hY).mp (hEq.symm ▸ hLp)
  have hCharge := endpoint_energy_charge_tendsto (fun n => hy (φ n)) hY hNorm
  have hBoundary : normAmp Y ^ 2 ≤ ‖flux Y‖ :=
    sub_nonpos.mp (le_of_tendsto_of_tendsto (hCharge.fst_nhds.sub hCharge.snd_nhds.norm)
      (hDecay.comp hφ.tendsto_atTop) (hφ.tendsto_atTop.eventually hScaled))
  have hStrict := newton_strict_cone hY hNormPos
  dsimp only at hStrict
  rw [← flux_component hY 0, ← flux_component hY 1, ← flux_component hY 2,
    ← show ‖flux Y‖ ^ 2 = flux Y 0 ^ 2 + flux Y 1 ^ 2 + flux Y 2 ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]] at hStrict
  exact (not_lt_of_ge (pow_le_pow_left₀ (sq_nonneg (normAmp Y)) hBoundary 2)) hStrict

end QG.Scalar.Dynamics.Einstein
