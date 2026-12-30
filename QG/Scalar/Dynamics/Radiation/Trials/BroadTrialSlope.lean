import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialLocal

/-! Weighted continuity and the remainder of the affine comparison. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Scattering.RadialRegistration (base before)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open Canonical.BH.RegularFlow (Phase)

variable {q : ℝ}

/-- All the finitely many inequalities hold simultaneously near the
centre. Their number can depend on the installed scale. -/
theorem broad_label_ball_curve {p : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {z : ℝ → Amp} (hv : ∀ s, Amplitude (z s))
    (hw : ∀ s m, Amplitude (weightAmp (labelWeight m) (z s)))
    (h : ∀ m, ContinuousAt (fun s => ampLp (weightAmp (labelWeight m) (z s))) q) :
    ∀ᶠ s in 𝓝 q, BroadLabelBall p ρ (z q) (z s) := by
  have hh : ∀ᶠ s in 𝓝 q, ∀ m ∈ Finset.range (p+1),
      ‖ampLp (weightAmp (labelWeight m) (z s)) -
        ampLp (weightAmp (labelWeight m) (z q))‖ ≤ ρ := by
    apply (eventually_all_finset _).mpr
    intro m _
    exact (Metric.tendsto_nhds.mp (h m).tendsto ρ hρ).mono
      fun _ hn => (dist_eq_norm _ _).symm.trans_le hn.le
  exact hh.mono fun s hs => ⟨hv s,hw s,fun m hm => hs m (Finset.mem_range.mpr (by omega))⟩

/-- A Lipschitz estimate along the chords from a differentiable curve
to its tangent line transfers the scalar derivative on that line. -/
theorem broad_trial_slope {P : ℝ → Phase} {f F : ℝ → ℝ} {v : Phase} {K d : ℝ}
    (hP : HasDerivAt P v q) (hF : HasDerivAt F d 0) (h₀ : F 0 = f q)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), ‖f (q+t) - F t‖ ≤ K * ‖P (q+t) - (P q + t • v)‖) :
    HasDerivAt f d q := by
  let e (t : ℝ) := t⁻¹ • (f (q+t) - F t)
  have he : Tendsto e (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hR := hP.tendsto_slope_zero
    rw [tendsto_iff_norm_sub_tendsto_zero] at hR
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [mul_zero] using hR.const_mul K :
        Tendsto (fun t => K * ‖t⁻¹ • (P (q+t) - P q) - v‖) (𝓝[≠] (0:ℝ)) (𝓝 0))
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hne
    have hd : t⁻¹ • (P (q+t) - P q) - v = t⁻¹ • (P (q+t) - (P q + t • v)) := by
      rw [← sub_sub,smul_sub _ _ (t • v),inv_smul_smul₀ (show t ≠ 0 from hne)]
    rw [hd,norm_smul,norm_smul,mul_left_comm K]
    exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hSum := he.add hF.tendsto_slope_zero
  rw [zero_add] at hSum
  apply hSum.congr
  intro t
  dsimp only [e]
  rw [zero_add,h₀,← smul_add,sub_add_sub_cancel]

end QG.Scalar.Dynamics.Radiation
