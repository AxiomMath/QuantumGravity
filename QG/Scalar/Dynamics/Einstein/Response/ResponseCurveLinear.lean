import QG.Scalar.Dynamics.Einstein.Response.ResponseCurve

/-! Zero input and addition of a fixed label at linear strength. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private weightAmp_real_smul ampLp_real_smul
  from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false

variable {G : ℕ → ℝ} {x : ℕ → ℝ → Amp}

/-- The zero curve has price zero at every label order. -/
theorem ResponseCurve.zero (hG : ∀ n, 1 ≤ G n) : ResponseCurve G (fun _ _ => 0) := by
  have hWeight (m : ℕ) : weightAmp (labelWeight m) 0 = 0 := by
    funext k
    exact smul_zero _
  have hLabel (m : ℕ) : responseLabel m 0 = 0 := by
    rw [responseLabel, hWeight, ampLp_zero]
  constructor
  · refine Eventually.of_forall fun _ _ _ => ⟨zero_amplitude, fun m => ?_⟩
    simp only [hWeight, hLabel]
    exact ⟨zero_amplitude, contDiffAt_const⟩
  · intro m
    refine ⟨0, le_rfl, Eventually.of_forall fun n u _ => ?_⟩
    simpa only [hLabel, smul_zero, norm_zero] using
      response_line_bound (0 : RealFrameAmbient) (zero_le_one.trans (hG n)) u

/-- A fixed label kick adds its weighted norm to the price at each order. -/
theorem ResponseCurve.kick (h : ResponseCurve G x) (hG : ∀ n, 1 ≤ G n)
    (c : Constants) (z : Label) :
    ResponseCurve G (fun n t => x n t + t • amplitude c.hbar z) := by
  let a := amplitude c.hbar z
  have ha : Amplitude a := amplitude_valid c.quantum z
  have haw (m : ℕ) : Amplitude (weightAmp (labelWeight m) a) :=
    weighted_amplitude_valid m c.quantum z
  have hWeight (m : ℕ) (f : Amp) (t : ℝ) :
      weightAmp (labelWeight m) (f + t • a) =
        weightAmp (labelWeight m) f + t • weightAmp (labelWeight m) a := by
    rw [← weightAmp_real_smul]
    funext k
    exact smul_add _ _ _
  have hNear (m n : ℕ) (u : ℝ) (hu : |u| < responseWidth (G n))
      (hn : ∀ t, |t| < responseWidth (G n) →
        Amplitude (weightAmp (labelWeight m) (x n t))) :
      (fun t => responseLabel m (x n t) + t • responseLabel m a) =ᶠ[𝓝 u]
        (fun t => responseLabel m (x n t + t • a)) := by
    filter_upwards [response_near hu] with t ht
    change _ = ampLp (weightAmp (labelWeight m) (x n t + t • a))
    rw [hWeight, ampLp_add (hn t ht) (line_valid (haw m) t), ampLp_real_smul (haw m)]
    rfl
  constructor
  · filter_upwards [h.regular] with n hn u hu
    refine ⟨amplitude_add (hn u hu).1 (line_valid ha u), fun m => ⟨?_, ?_⟩⟩
    · rw [hWeight]
      exact amplitude_add ((hn u hu).2 m).1 (line_valid (haw m) u)
    · have hLine : ContDiffAt ℝ 3 (fun t : ℝ => t • responseLabel m a) u :=
        contDiffAt_id.smul contDiffAt_const
      exact (((hn u hu).2 m).2.add hLine).congr_of_eventuallyEq
        (hNear m n u hu (fun t ht => ((hn t ht).2 m).1)).symm
  · intro m
    obtain ⟨D, hD, hp⟩ := h.price m
    refine ⟨D + ‖responseLabel m a‖, add_nonneg hD (norm_nonneg _), ?_⟩
    filter_upwards [h.regular, hp] with n hn hb u hu
    exact ((hb u hu).add
      (response_line_bound (responseLabel m a) (zero_le_one.trans (hG n)) u)).congr
      (hNear m n u hu (fun t ht => ((hn t ht).2 m).1))

end QG.Scalar.Dynamics.Einstein
