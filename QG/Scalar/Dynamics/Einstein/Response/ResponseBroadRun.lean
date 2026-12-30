import QG.Scalar.Dynamics.Einstein.Fluctuations.SignedProduct
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListBroad
import QG.Scalar.Laboratory.Communication.Probes.PlanePrice

/-! Broad comparison for a scaled marked history in moving cut frames. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein
open QG.Scalar.Dynamics.Radiation (BroadComparison)
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge bound_smul)
open private cutImpulse run_take_step from QG.Scalar.Dynamics.Einstein.Fluctuations.SignedProduct

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {L : ℕ → ℝ}

private theorem broadComparison_phase (hL : Tendsto L atTop atTop)
    {K : ℕ → Unitary x.H x.H}
    (hK : ∀ᶠ n in atTop, ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ v : x.H.E, K n v = ω • v) :
    BroadComparison x L K K := by
  constructor
  · intro m _ ξ hξ
    refine ⟨m, le_rfl, ?_⟩
    filter_upwards [hL.eventually_ge_atTop 1, hK] with n hn ⟨ω, hω, hPhase⟩
    intro R hR _ v D hD hv
    rw [hPhase]
    refine bound_enlarge (by simpa only [hω, one_mul] using bound_smul ω hv) ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_left
      (mul_nonneg ((norm_nonneg v).trans hD) (pow_nonneg (zero_le_one.trans hR) _))
      (Real.one_le_rpow hn hξ.le)
  · intro ξ _
    refine ⟨1, le_rfl, ?_⟩
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    intro R hR _ v D hD _
    rw [sub_self, norm_zero]
    positivity [zero_le_one.trans hn, zero_le_one.trans hR, (norm_nonneg v).trans hD]

/-- Compose the wait comparisons along the actual scaled history, carrying
the same kick phase in the physical and leading products. -/
theorem response_broad_run (w : Field x) {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) {b : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {d : History} {y : ℕ → ℕ → Amp} (hZero : ∀ n, y 0 n = 0)
    (hy : ∀ i ≤ d.length, ∀ᶠ n in atTop, Amplitude (toAmp c (y i n)))
    (hWait : ∀ i < d.length, ∃ V, BroadComparison x L
      (fun n =>
        let h := scaled (b n) d
        cutWait w (L n) (waitTime h i)
          (y i n + energyData c (h[i]?.getD (0,0)).1) (y (i+1) n)) V) :
    ∃ V, BroadComparison x L
      (fun n => cutRun w (L n) (scaled (b n) d) (y d.length n)) V := by
  let h (n : ℕ) := scaled (b n) d
  have hPrefix (i : ℕ) (hi : i ≤ d.length) : ∃ U, BroadComparison x L
      (fun n => cutRun w (L n) ((h n).take i) (y i n)) U := by
    induction i with
    | zero =>
      let I := fun _ : ℕ => LinearIsometryEquiv.refl ℂ x.H.E
      have hI : BroadComparison x L I I :=
        broadComparison_phase hL (Eventually.of_forall fun _ =>
          ⟨1, norm_one, fun v => (one_smul ℂ v).symm⟩)
      refine ⟨I, hI.congr (Eventually.of_forall fun n v => ?_) (Eventually.of_forall fun _ _ => rfl)⟩
      simp only [I, cutRun, LinearIsometryEquiv.trans_apply, List.take_zero, emptyRun,
        hZero, cutFrame_zero w A S B hx, LinearIsometryEquiv.symm_apply_apply]
      rfl
    | succ i ih =>
      obtain ⟨U, hu⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨V, hv⟩ := hWait i hi
      let z (n : ℕ) := ((h n)[i]?.getD (0,0)).1
      let K (n : ℕ) := cutImpulse w (L n) (y i n) (z n)
      have hk : BroadComparison x L K K := by
        apply broadComparison_phase hL
        filter_upwards [hL.eventually_gt_atTop 0, hy i (Nat.le_of_succ_le hi)] with n hn hy'
        obtain ⟨ω, hω, hKick⟩ := cutFrame_kick w A S B hx hn hy' (z n)
        refine ⟨ω, hω, fun v => ?_⟩
        simp only [K, cutImpulse, LinearIsometryEquiv.trans_apply, hKick, map_smul,
          LinearIsometryEquiv.symm_apply_apply]
      have ht := BroadComparison.trans hL (BroadComparison.trans hL hu hk) hv
      refine ⟨fun n => ((U n).trans (K n)).trans (V n),
        ht.congr (Eventually.of_forall fun n v => ?_) (Eventually.of_forall fun _ _ => rfl)⟩
      simp only [cutRun, K, cutImpulse, cutWait, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.apply_symm_apply, run_take_step w hx, z, h]
  have hTake (n : ℕ) : (h n).take d.length = scaled (b n) d :=
    List.take_of_length_le (by simp [h, scaled])
  simpa only [hTake] using hPrefix d.length le_rfl

end QG.Scalar.Fields
