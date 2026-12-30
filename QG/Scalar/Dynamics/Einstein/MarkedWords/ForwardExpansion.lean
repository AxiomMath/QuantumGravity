import QG.Scalar.Dynamics.Einstein.Fluctuations.RapidJoint
import QG.Scalar.Dynamics.Einstein.MarkedWords.TransportRms

/-! Undoing the signed propagation. A controlled correction of order
one over L can be iterated to arbitrary Hilbert accuracy on the return.
The inverse polynomial bound is on the installed unitary itself. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ} {U V : ℕ → Unitary H H}

private theorem inverse_scale_column (hL : Tendsto L atTop atTop)
    {u : ℕ → H.E} (hu : JointColumn E L u) :
    JointColumn E L (fun n => (L n : ℂ)⁻¹ • u n) := by
  apply hu.smul zero_le_one
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hn)]
  exact inv_le_one_of_one_le₀ hn

/-- The error column may change with the order of the expansion. It
need only have joint bounds at each fixed order for that expansion. -/
def ForwardExpansion (E : Spectrum H) (L : ℕ → ℝ) (U V : ℕ → Unitary H H) : Prop :=
  ∀ v, JointColumn E L v → ∀ a > (0 : ℝ), ∃ u, JointColumn E L u ∧
    ∀ᶠ n in atTop, ‖U n (v n) - (V n (v n) - (L n : ℂ)⁻¹ • u n)‖ ≤ L n ^ (-a)

/-- One further approximation of the inverse corrects the discrepancy
of the preceding forward expansion, with its sign reversed. -/
private theorem inverse_expansion (hL : Tendsto L atTop atTop)
    (hV : ∀ u, JointColumn E L u → JointColumn E L (fun n => (V n).symm (u n)))
    (h : ForwardExpansion E L U V) (k : ℕ) :
    ∀ v, JointColumn E L v → ∃ u, JointColumn E L u ∧
      ∀ᶠ n in atTop, ‖U n (u n) - v n‖ ≤ ((k:ℝ)+1) * L n ^ (1-(k:ℝ)) := by
  induction k with
  | zero =>
    intro v hv
    obtain ⟨C, _, hC⟩ := hv 0 (1/2) (by norm_num)
    refine ⟨fun n => v n - v n, hv.sub hv, ?_⟩
    filter_upwards [hL.eventually_gt_atTop 0, hC,
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp hL).eventually_ge_atTop C]
      with n hn hc hN
    obtain ⟨y, hy, hyN⟩ := hc
    rw [Nat.cast_zero, QG.Spectral.powerZero] at hy
    simp only [sub_self, map_zero, zero_sub, norm_neg, Nat.cast_zero, zero_add, sub_zero, one_mul]
    rw [hy]
    exact hyN.trans ((mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hn.le _)).trans_eq
      (by rw [Function.comp_apply, ← Real.rpow_add hn]; norm_num))
  | succ k ih =>
    intro v hv
    let a := (k:ℝ)+1
    let w (n : ℕ) := (V n).symm (v n)
    have hw : JointColumn E L w := hV _ hv
    obtain ⟨r,hr,hStep⟩ := h w hw a (by unfold a; positivity)
    obtain ⟨p,hp,hPrev⟩ := ih r hr
    have hNeg : JointColumn E L (fun n => -(p n)) := by
      simpa only [neg_one_smul] using hp.smul (q := fun _ => (-1:ℂ)) zero_le_one
        (Eventually.of_forall fun _ => by simp)
    refine ⟨fun n => w n - (L n : ℂ)⁻¹ • -(p n), hw.sub (inverse_scale_column hL hNeg), ?_⟩
    filter_upwards [hL.eventually_ge_atTop 1, hStep, hPrev] with n hn hStep hPrev
    have hn₀ := zero_lt_one.trans_le hn
    have he : V n (w n) = v n := (V n).apply_symm_apply _
    rw [he] at hStep
    rw [show U n (w n - (L n : ℂ)⁻¹ • -p n) - v n =
        U n (w n) - (v n - (L n : ℂ)⁻¹ • r n) +
          (L n : ℂ)⁻¹ • (U n (p n) - r n) by
        rw [map_sub, map_smul, map_neg, smul_neg, smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn₀.le]
    refine (add_le_add hStep (mul_le_mul_of_nonneg_left hPrev (inv_nonneg.mpr hn₀.le))).trans ?_
    rw [mul_left_comm, ← Real.rpow_neg_one, ← Real.rpow_add hn₀, Nat.cast_succ]
    rw [show (-1 : ℝ) + (1-(k:ℝ)) = 1-((k:ℝ)+1) by ring,
      add_mul ((k:ℝ)+1) 1, one_mul, add_comm (L n ^ (-a))]
    exact add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le hn
      (show -a ≤ 1 - ((k:ℝ)+1) by unfold a; linarith))

theorem transport_of_forward_expansion (hE : E.nonnegative) (hL : Tendsto L atTop atTop)
    (hp : ∀ n, 0 < L n)
    (hU : ∀ v, JointColumn E L v → PolynomialColumn E L (fun n => U n (v n)))
    (hRev : ∀ v, JointColumn E L v → PolynomialColumn E L (fun n => (U n).symm (v n)))
    (hV : ∀ v, JointColumn E L v → JointColumn E L (fun n => V n (v n)))
    (hBack : ∀ v, JointColumn E L v → JointColumn E L (fun n => (V n).symm (v n)))
    (h : ForwardExpansion E L U V) : JointTransport E L U V := by
  refine ⟨fun v hv => ?_, fun v hv => ?_, hV, hBack, fun v hv => ?_⟩
  · apply jointColumn_of_rapid _ hE hL (hU v hv)
    intro a ha
    obtain ⟨u,hu,hErr⟩ := h v hv a ha
    exact ⟨_, (hV _ hv).sub (inverse_scale_column hL hu), hErr⟩
  · apply jointColumn_of_rapid _ hE hL (hRev v hv)
    intro a _
    obtain ⟨k, hk⟩ := exists_nat_gt (a+2)
    obtain ⟨u,hu,hErr⟩ := inverse_expansion hL hBack h k v hv
    refine ⟨u, hu, ?_⟩
    filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop ((k:ℝ)+1), hErr]
      with n hn hHuge hErr
    rw [← (U n).norm_map ((U n).symm (v n) - u n), map_sub, LinearIsometryEquiv.apply_symm_apply,
      norm_sub_rev]
    refine hErr.trans ((mul_le_mul_of_nonneg_right hHuge (Real.rpow_nonneg (hp n).le _)).trans ?_)
    nth_rw 1 [← Real.rpow_one (L n)]
    rw [← Real.rpow_add (hp n)]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  · obtain ⟨u,hu,hErr⟩ := h v hv 1 zero_lt_one
    have hLimit := ((tendsto_rpow_neg_atTop zero_lt_one).comp hL).add (hu.sublinear hL hp)
    rw [zero_add] at hLimit
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLimit
    filter_upwards [hErr] with n hn
    refine (norm_sub_le_norm_sub_add_norm_sub _ (V n (v n) - (L n : ℂ)⁻¹ • u n) _).trans
      (add_le_add hn ?_)
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (hp n).le, div_eq_inv_mul]

end QG.Scalar.Dynamics.Einstein
