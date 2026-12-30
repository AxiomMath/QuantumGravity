import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveDisplacement
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCubicProduct
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleTransport

/-! Cubic representatives of a fixed unitary between moving displaced frames. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Spectral

set_option autoImplicit false

private theorem scale_cubic_constant {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    (T : ℕ → Unitary H H)
    (hT : ∀ {u : ℕ → H.E}, ScalePolynomial E s u →
      ScalePolynomial E s (fun n => T n (u n))) :
    ScaleCubic E s (fun n _ => T n) := by
  refine ⟨.of_forall fun n => ?_, ?_⟩
  · exact ResponseStrong.of_isometry (fun _ v => (T n).norm_map v)
      (fun _ => continuous_const)
  intro u hu
  have hZero : ScalePolynomial E s (0 : ℕ → H.E) :=
    ⟨0, ScaleColumn.zero _ _ (.of_forall fun _ => by simp)⟩
  refine ⟨0, 0, hT hu, hZero, hZero, 0, .of_forall fun n t _ => ?_⟩
  simpa only [Pi.zero_apply, sub_self, smul_zero, sub_zero, norm_zero, pow_zero, one_mul]
    using (pow_nonneg (abs_nonneg t) 3)

/-- A fixed turn between two displaced response curves has a cubic
representative in both orientations. The representative agrees at the
centre and differs elsewhere on the inverse-scale window by a unit phase. -/
theorem response_cubic_turn {c : Constants} {x : Realized c} (w : Field x)
    {S : Sectors x.H} (hF : x.F = S.fock c.hbar) {s : ResponseScale} {G b : ℕ → ℝ}
    {y z : ℕ → ℝ → Amp} (h : ResponseCurve G y) (g : ResponseCurve G z)
    (hG : ∀ n, 1 ≤ G n) (hSlow : subpower atTop s.L G 0)
    (hb : ∀ᶠ n in atTop, |b n| ≤ responseWidth (G n)/2) (A : Unitary x.H x.H) :
    let D := fun n a => scaleDisplacement S (s.L n) a
    let U := fun n t => ((D n (y n (b n+t))).trans A).trans (D n (z n (b n+t))).symm
    ScaleTransport x.F.energy s (fun n => U n 0) (fun n => U n 0) →
    ∃ V : ℕ → ℝ → Unitary x.H x.H,
      ScaleCubic x.F.energy s V ∧ ScaleCubic x.F.energy s (fun n t => (V n t).symm) ∧
      (∀ n, V n 0 = U n 0) ∧
      ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ (s.L n)⁻¹ →
        ∃ α : ℂ, ‖α‖ = 1 ∧ ∀ v, U n t v = α • V n t v := by
  intro D U hTransport
  obtain ⟨Vy, hVy, hVyInv, hVyZero, hPhaseY⟩ := h.displacement w hF hG hSlow hb
  obtain ⟨Vz, hVz, hVzInv, hVzZero, hPhaseZ⟩ := g.displacement w hF hG hSlow hb
  let T := fun n => U n 0
  have hT : ScaleCubic x.F.energy s (fun n _ => T n) := by
    apply scale_cubic_constant
    rintro u ⟨k, hk⟩
    exact ⟨k, (hTransport.forward (ScalePair.same hk)).actual⟩
  have hTInv : ScaleCubic x.F.energy s (fun n _ => (T n).symm) := by
    apply scale_cubic_constant
    rintro u ⟨k, hk⟩
    exact ⟨k, (hTransport.backward (ScalePair.same hk)).actual⟩
  let V := fun n t => ((Vy n t).trans (T n)).trans (Vz n t).symm
  refine ⟨V, (hVy.trans hT).trans hVzInv, ?_, ?_, ?_⟩
  · simpa only [V, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm] using
      hVz.trans (hTInv.trans hVyInv)
  · intro n
    apply LinearIsometryEquiv.ext
    intro v
    simp only [V, T, LinearIsometryEquiv.trans_apply, hVyZero,
      (Vz n 0).symm_apply_eq.mpr (hVzZero n (U n 0 v)).symm]
  filter_upwards [hPhaseY, hPhaseZ] with n hY hZ t ht
  obtain ⟨αy, hαy, hY⟩ := hY t ht
  obtain ⟨αz, hαz, hZ⟩ := hZ t ht
  refine ⟨αy * αz⁻¹, by rw [norm_mul, norm_inv, hαy, hαz, inv_one, mul_one], ?_⟩
  have hαz₀ : αz ≠ 0 := norm_ne_zero_iff.mp (by rw [hαz]; exact one_ne_zero)
  intro v
  apply (D n (z n (b n+t))).injective
  have hLeft : D n (z n (b n+t)) (U n t v) = A (D n (y n (b n+t)) v) := by
    simp only [U, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  have hRelative : Vz n t (V n t v) = T n (Vy n t v) := by
    simp only [V, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  have hCentre : D n (z n (b n)) (T n (Vy n t v)) =
      A (D n (y n (b n)) (Vy n t v)) := by
    simp only [T, U, add_zero, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hY' : D n (y n (b n+t)) v = αy • D n (y n (b n)) (Vy n t v) := hY v
  have hZ' : D n (z n (b n+t)) (V n t v) =
      αz • D n (z n (b n)) (Vz n t (V n t v)) := hZ (V n t v)
  rw [hLeft, hY', map_smul, map_smul, hZ', hRelative, hCentre, smul_smul,
    mul_assoc, inv_mul_cancel₀ hαz₀, mul_one]

end QG.Scalar.Dynamics.Einstein
