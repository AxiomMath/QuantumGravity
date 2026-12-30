import QG.Scalar.Dynamics.Radiation.Counting.LargeFittedMoments
import QG.Scalar.Geometry.Dirichlet.Agreement

/-! Uniform weights for the four endpoint insertions on the physical
sequence. All bounds are taken before the dilation. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation
open ScalarModel Boson Fields
open QG.Scalar.Geometry (x_add x_smul xNorm_smul xNorm_nonneg xNorm_add_le)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {d : History}
    {L b : ℕ → ℝ} {y grad : ℕ → Amp} {r : Amp} {F : ℝ → Amp → ℝ}

theorem FittedEndpoint.gradient (h : FittedEndpoint e d L b y grad F)
    (hr : Canonical.ReturnWave e d r) (hb : Tendsto b atTop (𝓝[≠] 0)) (m : ℕ) :
    ∃ M ≥ (0:ℝ), ∀ᶠ n in atTop,
      X m ((b n ^ 2)⁻¹ • grad n) ∧ xNorm m ((b n ^ 2)⁻¹ • grad n) ≤ M := by
  obtain ⟨B,hGrad⟩ := h.2.2 m
  have hY := (h.1.limits hr hb).2 m
  have hB : Tendsto (fun n => B * b n ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      ((tendsto_nhds_of_tendsto_nhdsWithin hb).pow 2).const_mul B
  refine ⟨1 + (1+xNorm m (toEnergy c r)),by positivity [xNorm_nonneg m (toEnergy c r)],?_⟩
  filter_upwards [hGrad, hb.eventually self_mem_nhdsWithin, hY.eventually_lt_const zero_lt_one,
    hB.eventually_lt_const zero_lt_one] with n ⟨hG,hGN⟩ hne hY hB
  have hbn : b n ≠ 0 := hne
  let u := (b n ^ 2)⁻¹ • y n
  have hUN : xNorm m u ≤ 1+xNorm m (toEnergy c r) := by
    have hN := xNorm_add_le (h.1.difference hr m n) (hr.2.1 m)
    rw [sub_add_cancel] at hN
    exact hN.trans (add_le_add hY.le le_rfl)
  let δ := (b n ^ 2)⁻¹ • (grad n - y n)
  have hδ : X m δ := x_smul _ hG
  have hδN : xNorm m δ ≤ 1 := by
    dsimp only [δ]
    rw [xNorm_smul _ hG, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    refine (mul_le_mul_of_nonneg_left hGN (inv_nonneg.mpr (sq_nonneg _))).trans ?_
    rw [show |b n| ^ (4:ℕ) = (b n^2)^2 by rw [pow_mul |b n| 2 2,sq_abs]]
    exact le_trans (by field_simp; exact le_rfl) hB.le
  rw [show (b n ^ 2)⁻¹ • grad n = δ+u by dsimp only [δ,u]; rw [← smul_add,sub_add_cancel]]
  exact ⟨x_add hδ (h.1.smooth n m),(xNorm_add_le hδ (h.1.smooth n m)).trans (add_le_add hδN hUN)⟩

/-- The free charge labels have bounded weights at every order. The
gradient uses the energy coordinate and therefore only a positive weight. -/
theorem FittedEndpoint.weights (h : FittedEndpoint e d L b y grad F)
    (hr : Canonical.ReturnWave e d r) (hb : Tendsto b atTop (𝓝[≠] 0)) (m : ℕ) :
    ∃ M ≥ (0:ℝ), ∀ᶠ n in atTop,
      Amplitude (toAmp c ((b n ^ 2)⁻¹ • y n)) ∧
      X (m+2) ((b n ^ 2)⁻¹ • grad n) ∧ xNorm (m+2) ((b n ^ 2)⁻¹ • grad n) ≤ M ∧
      ∀ i, Amplitude (weightAmp (labelWeight (m+1)) (freeChargeLabel c (b n) (y n) i)) ∧
        normAmp (weightAmp (labelWeight (m+1)) (freeChargeLabel c (b n) (y n) i)) ≤ M := by
  obtain ⟨hU,hY⟩ := h.1.limits hr hb
  obtain ⟨A,_,hW⟩ := fittedEndpoint_free_weightBounds c _ hr.1 hr.2.1 hU
    (fun i => Eventually.of_forall (h.1.difference hr (i+1))) (fun i => hY (i+1))
  obtain ⟨B,hB,hG⟩ := h.gradient hr hb (m+2)
  refine ⟨max (A m) B, hB.trans (le_max_right _ _), ?_⟩
  filter_upwards [hW m,hU.2.1,hG] with n hW hg ⟨hG,hN⟩
  exact ⟨hg,hG,hN.trans (le_max_right _ _), fun i =>
    ⟨(hW i).1,(hW i).2.trans (le_max_left _ _)⟩⟩

end QG.Scalar.Dynamics.Radiation
