import QG.Scalar.Fields.Newton.Cubic.NewtonConfigOpening
import QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic
import QG.Scalar.Dynamics.Einstein.MarkedWords.Transport
import QG.Scalar.Laboratory.Communication.Probes.PlanePrice

/-! The installed signed Weyl kick on fixed comoving free-energy graphs. -/

noncomputable section
open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Measurements.Laboratory.PlanePrice
open QG.Scalar.Integration.RegisteredQuiet (scaleCost)
open private newtonOpening_centre from QG.Scalar.Fields.Newton.Cubic.NewtonConfigOpening
open private scaleCost_pow_eventually_le from QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption
open private weightAmp_real_smul from QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false

/-- The actual installed kick at a bounded signed strength preserves each
fixed comoving free-energy power with a uniform eventual bound. -/
theorem response_comoving_weyl {c : Constants} {x : Realized c} (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar) (z : Label) (m : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, |t| ≤ 1 → ∀ {v y : x.H.E},
      Graph (x.F.energy.power m) v y →
      let U := QG.Scalar.Dynamics.Einstein.cutEntry x L
      x.F.energy.graphBound m
        (U.symm (w.W (t • dilate L (amplitude c.hbar z)) (U v))) (C * ‖y‖) := by
  let f := amplitude c.hbar z
  let E := (S.fock c.hbar).energy
  let τ : ℝ := -1 / c.hbar
  let j := 2*(m+2)
  let N := normAmp (weightAmp (labelWeight j) f)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hf : Amplitude f := amplitude_valid c.quantum z
  have hfW (k : ℕ) : Amplitude (weightAmp (labelWeight k) f) :=
    weighted_amplitude_valid k c.quantum z
  have hc : 0 < c.hbar := c.quantum
  have hScale := S.energyScale hc
  obtain ⟨K, hK, hQuadratic⟩ := QG.Scalar.Integration.RegisteredQuiet.quadratic_graphControl A S hScale
  obtain ⟨H, hH, hCenter⟩ := newtonOpening_centre A z (m+2)
  obtain ⟨D, hD, hOrdinary⟩ := QG.Scalar.Integration.ordinaryDisplacement_powerPolynomial c.quantum S m
  let R := Real.exp (K m * N * |τ|)
  let P := (1 + D * H + c.hbar * H^2)^m
  have hLog : ∀ᶠ L : ℝ in atTop, scaleCost L ^ j ≤ L := by
    simpa only [mul_one, one_mul, Real.rpow_one] using scaleCost_pow_eventually_le
      (L := 1) (q := 1) (B := 1) one_pos one_pos one_pos j
  refine ⟨max 1 (P*R), le_max_left _ _, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hLog] with L hL hLog
  intro t ht v y hy U
  have hLp := zero_lt_one.trans_le hL
  let b := t / L
  let g := b • f
  let F := responseLargeKickCenterLabel A hLp g
  let Q := responseLargeKickQuadratic A hLp g
  have hbInv : |b| ≤ L⁻¹ := by
    dsimp only [b]
    rw [abs_div, abs_of_pos hLp, ← one_div L]
    exact div_le_div_of_nonneg_right ht hLp.le
  have hb : |b| ≤ 1 := hbInv.trans (inv_le_one_of_one_le₀ hL)
  have hbScale : L * |b| = |t| := by
    dsimp only [b]
    rw [abs_div, abs_of_pos hLp, div_eq_mul_inv]
    calc
      _ = |t| * (L * L⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hLp.ne', mul_one]
  have hg : Amplitude g := line_valid hf b
  have hgW (k : ℕ) : Amplitude (weightAmp (labelWeight k) g) := by
    dsimp only [g]
    rw [weightAmp_real_smul]
    exact line_valid (hfW k) b
  have hCancel : L • g = t • f := by
    dsimp only [g, b]
    rw [smul_smul, mul_comm L, div_mul_cancel₀ _ hLp.ne']
  have hLabel : dilate L (L • g) = t • dilate L f := by
    rw [hCancel]
    exact dilate_smul_amp L (t : ℂ) f
  have hQuadPrice : K m * scaleCost L ^ j * normAmp (weightAmp (labelWeight j) g) * |τ| ≤
      K m * N * |τ| := by
    have hNorm : normAmp (weightAmp (labelWeight j) g) = |b| * N := by
      dsimp only [g, N]
      rw [weightAmp_real_smul, normAmp_real_smul _ (hfW j)]
    have hK₀ : 0 ≤ K m := (hK m).le
    rw [hNorm]
    calc
      _ ≤ K m * L * (L⁻¹ * N) * |τ| := by
        gcongr
      _ = _ := by
        rw [show K m * L * (L⁻¹ * N) = (L * L⁻¹) * (K m * N) by ring,
          mul_inv_cancel₀ hLp.ne', one_mul]
  have hyE : Graph (E.power m) v y := by simpa only [hF, E] using hy
  obtain ⟨q, hq, hqn⟩ := (hQuadratic B hLp hg hgW).action_bound hScale.nonnegative m τ hyE
  have hqBound : ‖q‖ ≤ R * ‖y‖ := hqn.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hQuadPrice) (norm_nonneg _))
  obtain ⟨hFW, hFNorm⟩ := hCenter hLp hb
  have hLFW : Amplitude (weightAmp (labelWeight (m+2)) (L • F)) := by
    rw [weightAmp_real_smul]
    exact line_valid hFW L
  have hLFNorm : normAmp (weightAmp (labelWeight (m+2)) (L • F)) ≤ H := by
    rw [weightAmp_real_smul, normAmp_real_smul _ hFW, abs_of_pos hLp]
    calc
      _ ≤ L * (H * |b|) := mul_le_mul_of_nonneg_left hFNorm hLp.le
      _ = H * |t| := by rw [mul_left_comm, hbScale]
      _ ≤ H := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht hH
  obtain ⟨hFValid, ζ, hζ, hFact⟩ :=
    response_large_first_kick_displaced_center w A S B hx hLp hg
  have hU : U = (S.scaling L).trans x.J := by
    dsimp only [U, QG.Scalar.Dynamics.Einstein.cutEntry]
    rw [hF]
    rfl
  have hExact : U.symm (w.W (t • dilate L f) (U v)) =
      ζ • S.displacement (L • F) (Q.action S B τ v) := by
    have h := hFact v
    rw [hLabel] at h
    simp only [hU, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply, h,
      map_smul, LinearIsometryEquiv.symm_apply_apply, F, Q, τ]
  obtain ⟨p, hp, hpn⟩ := hOrdinary (line_valid hFValid L) hLFW hq
  have hOrdPrice : (1 + D * normAmp (weightAmp (labelWeight (m+2)) (L • F)) +
      c.hbar * normAmp (weightAmp (labelWeight (m+2)) (L • F))^2)^m ≤ P := by
    dsimp only [P]
    have hAmp : 0 ≤ normAmp (weightAmp (labelWeight (m+2)) (L • F)) := Real.sqrt_nonneg _
    exact pow_le_pow_left₀ (by positivity) (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hLFNorm hD.le))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hAmp hLFNorm 2) hc.le)) m
  have hGraph : E.graphBound m (S.displacement (L • F) (Q.action S B τ v)) (P*R*‖y‖) := by
    refine ⟨p, hp, hpn.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul hOrdPrice hqBound (norm_nonneg _) (by dsimp only [P]; positivity)
  have hPhase := bound_smul ζ hGraph
  rw [hζ, one_mul] at hPhase
  change x.F.energy.graphBound m (U.symm (w.W (t • dilate L f) (U v))) _
  rw [hF, hExact]
  exact bound_enlarge hPhase (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end QG.Scalar.Fields
