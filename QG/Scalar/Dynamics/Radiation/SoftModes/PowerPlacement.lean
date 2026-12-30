import QG.Scalar.Dynamics.Radiation.SoftModes.PowerPlacementCap
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPlacement
import QG.Scalar.Dynamics.Radiation.SoftModes.PowerComparison

/-! Transport through the two physical placements at a power-small centre. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {W : Canonical.RadialDelay.Windows}
    {L b : ℕ → ℝ}

/-- The leading placement is the identity, with one phase on all
incident bands. The graph is estimated on the actual output. -/
theorem PowerPlacementFix.transfer (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {U : Unitary x.H x.H} (hU : GraphControl x.F.energy U) (h : PowerPlacementFix x W U)
    (hL : Tendsto L atTop atTop) {M : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {a : ℕ → Amp}
    (hPos : ∀ᶠ n in atTop, ∃ y, MovingPowerCentre c (L n) M δ y ∧ a n = L n • toAmp c y) :
    PowerTransfer x S L b a a (fun _ => U) (fun _ => LinearIsometryEquiv.refl ℂ x.H.E) := by
  have hStep := movingPlacement_reached_graph_at S hF U hU M
    (fun l y => xNorm 1 y ≤ l^(-δ)) (by
      intro j
      filter_upwards [h.rapid S hF M hδ j] with l hl
      intro y hy hY hA hNorm
      exact hl (y := y) ⟨hy,hA,hY,hNorm⟩)
  have hScale (l : ℝ) : x.F.scaling l = S.scaling l := by rw [hF]; rfl
  constructor
  · intro m _ ξ hξ
    obtain ⟨k,hk,hBound⟩ := hStep m 0
    refine ⟨k,hk,?_⟩
    filter_upwards [hL.eventually hBound,hPos,
      ((tendsto_rpow_atTop hξ).comp hL).eventually_ge_atTop 3] with n hBound hp hGrow
    intro R hR hRange v B hv hTop
    obtain ⟨y,hy,ha⟩ := hp
    obtain ⟨z,hz,hzN⟩ := (hBound hy.smooth hy.bound hy.amplitude hy.small hR hRange hv hTop).2
    simp only [LinearIsometryEquiv.trans_apply,pulseLabFrame,hScale,ha]
    have hB₀ := (norm_nonneg _).trans hv
    refine ⟨z,hz,hzN.trans ?_⟩
    change 3 ≤ (L n)^ξ at hGrow
    gcongr
  · obtain ⟨k,hk,hBound⟩ := hStep 1 1
    refine ⟨fun _ => 0, fun ξ hξ => ⟨k,hk,?_⟩⟩
    filter_upwards [hL.eventually hBound,hPos,hL.eventually_ge_atTop 1] with n hn hp hl
    intro R hR hRange v B hv hTop
    obtain ⟨y,hy,ha⟩ := hp
    have hR' := hRange.trans (Real.rpow_le_rpow_of_exponent_le hl
      (show (1/100:ℝ) ≤ 9/10 by norm_num))
    obtain ⟨z,hz,hzN⟩ := (hn hy.smooth hy.bound hy.amplitude hy.small hR hR' hv hTop).1
    rw [Nat.cast_one,Real.rpow_neg_one] at hzN
    have hB : 0 ≤ B := (norm_nonneg _).trans hv
    have hR₀ := zero_le_one.trans hR
    have hl₀ := zero_lt_one.trans_le hl
    have hSlack : (L n)⁻¹ ≤ (L n)^ξ*(|b n| * R+(L n)⁻¹) :=
      (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) hR₀)).trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hl hξ.le))
    simp only [cis,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_smul,
      LinearIsometryEquiv.trans_apply,pulseLabFrame,hScale,ha]
    exact (powerExpansive (freeOrbit x.F c.quantum).positive (Nat.cast_nonneg _) hz).trans
      (hzN.trans (mul_le_mul_of_nonneg_right hSlack hB))

end QG.Scalar.Dynamics.Radiation
