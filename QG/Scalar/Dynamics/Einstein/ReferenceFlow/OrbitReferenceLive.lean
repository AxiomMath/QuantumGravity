import QG.Scalar.Fields.Newton.Evolution.HighLiveShell
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceInterval

/-! One incident list and a common scale interval along the signed reference. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields QG.Scalar.Laboratory
open Canonical.CellRegion (scale)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The incident list remains live throughout the signed reference,
with late indices and uniformly bounded dilation ratios. -/
theorem orbit_reference_live {c : Constants} {a r T : ℝ} {u : Amp} {q : ℝ → Amp}
    (ref : OrbitReference c a r T u q) (ha : 0 < a) (hr : r ≤ newtonPhaseRadius c a)
    {L d : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (hd : Tendsto d atTop (𝓝 (normAmp (newtonStrongCentre c u)^2))) :
    ∃ R ≥ (1 : ℝ), ∀ N : ℕ, ∀ᶠ n in atTop,
      0 < L n*d n ∧ ∀ B, HighLive (c.mass*a) (L n*d n) B → ∀ s, |s| ≤ T →
        let e := normAmp (q s)^2
        0 < e ∧ 2*(c.mass*a) < L n*e ∧
          L n*e ∈ Icc (31/32*(L n*d n)) (33/32*(L n*d n)) ∧
          ∀ i ∈ B, N ≤ i ∧ L n/scale i ∈ Icc 1 R := by
  let d₀ := normAmp (newtonStrongCentre c u)^2
  let lo := (127/128 : ℝ)*d₀
  let hi := (129/128 : ℝ)*d₀
  let m := c.mass*a
  have hd₀ : 0 < d₀ := ref.positive
  have hlo : 0 < lo := by dsimp only [lo]; positivity
  have hm : 0 < m := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) ha
  have hIncidentLo : ∀ᶠ n in atTop, lo ≤ d n :=
    (hd.eventually_const_lt (show lo < d₀ by
      change (127/128 : ℝ)*d₀ < d₀
      linarith only [hd₀])).mono fun _ h => h.le
  have hIncidentHi : ∀ᶠ n in atTop, d n ≤ hi :=
    hd.eventually_le_const (by change d₀ < (129/128 : ℝ)*d₀; linarith only [hd₀])
  refine ⟨max 1 (2*m/lo), le_max_left _ _, ?_⟩
  intro N
  let cutoff := max (2*m + 1) (2*(m*scale N))
  filter_upwards [hIncidentLo, hIncidentHi, hL.eventually_ge_atTop (cutoff/lo)]
    with n hdnLo hdnHi hLate
  have hScaledD : 0 < L n*d n := mul_pos (hl n) (hlo.trans_le hdnLo)
  refine ⟨hScaledD, ?_⟩
  intro B hB s hs e
  have he : e ∈ Icc lo hi := ref.collar s hs
  have hEPos := hlo.trans_le he.1
  have hCap : e ≤ m/4 := by
    have hRad := (newton_phase_radius_pos c ha).le
    apply newton_phase_energy_upper ha (ref.orbit.smooth s hs 2)
    exact (ref.orbit.small s hs).trans
      ((div_le_div_of_nonneg_right hr (by norm_num)).trans (half_le_self hRad))
  have hLarge : cutoff ≤ L n*e := ((div_le_iff₀ hlo).mp hLate).trans
    (mul_le_mul_of_nonneg_left he.1 (hl n).le)
  have hStrict : 2*m < L n*e :=
    (by linarith : 2*m < 2*m + 1).trans_le ((le_max_left _ _).trans hLarge)
  have hCollar : L n*e ∈ Icc (31/32*(L n*d n)) (33/32*(L n*d n)) := by
    have hLower : 31/32*d n ≤ e := by
      dsimp only [lo, hi] at hdnHi he
      linarith only [hdnHi, he.1, hd₀]
    have hUpper : e ≤ 33/32*d n := by
      dsimp only [lo, hi] at hdnLo he
      linarith only [hdnLo, he.2, hd₀]
    constructor
    · calc
        _ = L n*(31/32*d n) := by ring
        _ ≤ L n*e := mul_le_mul_of_nonneg_left hLower (hl n).le
    · calc
        _ ≤ L n*(33/32*d n) := mul_le_mul_of_nonneg_left hUpper (hl n).le
        _ = _ := by ring
  refine ⟨hEPos, hStrict, hCollar, ?_⟩
  intro i hiB
  have hLive := (hB.move hScaledD hCollar).1 i hiB
  have hScalePos : 0 < scale i := by unfold scale; positivity
  have hScale : scale N ≤ scale i := by
    apply le_of_mul_le_mul_left _ hm
    have hN : 2*(m*scale N) ≤ L n*e := (le_max_right _ _).trans hLarge
    linarith only [hN, hLive.1]
  refine ⟨(pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hScale, ?_, ?_⟩
  · apply (le_div_iff₀ hScalePos).mpr
    rw [one_mul]
    apply le_of_mul_le_mul_left _ hm
    have hUpper := mul_le_mul_of_nonneg_left hCap (hl n).le
    nlinarith only [hLive.2, hUpper, mul_nonneg hm.le (hl n).le]
  · apply le_trans _ (le_max_right 1 _)
    apply (div_le_div_iff₀ hScalePos hlo).mpr
    have hLower := mul_le_mul_of_nonneg_left he.1 (hl n).le
    linarith only [hLive.1, hLower]

end QG.Scalar.Dynamics.Einstein
