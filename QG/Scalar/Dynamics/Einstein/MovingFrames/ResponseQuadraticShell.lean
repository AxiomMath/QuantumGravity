import QG.Scalar.Dynamics.Radiation.Profiles.BroadTaylorRow
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadQuadraticScale
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadCore

/-! The exact quadratic shell on an incident energy graph. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering QG.Spectral Radiation

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

/-- The comoving quadratic shell costs one incident radius times its
weighted shell price, with three extra input orders. -/
theorem response_quadratic_shell {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {l R D : ℝ} (hl : 1 ≤ l), 1 ≤ R → R ≤ l →
      ∀ i : ℕ, ∀ {f : Amp} (hf : Amplitude f),
        Amplitude (weightAmp (softConcentrationWeight c 255) (dilate l (l • f))) →
        let E := (completedSectors.fock c.hbar).energy
        ∀ v : movingEnergyCore E, ‖v.1‖ ≤ D →
          E.graphBound ((m+3 : ℕ) : ℝ) v.1 (2*D*R^(m+3)) →
          E.graphBound m ((completedSectors.scaling l).symm
            (newtonCubicQuadratic C w i hl hf (newtonCubicScaled c hl v)))
            (K * (pulseShellCost w i (dilate l (l • f)) * (1+l/idealColourCutRadius w i)^m *
              (1+idealColourCutRadius w i/l)) * (D*R^(m+1))) := by
  obtain ⟨J, hJ, hQuadratic⟩ := broad_quadratic_scale C w
  let A : ℝ := 3 * 2^(m+3)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨2 * J m * A, by positivity [hJ m], ?_⟩
  intro l R D hl hR hRl i f hf hWeight E v hv hvGraph
  let r := idealColourCutRadius w i
  let X := max R (l/r)
  let cost := pulseShellCost w i (dilate l (l • f))
  have hl₀ := zero_lt_one.trans_le hl
  have hR₀ := zero_le_one.trans hR
  have hr := idealColourCut_radius_one w i
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hRX : R ≤ X := le_max_left _ _
  have hX := hR.trans hRX
  have hX₀ := zero_lt_one.trans_le hX
  have hXl : X ≤ l := max_le hRl (div_le_self hl₀.le hr)
  have hlX : 1 ≤ l/X := (one_le_div hX₀).mpr hXl
  have hRadius : l/X ≤ r := by
    rw [div_le_iff₀ hX₀, mul_comm r X]
    exact (div_le_iff₀ hr₀).mp (le_max_right R (l/r))
  have hCost : 0 ≤ cost := pulseShellCost_nonnegative w i _
  have hD := (norm_nonneg _).trans hv
  obtain ⟨Q, hQ, hBound⟩ := hQuadratic hl hX hlX i hRadius hf hWeight
  have hInput := broad_core_scale c (m+3) hR hRX v hv hvGraph
  have hAct := broad_graph_apply hX (hBound m) v
  have hCoefficient : 0 ≤ J m * (cost * (1+r/(l/X))) :=
    mul_nonneg (hJ m) (mul_nonneg hCost
      (add_nonneg zero_le_one (div_nonneg hr₀.le (zero_le_one.trans hlX))))
  have hGraph := broad_core_unscale c m hX (Q v)
    (hAct.trans (mul_le_mul_of_nonneg_left hInput hCoefficient))
  rw [hQ v] at hGraph
  have hXPrice : X ≤ R*(1+l/r) := by
    apply max_le
    · exact le_mul_of_one_le_right hR₀ (le_add_of_nonneg_right (div_nonneg hl₀.le hr₀.le))
    · exact (le_add_of_nonneg_left zero_le_one : l/r ≤ 1+l/r).trans
        (le_mul_of_one_le_left (by positivity) hR)
  have hRatioPrice : 1+r/(l/X) ≤ 2*R*(1+r/l) := by
    have hCross : r/l * (l/r) = 1 := by
      rw [div_mul_div_comm, mul_comm l r, div_self (mul_ne_zero hr₀.ne' hl₀.ne')]
    have hOne : 1 ≤ R*(1+r/l) :=
      one_le_mul_of_one_le_of_one_le hR (le_add_of_nonneg_right (div_nonneg hr₀.le hl₀.le))
    calc
      _ = 1+r/l*X := by rw [div_div_eq_mul_div, div_mul_eq_mul_div]
      _ ≤ 1+r/l*(R*(1+l/r)) := add_le_add_right
        (mul_le_mul_of_nonneg_left hXPrice (div_nonneg hr₀.le hl₀.le)) 1
      _ = 1+R*(1+r/l) := by rw [mul_left_comm (r/l) R, mul_add, mul_one, hCross, add_comm (r/l) 1]
      _ ≤ _ := by
        rw [show 2*R*(1+r/l) = R*(1+r/l)+R*(1+r/l) by ring]
        exact add_le_add_left hOne _
  obtain ⟨y, hy, hyNorm⟩ := hGraph
  refine ⟨y, hy, hyNorm.trans ?_⟩
  change J m * (cost * (1+r/(l/X))) * (A*D) * X^m ≤
    (2*J m*A) * (cost*(1+l/r)^m*(1+r/l)) * (D*R^(m+1))
  calc
    _ = J m * cost * (A*D) * ((1+r/(l/X))*X^m) := by ring
    _ ≤ J m * cost * (A*D) * ((2*R*(1+r/l))*(R*(1+l/r))^m) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hRatioPrice (pow_le_pow_left₀ hX₀.le hXPrice m)
          (pow_nonneg hX₀.le _)
          (mul_nonneg (mul_nonneg (by norm_num) hR₀) (add_nonneg zero_le_one
            (div_nonneg hr₀.le hl₀.le))))
        (mul_nonneg (mul_nonneg (hJ m) hCost) (mul_nonneg hA hD))
    _ = _ := by rw [mul_pow, pow_succ R m]; ring

end QG.Scalar.Dynamics.Einstein
