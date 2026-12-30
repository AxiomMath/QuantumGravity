import QG.Scalar.Dynamics.Radiation.ThinShells.BroadThinEdge
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadThinDilation
import QG.Scalar.Fields.Newton.Spin.NewtonShellStrong

/-! The two physical edge tests after the pullback to a retained shell. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering QG.Scalar.Laboratory
open Canonical.CellRegion
open QG.Scalar.Geometry (coordinates_norm_le_xNorm dilatedEnergy)
open QG.Scalar.Geometry.Dirichlet (freeSpace)
open private shell_energy from QG.Scalar.Fields.Newton.Spin.NewtonWickLimit

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Choose this upper cap before selecting any trial widths. -/
def broadThinCap (c : Constants) : ℝ :=
  ((broad_thin_edge c).choose / (1 + 3 * Real.sqrt c.mass)) ^ 2

theorem broadThinCap_pos (c : Constants) : 0 < broadThinCap c := by
  obtain ⟨_,_,hr,_⟩ := (broad_thin_edge c).choose_spec
  unfold broadThinCap
  positivity

private theorem thin_cap {c : Constants} {a : ℝ} (hcap : a ≤ broadThinCap c) :
    3 * Real.sqrt (c.mass * a) ≤ (broad_thin_edge c).choose ∧
    ∀ j, trialOrderedStageBeta a j ≤ (broad_thin_edge c).choose := by
  obtain ⟨_,_,hr,_⟩ := (broad_thin_edge c).choose_spec
  have h := Real.sqrt_le_sqrt hcap
  unfold broadThinCap at h
  rw [Real.sqrt_sq (by positivity)] at h
  have h' := (le_div_iff₀' (by positivity : 0 < 1 + 3 * Real.sqrt c.mass)).mp h
  rw [Real.sqrt_mul (show 0 ≤ c.mass from Real.sqrt_nonneg _),← mul_assoc]
  refine ⟨(mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (Real.sqrt_nonneg _)).trans h',fun j => ?_⟩
  have hexp : Real.exp (-(j:ℝ)/2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hexp).trans
    ((le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_add_of_nonneg_right (by positivity))).trans h')

/-- The volume gain after dilation is exactly the inverse scale
ratio. On a retained shell the ratio is at least one. -/
theorem broad_thin_shell {c : Constants} {a : ℝ} (ha : 0 < a) (hcap : a ≤ broadThinCap c) :
    ∃ B C : ℝ, 0 < C ∧ ∀ (b ℓ : ℕ → ℝ) (j : ℕ), 3 ≤ j → 1 ≤ b j → b j ≤ (j:ℝ)^18 →
    1 ≤ ℓ j → ∀ {L r : ℝ}, 0 < L → 0 < r → 1 ≤ L/r →
    ∀ {g : ℝ → Amp}, (∀ t, Amplitude (g t) ∧ X 2 (toEnergy c (g t))) →
      xNorm 2 (toEnergy c (g 0)) ≤ Real.sqrt (c.mass*a)/4 →
      movingOrderedWaitTaylorMassProfile c a (L/r * normAmp (toEnergy c (g 0))^2) ≠ 0 →
      ∀ {S : Set Space3}, MeasurableSet S → volume S < ⊤ →
      ∀ {v : Amp}, X 2 v → normAmp v ≤ 1 → (∀ k ∉ S, v k = 0) →
      HasDerivAt (fun t => newtonPoint (toEnergy c (g t))) (newtonPoint v) 0 →
      ∀ {q : ℝ}, 1 ≤ q →
        BroadThinRaw B (C * (ℓ j * Real.sqrt (ℓ j)) * Real.sqrt (volume.real S))
          (fun t => newtonWickValues c a b ℓ j (newtonShellLabel (g t) L r) q) := by
  obtain ⟨B,C,_,_,hC,edge⟩ := (broad_thin_edge c).choose_spec
  obtain ⟨hR,hβ⟩ := thin_cap hcap
  refine ⟨B,C,hC,?_⟩
  intro b ℓ j hj hb₁ hbj hℓ L r hL hr hRatio g hg hSmall hMass S hS hVol v hv hn hs hd q hq
  have hb := zero_lt_one.trans_le hb₁
  have hℓ₀ := zero_lt_one.trans_le hℓ
  let s := L/r
  have hScale : 0 < s := div_pos hL hr
  let y := dilatedEnergy s (toEnergy c (g 0))
  let u := dilatedEnergy s v
  let D := newtonPhaseDilation hScale
  let z := fun t => D (newtonPoint (toEnergy c (g t)))
  have hY : X 2 y ∧ xNorm 2 y ≤ 3 * Real.sqrt (c.mass*a) := by
    simpa only [shell_energy c _ hL hr] using
      newton_shell_strong ha hL hr (hg 0).1 (hg 0).2 hSmall hMass
  have hx : ‖newtonPoint y‖ ≤ (broad_thin_edge c).choose := by
    rw [newton_point_eq hY.1]
    exact (coordinates_norm_le_xNorm hY.1).trans (hY.2.trans hR)
  obtain ⟨hT,hFin,hu,hSupp,hGain⟩ := broad_thin_dilation hScale hS hVol hv hs
  have hz : z 0 = newtonPoint y := by
    unfold z D
    rw [newton_point_eq (hg 0).2,newtonPhaseDilation_apply,newton_point_eq hY.1]
  have hz' : HasDerivAt z (newtonPoint u) 0 := by
    have hEq : D (newtonPoint v) = newtonPoint u := by
      unfold D
      rw [newton_point_eq hv,newtonPhaseDilation_apply,newton_point_eq hu]
    have hDeriv : HasDerivAt z (D (newtonPoint v)) 0 := D.hasFDerivAt.comp_hasDerivAt 0 hd
    rwa [hEq] at hDeriv
  have hEdge := edge hj hb hbj hℓ₀ hb₁ hℓ hq
    (by unfold trialOrderedStageBeta; positivity) (hβ j) hT hFin hY.1 hx hu hSupp hz hz'
  have hEq : (fun t => newtonWickValues c a b ℓ j (newtonShellLabel (g t) L r) q) =
      (fun t => newtonPhysicalEdge c a hj hb hbj hℓ₀ (z t) q) := by
    funext t
    unfold z D
    rw [newton_physical_shell c a hj b ℓ hb hbj hℓ hL hr (hg t).1 (hg t).2,
      newton_point_eq (hg t).2]
  let T := (fun k : Space3 => s • k) ⁻¹' S
  have hp : C * (ℓ j * Real.sqrt (ℓ j)) * Real.sqrt (volume.real T) * normAmp u ≤
      C * (ℓ j * Real.sqrt (ℓ j)) * Real.sqrt (volume.real S) := by
    rw [mul_assoc,show Real.sqrt (volume.real T) * normAmp u = _ from hGain]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (inv_le_one_of_one_le₀ hRatio)).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hn))
      (by positivity)
  rw [hEq]
  exact ⟨hEdge.mass.mono hp,hEdge.unit,hEdge.unitSlope.mono hp,
    hEdge.reserve,hEdge.reserveSlope.mono hp⟩

end QG.Scalar.Dynamics.Radiation
