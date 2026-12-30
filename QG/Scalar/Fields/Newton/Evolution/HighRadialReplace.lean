import QG.Scalar.Fields.Newton.Evolution.HighTemporal
import QG.Scalar.Fields.Newton.Evolution.HighRadial
import QG.Scalar.Fields.Newton.Profiles.HighPulseGraph

/-! Replacement of the fitted temporal graph by the radial energy graph. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base before)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- The radial energy graph is approximated by applying the radial map directly
to the fitted first-coordinate graph of the pulsed laboratory column. -/
theorem high_radial_replace {c : Constants} {σ : Comparison completedHilbert}
    {pack : Packets (before c σ)} {A : CollisionData} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F) {L a R : ℕ → ℝ} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : QG.Scalar.Dynamics.Einstein.OrbitLabels c L y) (hI : BroadIntervals c R₀.d.windows L y)
    (hGap : ∀ᶠ n in atTop, ‖L n • flux (y n)‖ + 2*(L n)^(9/10:ℝ) ≤ a n)
    (hPrice : ∀ᶠ n in atTop, |a n| ≤ (L n)^2)
    (step :
      let V (n : ℕ) :=
        (pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))).trans R₀.pulse.apply
      ∀ (D : ℕ → ℝ) (v : ℕ → completedHilbert.E), BroadInputs (base c) L R D v → ∀ k : ℕ,
        ∃ w : ℕ → completedHilbert.E, BroadInputs (base c) L R (fun n => (L n)^(1/2:ℝ)*D n) w ∧
          ∀ᶠ n in atTop, ∃ g, Graph (R₀.upper.fit.flat.mult fun p => (p.1 : ℂ)) (V n (v n)) g ∧
            ‖(g - a n • V n (v n)) - V n (w n)‖ ≤ ((L n)^k)⁻¹*D n)
    (D : ℕ → ℝ) (v : ℕ → completedHilbert.E) (hv : BroadInputs (base c) L R D v) (k : ℕ) :
    ∀ᶠ n in atTop,
      let u : (before c σ).H.E := pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      ∀ g, Graph (R₀.upper.fit.flat.mult fun p => (p.1 : ℂ)) (R₀.pulse.apply u) g →
        ∃ z, Graph (before c σ).F.energy.operator (F.radial u) z ∧
          ‖z - F.radial g‖ ≤ ((L n)^k)⁻¹*D n := by
  let V (n : ℕ) : Unitary completedHilbert completedHilbert :=
    (pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))).trans R₀.pulse.apply
  let P := R₀.pulse.apply
  obtain ⟨w, hw, hStep⟩ := step D v hv (k+4)
  filter_upwards [hStep, high_temporal_cut R₀.upper.fit.flat V hL step D v hv (k+2),
    high_radial_graph R₀ hL hy hv (k+1), high_pulse_graph R₀ hL hy hI hv (k+4),
    high_pulse_graph R₀ hL hy hI hw (k+4), hGap, hPrice, hL.eventually_ge_atTop 3, hv.1]
    with n hStep' hCut hRad hIn hOut hGap' hPrice' hThree hR
  intro u g hg
  let l := L n
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 3).trans hThree
  have hl := zero_lt_one.trans_le hl₁
  have hD := (norm_nonneg _).trans hR.2.2
  let d := ‖L n • flux (y n)‖ + (L n)^(9/10:ℝ)
  have hd : d + (L n)^(9/10:ℝ) ≤ a n := by
    dsimp only [d]
    rwa [add_assoc, ← two_mul]
  obtain ⟨hLow, hDistance⟩ := hCut d hd g hg
  obtain ⟨z, hz, hErr⟩ := hRad d le_rfl g hg hLow hDistance
  let δ := (l^(k+4))⁻¹*D n
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  let u' : (before c σ).H.E := pulseLabFrame (base c) completedSectors l (l • toAmp c (y n)) (w n)
  let g₀ := a n • P u + P u'
  obtain ⟨g', hg', hNear⟩ := hStep'
  have hSame : g' = g := graphUnique hg' hg
  have hNear' : ‖g - g₀‖ ≤ δ := by
    change ‖(g' - a n • P u) - P u'‖ ≤ δ at hNear
    rwa [hSame, sub_sub] at hNear
  have hInput : ‖P u-u‖ ≤ δ := hIn.1
  have hOutput : ‖P u'-u'‖ ≤ l^2*δ := by
    have hRaw : ‖P u'-u'‖ ≤ (l^(k+4))⁻¹ * (l^(1/2:ℝ)*D n) := hOut.1
    refine hRaw.trans ?_
    calc
      _ = l^(1/2:ℝ)*δ := by dsimp only [δ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le hl₁ (by norm_num : (1/2:ℝ) ≤ 2)).trans_eq (Real.rpow_two _)) hδ
  have hBack : P.symm g₀ = a n • u + u' := by
    dsimp only [g₀]
    rw [map_add, map_real_smul P.symm P.symm.continuous, P.symm_apply_apply, P.symm_apply_apply]
  have hBackNorm : ‖P.symm g₀ - g₀‖ ≤ l^2*δ + l^2*δ := by
    rw [hBack]
    change ‖(a n • u + u') - (a n • P u + P u')‖ ≤ _
    rw [add_sub_add_comm, ← smul_sub]
    refine (norm_add_le _ _).trans (add_le_add ?_ (by rwa [norm_sub_rev]))
    rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
    exact mul_le_mul hPrice' hInput (norm_nonneg _) (sq_nonneg l)
  have hPow : 2 ≤ l^2 := (by norm_num : (2:ℝ) ≤ 3^2).trans (pow_le_pow_left₀ (by norm_num) hThree 2)
  have hCancel : ‖P.symm g - g‖ ≤ (l^(k+1))⁻¹*D n := calc
    _ ≤ ‖P.symm g - P.symm g₀‖ + (‖P.symm g₀ - g₀‖ + ‖g₀ - g‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ (P.symm g₀) _).trans
        (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ g₀ _))
    _ ≤ δ + ((l^2*δ + l^2*δ) + δ) :=
      add_le_add (by rwa [← map_sub, P.symm.norm_map]) (add_le_add hBackNorm (by rwa [norm_sub_rev]))
    _ = 2*δ + 2*(l^2*δ) := by ring
    _ ≤ l^2*δ + 2*(l^2*δ) := add_le_add (mul_le_mul_of_nonneg_right hPow hδ) le_rfl
    _ = 3*(l^2*δ) := by ring
    _ ≤ l*(l^2*δ) := mul_le_mul_of_nonneg_right hThree (by positivity)
    _ = _ := by
      dsimp only [δ]
      rw [show k+4 = (k+1)+3 by omega, pow_add]
      field_simp [hl.ne']
  have hTransport : ‖F.radial (P.symm g) - F.radial g‖ ≤ (l^(k+1))⁻¹*D n := by
    rwa [← map_sub, F.radial.norm_map]
  refine ⟨z, hz, ?_⟩
  calc
    _ ≤ ‖z - F.radial (P.symm g)‖ + ‖F.radial (P.symm g) - F.radial g‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (l^(k+1))⁻¹*D n + (l^(k+1))⁻¹*D n := add_le_add hErr hTransport
    _ = 2 * ((l^(k+1))⁻¹*D n) := by ring
    _ ≤ l * ((l^(k+1))⁻¹*D n) := mul_le_mul_of_nonneg_right
      ((by norm_num : (2:ℝ) ≤ 3).trans hThree) (by positivity)
    _ = _ := by
      change l * ((l^(k+1))⁻¹*D n) = (l^k)⁻¹*D n
      rw [pow_succ]
      field_simp [hl.ne']

end QG.Scalar.Fields
