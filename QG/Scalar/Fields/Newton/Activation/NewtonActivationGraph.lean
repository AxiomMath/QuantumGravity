import QG.Scalar.Fields.Newton.Profiles.NewtonCarrierBands
import QG.Scalar.Fields.Newton.Activation.NewtonActivation

/-! Substituting the smooth activation on both sides of each ordinary shell. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral
open Canonical.CellRegion (scale)

set_option autoImplicit false

private theorem activation_comparison {H : Hilbert} {X Y : Op H} {u y : H.E} {B : ℝ}
    (hX : ‖X‖ ≤ B) (hY : ‖Y‖ ≤ B) (hEq : X y = Y y) :
    ‖X u - Y u‖ ≤ 2 * B * ‖u - y‖ := by
  rw [show X u - Y u = X (u-y) - Y (u-y) by rw [map_sub,map_sub,hEq]; abel]
  refine (norm_sub_le _ _).trans ?_
  rw [two_mul,add_mul]
  exact add_le_add ((X.le_opNorm _).trans (mul_le_mul_of_nonneg_right hX (norm_nonneg _)))
    ((Y.le_opNorm _).trans (mul_le_mul_of_nonneg_right hY (norm_nonneg _)))

set_option maxHeartbeats 1200000 in
/-- The order-sixteen graph pays the two sharp window tests and the
occupation floor for both placements of the mass gate, uniformly in
its index, cutoff and strong profile. -/
theorem newton_activation_graph {c : Constants} {x : Realized c}
    {M : UpperMesh} (d : Design c M) (F : CellRegion.Profiles)
    {a : ℝ} (ha : 0 < a) (start : ℝ)
    (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    {P : Set Amp} (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' P)) :
    ∃ r > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P, ∀ {f : Amp},
      Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ r →
      Amplitude f → (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
      ∀ {v z : x.H.E}, Graph ((S.fock c.hbar).energy.power 16) v z →
        let u := S.scaling L (S.displacement (L • f) v)
        ∀ (i : ℕ) {zeta : ℝ → ℝ} (hzeta : Measurable zeta) {σ : ℝ},
          0 < σ → σ ≤ c.mass * a / 16 → ∀ {cut : Space3 → ℝ} (hcut : Measurable cut),
            let S₀ := QG.Scalar.Laboratory.faceFockSectors x.F
            let G := movingOrderedWait_strongGuard S₀ d F a start i zeta hzeta
            let G' := newtonActivation S₀ d F a i zeta hzeta
            let D := movingOrderedWaitMassGate x i σ hcut (movingOrderedWaitTaylorMassProfile c a)
              movingOrderedWaitHardCapProfile
            ‖(D*G) u - (D*G') u‖ ≤ (L^9)⁻¹ * ‖z‖ ∧
            ‖(G*D) u - (G'*D) u‖ ≤ (L^9)⁻¹ * ‖z‖ := by
  obtain ⟨r,hr,hBands⟩ := newton_carrier_bands (c := c) S d.windows start hP hCompact
  refine ⟨r,hr,?_⟩
  filter_upwards [hBands, eventually_ge_atTop (2*(2/a)), eventually_gt_atTop (0:ℝ)]
    with L hBand hLarge hL
  intro p hp f hE hClose hf hfW h₁₇ v z hz u i zeta hzeta σ hσ hστ cut hcut S₀ G G' D
  obtain ⟨y,hy,hSupport⟩ := hBand p hp hE hClose hf hfW h₁₇ hz
  obtain ⟨hR,hLeft⟩ := newtonActivation_massGate_eq x d F ha start i zeta hzeta
    hσ hστ hcut y (by rw [hFree]; exact hSupport)
  have hG : ‖G‖ ≤ 1 := movingOrderedWait_strongGuard_norm S₀ d F a start i zeta hzeta
  have hG' : ‖G'‖ ≤ 1 := newtonActivation_norm S₀ d F a i zeta hzeta
  have hD : ‖D‖ ≤ 2/a := (movingOrderedWaitTaylorMassGate_spec x i ha hσ hστ hcut).2.1
  have hPrice : 2*(2/a)*‖u-y‖ ≤ (L^9)⁻¹ * ‖z‖ := by
    refine (mul_le_mul hLarge hy (norm_nonneg _) hL.le).trans_eq ?_
    field_simp
  have hNorm {T : Op x.H} (hT : ‖T‖ ≤ 1) : ‖D*T‖ ≤ 2/a ∧ ‖T*D‖ ≤ 2/a :=
    ⟨(norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hT).trans hD),
      (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hT).trans hD)⟩
  exact ⟨(activation_comparison (hNorm hG).1 (hNorm hG').1 hR).trans hPrice,
    (activation_comparison (hNorm hG).2 (hNorm hG').2 hLeft).trans hPrice⟩

end QG.Scalar.Fields
