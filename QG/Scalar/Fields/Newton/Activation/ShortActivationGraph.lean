import QG.Scalar.Fields.Newton.Activation.ShortOccupied
import QG.Scalar.Fields.Newton.Activation.NewtonActivationGraph

/-! Substituting the smooth activation on both sides of each ordinary shell. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral
open Canonical.CellRegion (scale)

set_option autoImplicit false

open private activation_comparison from QG.Scalar.Fields.Newton.Activation.NewtonActivationGraph

set_option maxHeartbeats 1200000 in
/-- A free-energy graph of the requested order pays the two sharp window tests and the
occupation floor for both placements of the mass gate, uniformly in
its index, cutoff and strong profile. -/
theorem short_activation_graph {c : Constants} {x : Realized c} (q : ℕ)
    {M : UpperMesh} (d : Design c M) (F : CellRegion.Profiles)
    {a : ℝ} (ha : 0 < a) (start : ℝ)
    (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    {P : Set Amp} (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' P)) :
    let n : ℕ := 4*(q+2+4)
    ∃ r > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P, ∀ {f : Amp},
      Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ r →
      Amplitude f → (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      normAmp (weightAmp (labelWeight (n+1)) f) ≤ L^(1/4:ℝ) →
      ∀ {v z : x.H.E}, Graph ((S.fock c.hbar).energy.power n) v z →
        let u := S.scaling L (S.displacement (L • f) v)
        ∀ (i : ℕ) {zeta : ℝ → ℝ} (hzeta : Measurable zeta) {σ : ℝ},
          0 < σ → σ ≤ c.mass * a / 16 → ∀ {cut : Space3 → ℝ} (hcut : Measurable cut),
            let S₀ := QG.Scalar.Laboratory.faceFockSectors x.F
            let G := movingOrderedWait_strongGuard S₀ d F a start i zeta hzeta
            let G' := newtonActivation S₀ d F a i zeta hzeta
            let D := movingOrderedWaitMassGate x i σ hcut (movingOrderedWaitTaylorMassProfile c a)
              movingOrderedWaitHardCapProfile
            ‖(D*G) u - (D*G') u‖ ≤ (L^(q+1))⁻¹ * ‖z‖ ∧
            ‖(G*D) u - (G'*D) u‖ ≤ (L^(q+1))⁻¹ * ‖z‖ := by
  intro n
  obtain ⟨r,hr,hBands⟩ := short_carrier_bands (c := c) S d.windows start hP hCompact (q+2)
  refine ⟨r,hr,?_⟩
  filter_upwards [hBands, eventually_ge_atTop (2*(2/a)), eventually_gt_atTop (0:ℝ)]
    with L hBand hLarge hL
  intro p hp f hE hClose hf hfW hSize v z hz u i zeta hzeta σ hσ hστ cut hcut S₀ G G' D
  obtain ⟨y,hy,hSupport⟩ := hBand p hp hE hClose hf hfW hSize hz
  obtain ⟨hR,hLeft⟩ := newtonActivation_massGate_eq x d F ha start i zeta hzeta
    hσ hστ hcut y (by rw [hFree]; exact hSupport)
  have hG : ‖G‖ ≤ 1 := movingOrderedWait_strongGuard_norm S₀ d F a start i zeta hzeta
  have hG' : ‖G'‖ ≤ 1 := newtonActivation_norm S₀ d F a i zeta hzeta
  have hD : ‖D‖ ≤ 2/a := (movingOrderedWaitTaylorMassGate_spec x i ha hσ hστ hcut).2.1
  have hPrice : 2*(2/a)*‖u-y‖ ≤ (L^(q+1))⁻¹ * ‖z‖ := by
    refine (mul_le_mul hLarge hy (norm_nonneg _) hL.le).trans_eq ?_
    rw [show q+2 = (q+1)+1 by omega, pow_succ, mul_inv_rev, ← mul_assoc, ← mul_assoc L L⁻¹, mul_inv_cancel₀ hL.ne',
      one_mul]
  have hNorm {T : Op x.H} (hT : ‖T‖ ≤ 1) : ‖D*T‖ ≤ 2/a ∧ ‖T*D‖ ≤ 2/a :=
    ⟨(norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hT).trans hD),
      (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hT).trans hD)⟩
  exact ⟨(activation_comparison (hNorm hG).1 (hNorm hG').1 hR).trans hPrice,
    (activation_comparison (hNorm hG).2 (hNorm hG').2 hLeft).trans hPrice⟩

end QG.Scalar.Fields
