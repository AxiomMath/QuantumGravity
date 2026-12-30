import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadInputSquareBand
import QG.Scalar.Dynamics.Radiation.Shares.BroadExcluded

/-! Simultaneous energy and squared-frequency support for small broad entry labels. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Canonical.RadialDelay (energy Windows)
open Scattering.RadialRegistration (base)
open private broad_tail_absorb from QG.Scalar.Dynamics.Radiation.Shares.BroadExcluded

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A single approximating column satisfies both support bounds with a
uniform squared-frequency constant. -/
theorem BroadEntry.square_cut {c : Constants} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hx : BroadEntry c L b x) (W : Windows) (hL : Tendsto L atTop atTop)
    (hb : Tendsto b atTop (𝓝 0)) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (hSmall : ∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5) : ℝ)^(-α)) :
    ∃ K > (0 : ℝ), ∀ {R D : ℕ → ℝ} {v : ℕ → completedHilbert.E},
      BroadInputs (base c) L R D v → ∀ p > (0 : ℝ), ∀ᶠ n in atTop,
        let u : completedHilbert.E :=
          pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
        ∃ z : completedHilbert.E, ‖u-z‖ ≤ L n^(-p)*D n ∧ ‖z‖ ≤ 2*D n ∧
          ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
            energy c k ≤ L n^(101/100 : ℝ) ∧
              (∑ i, frequency c (k i)^2) < K * (W.stage (L n^5) : ℝ)^(-α) := by
  obtain ⟨K, hK, hBand⟩ := hx.square_band W hL hb hα hα' hSmall
  have hy := (hx.labels hL hb W).1
  refine ⟨K, hK, ?_⟩
  intro R D v hv p hp
  have hp' := add_pos hp one_pos
  filter_upwards [hL.eventually_ge_atTop 3, hv.1, hL.eventually (broad_energy_join c),
    hBand hv (p+1) hp', hv.cut completedSectors rfl hL hy.centre (p+1) hp']
    with n hLarge hInput hJoin hSquare hCut
  intro u
  have hL₁ : 1 ≤ L n := (by norm_num : (1 : ℝ) ≤ 3).trans hLarge
  have hD := (norm_nonneg _).trans hInput.2.2
  obtain ⟨w, hw, hSquareSupport⟩ := hSquare
  obtain ⟨e, he, _, _, hEnergy⟩ := hCut
  obtain ⟨z, hz, hSupport⟩ := hJoin (u := u) hw he hEnergy
  have hNear := hz.trans (broad_tail_absorb (zero_lt_one.trans_le hL₁) hLarge hD)
  let U : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n)
  have hUNorm : ‖u‖ ≤ D n := (LinearIsometryEquiv.norm_map U (v n)).trans_le hInput.2.2
  have hNearD : ‖u-z‖ ≤ D n := hNear.trans
    (mul_le_of_le_one_left hD (Real.rpow_le_one_of_one_le_of_nonpos hL₁ (neg_nonpos.mpr hp.le)))
  have hNorm : ‖z‖ ≤ 2*D n := by
    calc
      _ ≤ ‖z-u‖ + ‖u‖ := norm_le_norm_sub_add _ _
      _ ≤ D n + D n := add_le_add (by rwa [norm_sub_rev]) hUNorm
      _ = _ := (two_mul _).symm
  refine ⟨z, hNear, hNorm, fun m => ?_⟩
  filter_upwards [hSupport m, hSquareSupport m] with k hk hkSquare hNonzero
  exact ⟨(hk hNonzero).1, hkSquare (hk hNonzero).2⟩

end QG.Scalar.Dynamics.Radiation
