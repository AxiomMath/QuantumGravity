import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadRoundEstimate
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadMotionRapid

/-! Transfer a broad comparison through a rapid high-energy replacement. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Rapid agreement on the incident high-energy columns preserves the
broad comparison between the original entrance and exit frames. -/
theorem broad_round_transfer {c : Constants} {L : ℕ → ℝ} {x y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L (fun n => toEnergy c (x n)))
    (hd : ∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ L n * xNorm 0 (toEnergy c (x n))^2)
    (U V : ℕ → Unitary completedHilbert completedHilbert)
    (hDiff : ∀ p > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ n, ∀ A > (0:ℝ), ∀ z,
      (base c).F.energy.P (Ioi A) z = z →
      ‖U n z - V n z‖ ≤ (1+A)^(-p) * (C*|L n|) * ‖z‖)
    (h : BroadTransfer (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L y) V) :
    BroadTransfer (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L y) U := by
  let W (n : ℕ) := (U n).trans (V n).symm
  have hMotion : BroadMotion (base c) completedSectors L
      (broadFrameLabel c L x) (broadFrameLabel c L x) W := by
    apply broadMotion_of_rapid hL
    intro φ hφ R D v hv p hp
    have hEstimate := broad_round_estimate (x := x ∘ φ) (hL.comp hφ) (hy.comp hφ)
      (hφ.eventually hd) hv (U ∘ φ) (V ∘ φ) (by
        intro k hk
        obtain ⟨C,hC,hPrice⟩ := hDiff k hk
        exact ⟨C,hC,fun n => hPrice (φ n)⟩) p hp
    filter_upwards [hEstimate] with n hn
    intro z
    calc
      ‖W (φ n) z - z‖ = ‖V (φ n) (W (φ n) z - z)‖ := ((V (φ n)).norm_map _).symm
      _ = ‖U (φ n) z - V (φ n) z‖ := by
        simp only [map_sub,W,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]
      _ ≤ _ := hn
  refine (BroadTransfer.trans hL hMotion.1 h).congr EventuallyEq.rfl EventuallyEq.rfl ?_
  exact .of_forall fun n z => by
    change V n ((V n).symm (U n z)) = U n z
    exact (V n).apply_symm_apply (U n z)

end QG.Scalar.Dynamics.Radiation
