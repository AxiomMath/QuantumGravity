import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadJoint
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadMotionRapid

/-! Extending the laboratory column price from finite-count energy core columns. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Einstein QG.Spectral
open QG.Scalar.Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- Finite-count energy core columns suffice for the growing-ball estimate
in the laboratory frame. The joint-column estimate is supplied separately. -/
theorem broad_column_price_core {c : Constants} {L : ℕ → ℝ} {a : ℕ → Amp}
    {U V : ℕ → Unitary completedHilbert completedHilbert} (hL : Tendsto L atTop atTop)
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ R D : ℕ → ℝ,
      ∀ v : ℕ → movingEnergyCore (completedSectors.fock c.hbar).energy,
        BroadInputs (base c) (L ∘ φ) R D (fun n => (v n).1) →
        (∀ n, ∃ k, finiteCount (base c) k (v n).1) →
        ∀ ξ > (0:ℝ), ∀ᶠ n in atTop,
          let y := pulseLabFrame (base c) completedSectors (L (φ n)) (a (φ n)) (v n).1
          ‖U (φ n) y - V (φ n) y‖ ≤ L (φ n)^(-93/100+ξ:ℝ)*R n^(3/2:ℝ)*D n)
    (hJoint : ∀ v, JointColumn (completedSectors.jointEnergy c.hbar 1) L v →
      ∀ p > (0:ℝ), ∀ᶠ n in atTop,
        let y := pulseLabFrame (base c) completedSectors (L n) (a n) (v n)
        ‖U n y - V n y‖ ≤ (L n)^(-p)) :
    BroadColumnPrice c L a (fun n y => ‖U n y - V n y‖) := by
  refine ⟨?_, hJoint⟩
  intro φ hφ R D v hv ξ hξ
  have hLφ := hL.comp hφ
  obtain ⟨u, hu, hCount, _, hApprox⟩ := BroadInputs.joint hLφ hv
  have hHalf := half_pos hξ
  have hGrow := ((tendsto_rpow_atTop hHalf).comp hLφ).eventually_ge_atTop 3
  filter_upwards [h φ hφ R D u hu hCount (ξ/2) hHalf,
    hApprox 2 (by norm_num), hv.1, hLφ.eventually_ge_atTop 1, hGrow]
    with n hCore hDistance hInput hLarge hFactor
  let l := L (φ n)
  let J : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors l (a (φ n))
  let x : completedHilbert.E := v n
  let z := (u n).1
  let B := l^(-93/100+ξ/2:ℝ)*R n^(3/2:ℝ)*D n
  have hl₀ : 0 < l := zero_lt_one.trans_le hLarge
  have hD : 0 ≤ D n := (norm_nonneg _).trans hInput.2.2
  have hWeight : 1 ≤ R n^(3/2:ℝ) := Real.one_le_rpow hInput.1 (by norm_num)
  have hB : 0 ≤ B := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hl₀.le _) (zero_le_one.trans hWeight)) hD
  have hClose : ‖x-z‖ ≤ B := calc
    _ ≤ l^(-2:ℝ)*D n := hDistance
    _ ≤ l^(-93/100+ξ/2:ℝ)*D n := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hLarge (by linarith)) hD
    _ ≤ B := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Real.rpow_nonneg hl₀.le _) hWeight) hD
  have hTriangle :
      ‖U (φ n) (J x) - V (φ n) (J x)‖ ≤
        ‖x-z‖ + (‖U (φ n) (J z) - V (φ n) (J z)‖ + ‖x-z‖) := by
    have hBound := (norm_sub_le_norm_sub_add_norm_sub
      (U (φ n) (J x)) (U (φ n) (J z)) (V (φ n) (J x))).trans
        (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub
          (U (φ n) (J z)) (V (φ n) (J z)) (V (φ n) (J x))))
    simpa only [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev z x] using hBound
  calc
    _ ≤ ‖x-z‖ + (‖U (φ n) (J z) - V (φ n) (J z)‖ + ‖x-z‖) := hTriangle
    _ ≤ B + (B + B) := add_le_add hClose (add_le_add hCore hClose)
    _ = 3*B := by ring
    _ ≤ l^(ξ/2)*B := mul_le_mul_of_nonneg_right hFactor hB
    _ = _ := by
      dsimp only [B]
      calc
        _ = (l^(ξ/2) * l^(-93/100+ξ/2:ℝ))*R n^(3/2:ℝ)*D n := by ring
        _ = _ := by
          rw [← Real.rpow_add hl₀, show ξ/2 + (-93/100+ξ/2) = -93/100+ξ by ring]

end QG.Scalar.Dynamics.Radiation
