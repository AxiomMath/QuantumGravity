import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadJoint

/-! Passage from joint core columns to uniform broad comparison. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open QG.Scalar.Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- A norm comparison on joint core sequences yields the uniform comparison
at a finite incident energy graph order. -/
theorem broad_comparison_joint {c : Constants} {L : ℕ → ℝ}
    {U V : ℕ → Unitary completedHilbert completedHilbert}
    (hL : Tendsto L atTop atTop) (hV : BroadTransport (base c) L V)
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ R D : ℕ → ℝ,
      ∀ v : ℕ → movingEnergyCore (completedSectors.fock c.hbar).energy,
        BroadInputs (base c) (L ∘ φ) R D (fun n => (v n).1) →
        (∀ n, ∃ k, finiteCount (base c) k (v n).1) →
        (∀ n m : ℕ, (v n).1 ∈ ((base c).F.number.power m).domain) →
        ∀ ξ > (0 : ℝ), ∀ᶠ n in atTop,
          ‖U (φ n) (v n).1 - V (φ n) (v n).1‖ ≤
            (L (φ n))^(-93/100 + ξ : ℝ) * (R n)^(3/2 : ℝ) * D n) :
    BroadComparison (base c) L U V := by
  refine ⟨hV, ?_⟩
  intro ξ hξ
  refine broad_diagonal (base c) L (fun n R D v =>
    ‖U n v - V n v‖ ≤ (L n)^(-93/100 + ξ : ℝ) * R^(3/2 : ℝ) * D) ?_ 1
  intro φ hφ R D v hv
  have hLφ := hL.comp hφ
  obtain ⟨u, hu, hCount, hDomain, hApprox⟩ := BroadInputs.joint hLφ hv
  have hHalf := half_pos hξ
  have hGrow := ((tendsto_rpow_atTop hHalf).comp hLφ).eventually_ge_atTop 3
  filter_upwards [h φ hφ R D u hu hCount hDomain (ξ/2) hHalf,
    hApprox 2 (by norm_num), hv.1, hLφ.eventually_ge_atTop 1, hGrow]
    with n hCore hDist hInput hLarge hGrow
  let l := L (φ n)
  let x : completedHilbert.E := v n
  let C := l^(-93/100 + ξ/2 : ℝ) * (R n)^(3/2 : ℝ) * D n
  have hPos : 0 < l := zero_lt_one.trans_le hLarge
  have hD : 0 ≤ D n := (norm_nonneg _).trans hInput.2.2
  have hWeight : 1 ≤ (R n)^(3/2 : ℝ) := Real.one_le_rpow hInput.1 (by norm_num)
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hPos.le _) (zero_le_one.trans hWeight)) hD
  have hClose : ‖x - (u n).1‖ ≤ C := by
    calc
      _ ≤ l^(-2 : ℝ) * D n := hDist
      _ ≤ l^(-93/100 + ξ/2 : ℝ) * D n :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hLarge (by linarith)) hD
      _ ≤ C := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (Real.rpow_nonneg hPos.le _) hWeight) hD
  have hTriangle :
      ‖U (φ n) x - V (φ n) x‖ ≤
        ‖x - (u n).1‖ +
          (‖U (φ n) (u n).1 - V (φ n) (u n).1‖ + ‖x - (u n).1‖) := by
    have hBound := (norm_sub_le_norm_sub_add_norm_sub
      (U (φ n) x) (U (φ n) (u n).1) (V (φ n) x)).trans
        (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub
          (U (φ n) (u n).1) (V (φ n) (u n).1) (V (φ n) x)))
    simpa only [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev (u n).1 x] using hBound
  calc
    _ ≤ ‖x - (u n).1‖ +
        (‖U (φ n) (u n).1 - V (φ n) (u n).1‖ + ‖x - (u n).1‖) := hTriangle
    _ ≤ C + (C + C) := add_le_add hClose (add_le_add hCore hClose)
    _ = 3 * C := by ring
    _ ≤ l^(ξ/2) * C := mul_le_mul_of_nonneg_right hGrow hC
    _ = _ := by
      dsimp only [C]
      calc
        _ = (l^(ξ/2) * l^(-93/100 + ξ/2 : ℝ)) * (R n)^(3/2 : ℝ) * D n := by ring
        _ = _ := by
          rw [← Real.rpow_add hPos,
            show ξ/2 + (-93/100 + ξ/2) = -93/100 + ξ by ring]

end QG.Scalar.Dynamics.Radiation
