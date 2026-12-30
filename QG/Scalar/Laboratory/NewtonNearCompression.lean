import QG.Scalar.Fields.Newton.Profiles.NewtonBlockAction
import QG.Scalar.Fields.Newton.Profiles.NewtonFarShell
import QG.Spectral.Core

/-! The coarse trial compression on a closed free energy window. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Recognition Scattering QG.Spectral

set_option autoImplicit false

/-- On the free window at a positive centre, the coarse compression is
the projected free graph plus the sum of at most five near shell rows. -/
theorem newton_near_compression {c : Constants} (x : Realized c)
    {a ζ : ℝ} {C : ℕ → Op x.H} (D : TrialShellBounds x.F.energy C a ζ)
    {t : ℝ} (ht : 0 < t) :
    ∃ I : Finset ℕ, I.card ≤ 5 ∧
      (∀ j, j ∈ I ↔ t / 4 ≤ a * (2 : ℝ) ^ j ∧ a * (2 : ℝ) ^ j ≤ 4 * t) ∧
      ∀ {u y : x.H.E}, Graph x.F.energy.operator u y →
        let P := x.F.energy.P (Icc (t / 2) (2 * t))
        x.F.energy.P (Iic (2 * t)) (P u) = P u ∧
          (coarseFreeEnergy x t + D.compression (32 * t)) (P u) =
            P y + ∑ j ∈ I, C j (P u) := by
  obtain ⟨I, hCard, hI, hFar⟩ := Fields.newton_far_shell D ht
  refine ⟨I, hCard, hI, ?_⟩
  intro u y hu P
  have hBand : MeasurableSet (Icc (t / 2) (2 * t)) := measurableSet_Icc
  have hCut : x.F.energy.P (Iic (2 * t)) * P = P := by
    change x.F.energy.P (Iic (2 * t)) * x.F.energy.P (Icc (t / 2) (2 * t)) = P
    rw [← x.F.energy.inter _ _ measurableSet_Iic hBand,
      inter_eq_right.mpr (fun _ h => h.2)]
  have hFixed : x.F.energy.P (Iic (2 * t)) (P u) = P u := DFunLike.congr_fun hCut u
  have hGraph : Graph x.F.energy.operator (P u) (P y) :=
    projectionGraph hBand freqMeas hu
  have hIdem : P * P = P := by
    change x.F.energy.P (Icc (t / 2) (2 * t)) * x.F.energy.P (Icc (t / 2) (2 * t)) = P
    rw [← x.F.energy.inter _ _ hBand hBand, inter_self]
  have hSum : (∑' j, C j (P u)) = ∑ j ∈ I, C j (P u) := by
    have hError := hFar hGraph
    change ‖(∑' j, C j (P u)) - ∑ j ∈ I, C j (P u)‖ ≤ ζ * ‖P y - P (P y)‖ at hError
    have hFixedY : P (P y) = P y := DFunLike.congr_fun hIdem y
    rw [hFixedY, sub_self, norm_zero, mul_zero, norm_le_zero_iff] at hError
    exact sub_eq_zero.mp hError
  have hTrial : Graph D.operator (P u) (P y + ∑ j ∈ I, C j (P u)) :=
    ⟨hGraph.choose, by
      change x.F.energy.operator ⟨P u, hGraph.choose⟩ + (∑' j, C j (P u)) =
        P y + ∑ j ∈ I, C j (P u)
      rw [hGraph.choose_spec, hSum]⟩
  exact ⟨hFixed, graphUnique (Fields.newton_block_action x D ht (P u) hFixed) hTrial⟩

end QG.Scalar.Laboratory
