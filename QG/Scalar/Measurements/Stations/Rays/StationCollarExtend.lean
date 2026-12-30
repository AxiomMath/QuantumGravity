import QG.Scalar.Measurements.Stations.Rays.StationCollarEntry
import QG.Scalar.Measurements.Stations.Rays.StationJoinedPlateau

/-! Simultaneous compact extensions of joined plateau slots into the outer cut. -/

noncomputable section

open Set QG.ScalarModel.Null
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationCollarExtendOrder (a : Bool) (j : ModeIndex) :
    order a j ≤ order false j + 2 := by
  cases a
  · exact Nat.le_add_right _ _
  · by_cases h₀ : j.degree = 0
    · simp [order, h₀]
    · by_cases h₁ : j.degree = 1
      · simp [order, h₁]
      · simp only [order, true_and, h₀, h₁, ite_false]
        exact Nat.le_add_right _ _

theorem stationCollarExtend {D : ℝ} (hD : 1 ≤ D) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ y ∈ Icc (0:ℝ) 1, |w y| ≤ 1)
    (hR : ∀ y ≥ (3:ℝ)/4, w y = 1) :
    ∃ K ≥ (1:ℝ), ∀ {b d : ℝ} (hb : 0 < b), b⁻¹ ≤ D → 0 < d → d ≤ D → d⁻¹ ≤ D →
      ∀ {a : Bool} {S : Finset ModeIndex} {P : Finset StationPolarIndex}
      (z : StationCutJoined hb a S P), StationJoinedPlateau z →
      ∃ F G : StationCutSlot S P → ℝ → ℝ,
        let Z := fun i => stationCutMode (b+d) (order a (stationCutIndex i)) (F i) (G i)
        (∑ i, ‖Z i‖^2) ≤ K * ‖z‖^2 ∧
        ∀ i, let n := order a (stationCutIndex i)
             let m := order false (stationCutIndex i)
             StationCutRegular (b+d) (F i) (G i) ∧ StationCutTest (b+d) n (Z i) ∧
             (∀ u v : ℝ → ℝ, StationCutRegular (b+d) u v → StationCutRegular b u v →
               let g := fun y => w y * u (b+d*(1-y))
               let q := fun y => d * w y * v (b+d*(1-y))
               StationCutRegular 1 g q →
               (stationCutMode (b+d) n u v).form (Z i) =
                 (stationCutMode b n u v).form (z.val.1.val i) +
                   (stationCutMode 1 m g q).form (z.val.2.val i)) ∧
             (z.val.2 = 0 → (∀ y ∈ Ioo (0:ℝ) 1,
                 F i (b+d*(1-y)) = 0 ∧ G i (b+d*(1-y)) = 0) ∧
               StationCutRegular b (F i) (G i) ∧ stationCutMode b n (F i) (G i) = z.val.1.val i) := by
  classical
  obtain ⟨K, hK, hEntry⟩ := stationCollarEntry hD hw hw₁ hR
  refine ⟨2 * K, by linarith, ?_⟩
  intro b d hb hbInv hd hdD hdInv a S P z hz
  have hMatch := (stationCutCollar_mem hb a z.val).1 z.property
  choose F G hReg hTest hBound hForm hZero using fun i =>
    hEntry hb hbInv hd hdD hdInv (stationCollarExtendOrder a (stationCutIndex i))
      (hz i).1 (hz i).2 (hMatch i)
  refine ⟨F, G, ?_, ?_⟩
  · have hInside : ‖z.val.1.val‖^2 ≤ ‖z‖^2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_fst_le z.val)
    have hOutside : ‖z.val.2.val‖^2 ≤ ‖z‖^2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_snd_le z.val)
    calc
      (∑ i, ‖stationCutMode (b+d) (order a (stationCutIndex i)) (F i) (G i)‖^2) ≤
          ∑ i, K * (‖z.val.1.val i‖^2 + ‖z.val.2.val i‖^2) :=
        Finset.sum_le_sum fun i _ => hBound i
      _ = K * (‖z.val.1.val‖^2 + ‖z.val.2.val‖^2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib,
          PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      _ ≤ K * (‖z‖^2 + ‖z‖^2) :=
        mul_le_mul_of_nonneg_left (add_le_add hInside hOutside) (zero_le_one.trans hK)
      _ = 2 * K * ‖z‖^2 := by ring
  · intro i
    refine ⟨hReg i, hTest i, hForm i, ?_⟩
    intro h
    apply hZero i
    rw [h]
    rfl

end QG.Scalar.Measurements.Stations
