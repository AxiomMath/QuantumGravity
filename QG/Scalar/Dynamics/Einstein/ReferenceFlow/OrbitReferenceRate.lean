import QG.Scalar.Laboratory.Newton.Flow.NewtonCentreOrders
import QG.Scalar.Geometry.Flow.WordNorm

/-! A local linear bound for the forward shear in the order-six energy norm. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open Canonical.BH.RegularFlow (coordinates Phase)
open QG.Scalar.Laboratory (newtonStrongCentre newton_strong_centre newton_centre_smooth)
open QG.Scalar.Geometry
  (coordinates_norm_le_xNorm lower_X xNorm_add_le xNorm_le_coordinates xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet
  (higher_X_of_spatial spatialAxis spatialWord spatialWord_bound spatialWord_snoc spatialWord_zero x_sub)
open private centrePhase centrePhase_contDiff from QG.Scalar.Laboratory.Newton.Flow.NewtonCentreRegularity
open private centre_word_coordinates from QG.Scalar.Laboratory.Newton.Flow.NewtonCentreOrders

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private theorem orbit_reference_rate_order_two_words (m : ℕ) {y : Amp} {M : ℝ}
    (h : ∀ k ≤ m, ∀ a : Fin k → Axis, X 2 (spatialWord a y) ∧ xNorm 2 (spatialWord a y) ≤ M) :
    X (2+m) y ∧ xNorm (2+m) y ≤ 4^m * M := by
  induction m generalizing y with
  | zero =>
    simpa only [Nat.add_zero, spatialWord_zero, pow_zero, one_mul] using h 0 le_rfl Fin.elim0
  | succ m ih =>
    obtain ⟨hx, hNorm⟩ := ih (fun k hk a => h k (hk.trans (Nat.le_succ _)) a)
    have hAxis (j : Axis) : X (2+m) (spatialAxis j y) ∧
        xNorm (2+m) (spatialAxis j y) ≤ 4^m * M := by
      apply ih
      intro k hk a
      simpa only [spatialWord_snoc] using h (k+1) (Nat.succ_le_succ hk) (Fin.snoc a j)
    obtain ⟨hNext, hBound⟩ := higher_X_of_spatial (2+m) hx (fun j => (hAxis j).1)
    refine ⟨hNext, hBound.trans ?_⟩
    calc
      _ ≤ 4^m * M + ∑ _ : Axis, 4^m * M :=
        add_le_add hNorm (Finset.sum_le_sum fun j _ => (hAxis j).2)
      _ = _ := by
        simp [Axis, pow_succ]
        ring

/-- A common local radius and a linear order-six bound for all smooth inputs. -/
theorem orbit_reference_rate (c : Constants) :
    ∃ M ≥ (1 : ℝ), ∃ δ > (0 : ℝ), ∀ {y : Amp}, SmoothEnergy y → xNorm 6 y ≤ δ →
      xNorm 6 (newtonStrongCentre c y) ≤ M * xNorm 6 y := by
  let jetNorm (z : Phase) := ∑ j : Fin 5, ‖iteratedFDeriv ℝ j.val (centrePhase c) z‖
  have hContinuous : Continuous jetNorm := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact (contDiff_infty.mp (centrePhase_contDiff c) j.val).continuous_iteratedFDeriv'.norm
  let B := jetNorm 0 + 1
  have hB : 0 ≤ B :=
    add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one
  have hNear : ∀ᶠ z in 𝓝 (0 : Phase), jetNorm z < B :=
    hContinuous.continuousAt.tendsto.eventually_lt_const (lt_add_one _)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  obtain ⟨K, hK, hCentre⟩ := newton_strong_centre c
  let S : ℝ := ∑ j ∈ Finset.range 5, ∑ _ : OrderedFinpartition j, B
  let C := Real.sqrt (Fintype.card Component)
  let A := max (1+K) (C*S)
  refine ⟨max 1 (4^4 * A), le_max_left _ _, min 1 (r/2), lt_min zero_lt_one (half_pos hr), ?_⟩
  intro y hy hSmall
  let d := xNorm 6 y
  have hd : 0 ≤ d := xNorm_nonneg _ _
  have hdOne : d ≤ 1 := hSmall.trans (min_le_left _ _)
  have hOrderTwo : xNorm 2 y ≤ d := (lower_X (by decide : 2 ≤ 6) (hy 6)).2
  have hJets (j : ℕ) (hj : j ≤ 4) : ‖iteratedFDeriv ℝ j (centrePhase c) (coordinates 2 y)‖ ≤ B := by
    have hClose : coordinates 2 y ∈ Metric.ball (0 : Phase) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact ((coordinates_norm_le_xNorm (hy 2)).trans (hOrderTwo.trans
        (hSmall.trans (min_le_right _ _)))).trans_lt (half_lt_self hr)
    let i : Fin 5 := ⟨j, Nat.lt_succ_of_le hj⟩
    have hOne : ‖iteratedFDeriv ℝ i.val (centrePhase c) (coordinates 2 y)‖ ≤ jetNorm (coordinates 2 y) :=
      Finset.single_le_sum (fun j _ => norm_nonneg (iteratedFDeriv ℝ j.val (centrePhase c) (coordinates 2 y)))
        (Finset.mem_univ i)
    exact hOne.trans (hBall hClose).le
  have hInputs {j : ℕ} (hj : j ≤ 4) (a : Fin j → Axis) : ‖coordinates 2 (spatialWord a y)‖ ≤ d := by
    obtain ⟨hX, hNorm⟩ := spatialWord_bound 2 a (hy (2+j))
    exact (coordinates_norm_le_xNorm hX).trans (hNorm.trans (lower_X (by omega) (hy 6)).2)
  have hWord (k : ℕ) (hk : k ≤ 4) (a : Fin k → Axis) :
      X 2 (spatialWord a (newtonStrongCentre c y)) ∧
        xNorm 2 (spatialWord a (newtonStrongCentre c y)) ≤ A*d := by
    have hX := (spatialWord_bound 2 a (newton_centre_smooth c hy (2+k))).1
    refine ⟨hX, ?_⟩
    by_cases hk₀ : k = 0
    · subst k
      rw [spatialWord_zero]
      obtain ⟨hz, _, hDiff⟩ := hCentre (hy 2)
      have hTriangle := xNorm_add_le (hy 2) (x_sub hz (hy 2))
      rw [add_sub_cancel] at hTriangle
      have hSquare : xNorm 2 y ^ 2 ≤ d := by
        rw [pow_two]
        exact (mul_le_of_le_one_left (xNorm_nonneg _ _) (hOrderTwo.trans hdOne)).trans hOrderTwo
      calc
        _ ≤ xNorm 2 y + K * xNorm 2 y ^ 2 := hTriangle.trans (add_le_add le_rfl hDiff)
        _ ≤ d + K*d := add_le_add hOrderTwo (mul_le_mul_of_nonneg_left hSquare hK)
        _ = (1+K)*d := by ring
        _ ≤ A*d := mul_le_mul_of_nonneg_right (le_max_left _ _) hd
    · let v (p : OrderedFinpartition k) (i : Fin p.length) :=
        coordinates 2 (spatialWord (a ∘ p.emb i) y)
      let term (p : OrderedFinpartition k) :=
        iteratedFDeriv ℝ p.length (centrePhase c) (coordinates 2 y) (v p)
      have hTerm (p : OrderedFinpartition k) : ‖term p‖ ≤ B*d := by
        have hProd : ∏ i, ‖v p i‖ ≤ d := calc
          _ ≤ ∏ _ : Fin p.length, d := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun i _ => hInputs ((p.partSize_le i).trans hk) (a ∘ p.emb i))
          _ = d ^ p.length := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ d := by
            obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (p.length_pos (Nat.pos_of_ne_zero hk₀)).ne'
            rw [hj, pow_succ]
            exact mul_le_of_le_one_left hd (pow_le_one₀ hd hdOne)
        exact ((iteratedFDeriv ℝ p.length (centrePhase c) (coordinates 2 y)).le_opNorm (v p)).trans
          (mul_le_mul (hJets _ (p.length_le.trans hk)) hProd (Finset.prod_nonneg fun _ _ => norm_nonneg _) hB)
      have hCoords : ‖coordinates 2 (spatialWord a (newtonStrongCentre c y))‖ ≤ S*d := calc
        _ = ‖∑ p, term p‖ := congrArg norm (centre_word_coordinates c hy a)
        _ ≤ ∑ p, ‖term p‖ := norm_sum_le _ _
        _ ≤ ∑ _ : OrderedFinpartition k, B*d := Finset.sum_le_sum fun p _ => hTerm p
        _ = (∑ _ : OrderedFinpartition k, B)*d := (Finset.sum_mul ..).symm
        _ ≤ S*d := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun j => ∑ _ : OrderedFinpartition j, B)
            (fun _ _ => Finset.sum_nonneg fun _ _ => hB)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) hd
      calc
        _ ≤ C * ‖coordinates 2 (spatialWord a (newtonStrongCentre c y))‖ := xNorm_le_coordinates hX
        _ ≤ C * (S*d) := mul_le_mul_of_nonneg_left hCoords (Real.sqrt_nonneg _)
        _ = (C*S)*d := by ring
        _ ≤ A*d := mul_le_mul_of_nonneg_right (le_max_right _ _) hd
  calc
    _ ≤ 4^4 * (A*d) := (orbit_reference_rate_order_two_words 4 hWord).2
    _ = (4^4 * A)*d := by ring
    _ ≤ max 1 (4^4 * A)*d := mul_le_mul_of_nonneg_right (le_max_right _ _) hd

end QG.Scalar.Dynamics.Einstein
