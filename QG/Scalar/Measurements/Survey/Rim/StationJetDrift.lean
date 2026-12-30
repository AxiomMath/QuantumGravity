import QG.Scalar.Measurements.Survey.Rim.StationJetGraph
import QG.Scalar.Geometry.Flow.LinearizedAxis
import QG.Scalar.Geometry.Dirichlet.SpatialWordRegularity
import QG.Scalar.Geometry.Spacetime.Restart

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false

open MeasureTheory
open private smoothEnergy_congr xNorm_congr from QG.Scalar.Geometry.Spacetime.Restart

set_option maxHeartbeats 1800000

theorem stationJet_drift {c : Constants} (F : EinsteinFlow c) :
    ∃ r > 0, r ≤ F.gradient.radius ∧ ∃ K ≥ (1:ℝ), ∀ {y : Amp}, SmoothEnergy y →
      xNorm 6 y < r →
      let A := F.gradient.linearization y
      let u := vectorField (F.gradient.grad y)
      let a := vectorField (A u)
      SmoothEnergy u ∧ xNorm 4 u ≤ K ∧ SmoothEnergy a ∧ xNorm 3 a ≤ K ∧
      ∀ m ≤ 3, ∀ v, SmoothEnergy v →
        SmoothEnergy (A v) ∧ xNorm m (A v) ≤ K * xNorm m v := by
  classical
  let G := F.gradient
  choose ρ hρ hρG C hC hGraph using fun p : Fin 4 × Fin 2 =>
    stationJet_graph F p.1.val (p.2.val + 1) (M := 1) zero_le_one
  have hNonempty : (Finset.univ : Finset (Fin 4 × Fin 2)).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  let r := min 1 (Finset.univ.inf' hNonempty ρ)
  have hr : 0 < r := lt_min zero_lt_one ((Finset.lt_inf'_iff hNonempty).mpr fun p _ => hρ p)
  have hrρ (p : Fin 4 × Fin 2) : r ≤ ρ p :=
    (min_le_right _ _).trans (Finset.inf'_le ρ (Finset.mem_univ p))
  have hrG : r ≤ G.radius := (hrρ (0, 0)).trans (hρG (0, 0))
  let L := ∑ p, C p
  have hLC (p : Fin 4 × Fin 2) : C p ≤ L :=
    Finset.single_le_sum (fun j _ => zero_le_one.trans (hC j)) (Finset.mem_univ p)
  have hL : 1 ≤ L := (hC (0, 0)).trans (hLC (0, 0))
  have hL₀ := zero_le_one.trans hL
  let d : ℝ := Fintype.card Axis
  let L₄ := L + d * (L + L)
  have hL₄ : 0 ≤ L₄ := by dsimp only [L₄, d]; positivity
  let U := d * L₄
  let J := d * (L₄ * U)
  let K := max L (max U J)
  have hLK : L ≤ K := le_max_left _ _
  have hUK : U ≤ K := (le_max_left U J).trans (le_max_right L _)
  have hJK : J ≤ K := (le_max_right U J).trans (le_max_right L _)
  refine ⟨r, hr, hrG, K, hL.trans hLK, ?_⟩
  intro y hy hy6 A u a
  have hyTwo : xNorm 2 y < r := (lower_X (by decide : 2 ≤ 6) (hy 6)).2.trans_lt hy6
  have hyG : inBall G.radius y := ⟨hy 2, hyTwo.trans_le hrG⟩
  have hyBall (p : Fin 4 × Fin 2) : inBall (ρ p) y := ⟨hy 2, hyTwo.trans_le (hrρ p)⟩
  have hyUnit (m : ℕ) (hm : m ≤ 6) : xNorm m y ≤ 1 :=
    ((lower_X hm (hy 6)).2.trans hy6.le).trans (min_le_left _ _)
  have hAxis {v : Amp} (hv : SmoothEnergy v) (j : Axis) : SmoothEnergy (spatialAxis j v) :=
    fun m => (spatialAxis_bound m j (hv (m + 1))).1
  have hSpeed {v : Amp} (hv : SmoothEnergy v) : SmoothEnergy (vectorField v) :=
    fun m => (vectorField_bound_of_spatial m fun j => hAxis hv j m).1

  have hA (m : ℕ) (hm : m ≤ 3) (v : Amp) (hv : SmoothEnergy v) :
      SmoothEnergy (A v) ∧ xNorm m (A v) ≤ L * xNorm m v := by
    let p : Fin 4 × Fin 2 := (⟨m, by omega⟩, 0)
    let inputs : Fin 1 → Amp := ![v]
    have hInputs (i : Fin 1) : SmoothEnergy (inputs i) := by
      fin_cases i
      exact hv
    have hOther (i : Fin 1) (hi : i ≠ 0) : xNorm (m + 2) (inputs i) ≤ 1 := by
      fin_cases i
      exact (hi rfl).elim
    have h := hGraph p (hyBall p) hy (hyUnit (m + 3) (by omega)) hInputs 0 hOther
    have he : G.jet y inputs =ᵐ[volume] A v := by
      apply QG.Canonical.SmallBranch.ae_eq_of_coordinates_eq (G.jet_X _ _) (G.linearization_X _ _)
      rw [G.coordinates_jet hyG, G.coordinates_linearization hyG, iteratedFDeriv_one_apply]
      rfl
    refine ⟨(smoothEnergy_congr he).mp h.1, ?_⟩
    rw [← xNorm_congr he]
    exact h.2.trans (mul_le_mul_of_nonneg_right (hLC p) (xNorm_nonneg _ _))

  -- One spatial derivative uses the binary jet and the linearization at order three.
  have hA4 (v : Amp) (hv : SmoothEnergy v) :
      SmoothEnergy (A v) ∧ xNorm 4 (A v) ≤ L₄ * xNorm 4 v := by
    have hA3 := hA 3 le_rfl v hv
    have hAxes (j : Axis) : xNorm 3 (spatialAxis j (A v)) ≤ (L + L) * xNorm 4 v := by
      let inputs : Fin 2 → Amp := ![spatialAxis j y, v]
      have hInputs (i : Fin 2) : SmoothEnergy (inputs i) := by
        fin_cases i
        · exact hAxis hy j
        · exact hv
      have hOther (i : Fin 2) (hi : i ≠ 1) : xNorm 5 (inputs i) ≤ 1 := by
        fin_cases i
        · exact (spatialAxis_bound 5 j (hy 6)).2.trans (hyUnit 6 le_rfl)
        · exact (hi rfl).elim
      let p : Fin 4 × Fin 2 := (3, 1)
      have hBinary := hGraph p (hyBall p) hy (hyUnit 6 le_rfl) hInputs 1 hOther
      have hLinear := hA 3 le_rfl (spatialAxis j v) (hAxis hv j)
      rw [xNorm_congr (G.linearization_spatialAxis hyG hy hv j).2]
      calc
        _ ≤ xNorm 3 (G.jet y inputs) + xNorm 3 (A (spatialAxis j v)) :=
          xNorm_add_le (hBinary.1 3) (hLinear.1 3)
        _ ≤ L * xNorm 4 v + L * xNorm 4 v := by
          apply add_le_add
          · exact hBinary.2.trans (mul_le_mul (hLC p) (lower_X (by decide : 3 ≤ 4) (hv 4)).2
              (xNorm_nonneg _ _) hL₀)
          · exact hLinear.2.trans (mul_le_mul_of_nonneg_left (spatialAxis_bound 3 j (hv 4)).2 hL₀)
        _ = _ := (add_mul ..).symm
    refine ⟨hA3.1, ?_⟩
    calc
      _ ≤ xNorm 3 (A v) + ∑ j : Axis, xNorm 3 (spatialAxis j (A v)) :=
        (higher_X_of_spatial 3 (hA3.1 3) (fun j => hAxis hA3.1 j 3)).2
      _ ≤ L * xNorm 4 v + ∑ _j : Axis, (L + L) * xNorm 4 v :=
        add_le_add (hA3.2.trans (mul_le_mul_of_nonneg_left (lower_X (by decide : 3 ≤ 4) (hv 4)).2 hL₀))
          (Finset.sum_le_sum fun j _ => hAxes j)
      _ = _ := by
        simp only [L₄, d, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

  have hGrad := G.grad_smoothEnergy hyG hy
  have hu : SmoothEnergy u := hSpeed hGrad
  have hu4 : xNorm 4 u ≤ U := by
    calc
      _ ≤ ∑ j : Axis, xNorm 4 (spatialAxis j (G.grad y)) :=
        (vectorField_bound_of_spatial 4 (fun j => hAxis hGrad j 4)).2
      _ ≤ ∑ _j : Axis, L₄ := by
        apply Finset.sum_le_sum
        intro j _
        rw [xNorm_congr (G.grad_spatialAxis_ae hyG hy j)]
        have hj := (spatialAxis_bound 4 j (hy 5)).2.trans (hyUnit 5 (by decide))
        exact ((hA4 _ (hAxis hy j)).2.trans (mul_le_mul_of_nonneg_left hj hL₄)).trans_eq (mul_one _)
      _ = _ := by simp only [U, d, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hAu := hA4 u hu
  have ha3 : xNorm 3 a ≤ J := by
    calc
      _ ≤ ∑ j : Axis, xNorm 3 (spatialAxis j (A u)) :=
        (vectorField_bound_of_spatial 3 (fun j => hAxis hAu.1 j 3)).2
      _ ≤ ∑ _j : Axis, L₄ * U := by
        apply Finset.sum_le_sum
        intro j _
        exact (spatialAxis_bound 3 j (hAu.1 4)).2.trans
          (hAu.2.trans (mul_le_mul_of_nonneg_left hu4 hL₄))
      _ = _ := by simp only [J, d, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine ⟨hu, hu4.trans hUK, hSpeed hAu.1, ha3.trans hJK, ?_⟩
  intro m hm v hv
  exact ⟨(hA m hm v hv).1, (hA m hm v hv).2.trans (mul_le_mul_of_nonneg_right hLK (xNorm_nonneg _ _))⟩

end QG.Scalar.Measurements.Stations
