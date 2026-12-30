import QG.Scalar.Measurements.Stations.AngularModes.StationAngularMenu
import QG.Scalar.Measurements.Stations.AngularModes.StationOddMoment

/-! Normalized angular graph weights for the joined station array. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem StationAngularMenu.graph_mass {O : Fin 5 → Disk} {p : ℕ}
    {T : ∀ d, StationAngularCutoff (O d) p} {l A u D K ε : ℝ} {W : ℕ → ℝ}
    {N : ℕ} {k : Scale N} (M : StationAngularMenu T l A u D K W ε k)
    (hO : Pairwise fun i j => Disjoint (O i).region (O j).region)
    (P : Layout k) (a : P.Ports → Bool → ℝ) (r : ℕ) :
    let f := fun m : ModeIndex => (1+(m.degree:ℝ)/N)^(2*r) * M.menu.modeMass P a m
    Summable f ∧ (∑' m, f m) ≤ 2^(2*r) * (1+W r) * ∑ j, ∑ s, (a j s)^2 := by
  intro f
  let Q := ∑ j, ∑ s, (a j s)^2
  let mass := M.menu.modeMass P a
  let moment (m : ModeIndex) := (angular m)^r * mass m
  let c := ((N : ℝ)^(2*r))⁻¹
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr M.grid.scale
  have hMass : HasSum mass Q := M.menu.modeMass_sum P a hO
  have hMoment : Summable moment := by
    have hRow (i : Fin P.rows) (s : Bool) :
        Summable (fun m => (angular m)^r * (M.menu.radialCoeff P a m i s)^2) := by
      simpa only [StationOddMenu.radialCoeff, Polynomial.eval_pow, Polynomial.eval_X] using
        (M.menu.moment hO (fun j => a ((i,j.1),j.2) s) (Polynomial.X^r)).summable
    simp only [moment, mass, StationOddMenu.modeMass, Finset.mul_sum, mul_add]
    exact summable_sum fun i _ => (hRow i false).add (hRow i true)
  let g (m : ModeIndex) := 2^(2*r) * (mass m + c * moment m)
  have hG : HasSum g (2^(2*r) * (Q + c * (∑' m, moment m))) :=
    (hMass.add (hMoment.hasSum.mul_left c)).mul_left _
  have hPoint (m : ModeIndex) : f m ≤ g m := by
    let t := (m.degree : ℝ) / N
    have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hN.le
    have hDegree : (m.degree : ℝ)^2 ≤ angular m := by
      unfold angular
      nlinarith only [Nat.cast_nonneg (α := ℝ) m.degree]
    have hScaled : t^(2*r) ≤ c * (angular m)^r := by
      calc
        t^(2*r) = c * ((m.degree : ℝ)^2)^r := by
          dsimp only [t, c]
          rw [div_pow, pow_mul (m.degree : ℝ) 2 r, div_eq_mul_inv, mul_comm]
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hDegree r)
            (inv_nonneg.mpr (pow_nonneg hN.le _))
    have hPower : (1+t)^(2*r) ≤ (2 : ℝ)^(2*r) * (1+t^(2*r)) := by
      simpa only [one_pow] using
        (add_pow_le zero_le_one ht (2*r)).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le _ _)) (by positivity))
    change (1+t)^(2*r) * mass m ≤ g m
    calc
      _ ≤ (2 : ℝ)^(2*r) * (1+c * (angular m)^r) * mass m :=
        mul_le_mul_of_nonneg_right
          (hPower.trans (mul_le_mul_of_nonneg_left (add_le_add_right hScaled 1) (by positivity)))
          (M.menu.modeMass_nonneg P a m)
      _ = g m := by dsimp only [g, moment]; ring
  have hF : Summable f := Summable.of_nonneg_of_le
    (fun m => mul_nonneg (by positivity) (M.menu.modeMass_nonneg P a m)) hPoint hG.summable
  have hNormalized : c * (∑' m, moment m) ≤ W r * Q := by
    calc
      _ ≤ c * (W r * (N : ℝ)^(2*r) * Q) :=
        mul_le_mul_of_nonneg_left (M.moments P a r) (inv_nonneg.mpr (pow_nonneg hN.le _))
      _ = _ := by dsimp only [c]; field_simp [hN.ne']
  refine ⟨hF, (hF.tsum_le_tsum hPoint hG.summable).trans ?_⟩
  rw [hG.tsum_eq]
  calc
    _ ≤ 2^(2*r) * (Q + W r * Q) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hNormalized Q) (by positivity)
    _ = _ := by change _ = 2^(2*r) * (1+W r) * Q; ring

end QG.Scalar.Measurements.Stations
