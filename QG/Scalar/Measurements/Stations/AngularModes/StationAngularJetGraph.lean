import QG.Scalar.Measurements.Stations.AngularModes.StationAngularGraphMass

/-! The joined jet bound with unnormalized degree weights. -/

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem StationAngularMenu.jet_graph {O : Fin 5 → Disk} {p : ℕ}
    {T : ∀ d, StationAngularCutoff (O d) p} {l A u D K ε : ℝ} {W : ℕ → ℝ}
    {N : ℕ} {k : Scale N} (M : StationAngularMenu T l A u D K W ε k)
    (hO : Pairwise fun i j => Disjoint (O i).region (O j).region)
    (P : Layout k) (a : P.Ports → Bool → ℝ) (j n r : ℕ) {X B : ℝ} (hX : 0 ≤ X)
    {E : ModeIndex → ℝ} (hE : ∀ m, 0 ≤ E m)
    (h : ∀ m, E m ≤ X/N * (B * (N:ℝ)^(j+n) * (1+(m.degree:ℝ)/N)^(2*j))^2 *
      M.menu.modeMass P a m) :
    let f := fun m : ModeIndex => (1+(m.degree:ℝ))^(2*r) * E m
    Summable f ∧ (∑' m, f m) ≤
      (X*B^2 * (2^(2*(2*j+r)) * (1+W (2*j+r)))) *
        ((N:ℝ)^(2*(j+n+r))/N) * ∑ i, ∑ s, (a i s)^2 := by
  intro f
  let c := X*B^2 * ((N:ℝ)^(2*(j+n+r))/N)
  let g (m : ModeIndex) := (1+(m.degree:ℝ)/N)^(2*(2*j+r)) * M.menu.modeMass P a m
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr M.grid.scale
  have hNOne : (1:ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_iff.mpr M.grid.scale)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  obtain ⟨hG, hSum⟩ := M.graph_mass hO P a (2*j+r)
  have hMajorant : Summable (fun m => c * g m) := hG.mul_left c
  have hPow (x : ℝ) (s : ℕ) : (x^s)^2 = x^(2*s) :=
    (pow_right_comm x s 2).trans (pow_mul x 2 s).symm
  have hPoint (m : ModeIndex) : f m ≤ c * g m := by
    let t := 1+(m.degree:ℝ)/N
    have hScale : 1+(m.degree:ℝ) ≤ (N:ℝ)*t := calc
      _ ≤ (N:ℝ)+m.degree := add_le_add_left hNOne _
      _ = _ := by dsimp only [t]; rw [mul_add, mul_one, mul_div_cancel₀ _ hN.ne']
    have hFactor : 0 ≤ X/N * (B * (N:ℝ)^(j+n) * t^(2*j))^2 * M.menu.modeMass P a m :=
      mul_nonneg (mul_nonneg (div_nonneg hX hN.le) (sq_nonneg _)) (M.menu.modeMass_nonneg P a m)
    calc
      f m ≤ (1+(m.degree:ℝ))^(2*r) *
          (X/N * (B * (N:ℝ)^(j+n) * t^(2*j))^2 * M.menu.modeMass P a m) :=
        mul_le_mul_of_nonneg_left (h m) (by positivity)
      _ ≤ ((N:ℝ)*t)^(2*r) *
          (X/N * (B * (N:ℝ)^(j+n) * t^(2*j))^2 * M.menu.modeMass P a m) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hScale _) hFactor
      _ = c * g m := by
        change _ = X*B^2 * ((N:ℝ)^(2*(j+n+r))/N) * (t^(2*(2*j+r)) * M.menu.modeMass P a m)
        simp only [mul_pow, hPow, Nat.mul_add, pow_add]
        ring
  have hF : Summable f :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (by positivity) (hE m)) hPoint hMajorant
  refine ⟨hF, (hF.tsum_le_tsum hPoint hMajorant).trans ?_⟩
  rw [tsum_mul_left]
  calc
    _ ≤ c * (2^(2*(2*j+r)) * (1+W (2*j+r)) * ∑ i, ∑ s, (a i s)^2) :=
      mul_le_mul_of_nonneg_left hSum hc
    _ = _ := by dsimp only [c]; ring

end QG.Scalar.Measurements.Stations
