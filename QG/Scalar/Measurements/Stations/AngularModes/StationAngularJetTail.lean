import QG.Scalar.Measurements.Stations.AngularModes.StationAngularTail
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularGraphMass

/-! Rapid decay of the weighted transverse jets omitted by an annulus cut. -/

open QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The angular tail estimate absorbs the radial and angular growth of
each fixed transverse jet without an additional coefficient count. -/
theorem stationAngularJetTail {O : Fin 5 → Disk} {p : ℕ}
    (T : ∀ d, StationAngularCutoff (O d) p) :
    ∃ B ≥ (1:ℝ), ∀ {a v d D δ K : ℝ}, 0 < a → 0 < v → 0 < d → 0 < D →
      2*d^2 < v^2 → B*a^2 < D^2 → 0 ≤ δ → 0 ≤ K →
      ∀ (j n q r : ℕ) {X A : ℝ}, 0 ≤ X → ∃ C ≥ (0:ℝ),
      ∀ {l L u Δ ε : ℝ} {W : ℕ → ℝ} {N : ℕ} {k : Scale N}
        (M : StationAngularMenu T l L u Δ K W ε k),
        l+L ≤ a → u+Δ ≤ a → v ≤ u → (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
        ∀ (S : Finset ℕ), (∀ i : ℕ, d*N ≤ (i:ℝ) → (i:ℝ) ≤ D*N → i ∈ S) →
        ∀ (P : Layout k) (z : P.Ports → Bool → ℝ) (E : ModeIndex → ℝ),
        (∀ m, 0 ≤ E m) →
        (∀ m, E m ≤ X/N * (A * (N:ℝ)^(j+n) * (1+(m.degree:ℝ)/N)^(2*j))^2 *
          M.menu.modeMass P z m) →
          let f := fun m : ModeIndex => (1+(m.degree:ℝ))^(2*q) *
            (if m.degree ∈ S then 0 else E m)
          Summable f ∧ (∑' m, f m) ≤ (C/(N:ℝ)^r)^2 * ∑ i, ∑ s, (z i s)^2 := by
  obtain ⟨B, hB, hTail⟩ := stationAngularTail T
  refine ⟨B, hB, ?_⟩
  intro a v d D δ K ha hv hd hD hlo hhi hδ hK j n q r X A hX
  obtain ⟨C, hC, hMass⟩ := hTail ha hv hd hD hlo hhi hδ hK (2*q+4*j) (r+j+n)
  refine ⟨Real.sqrt X * |A| * C, by positivity, ?_⟩
  intro l L u Δ ε W N k M hl hu hvu hCount S hS P z E hE hJet f
  let c := X*A^2 * (N:ℝ)^(2*(j+n))
  let g (m : ModeIndex) := ((m.degree:ℝ)+1)^(2*q+4*j) *
    (if m.degree ∈ S then 0 else M.menu.modeMass P z m)
  have hNOne : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr M.grid.scale
  have hN : 0 < (N:ℝ) := zero_lt_one.trans_le hNOne
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hPow (x : ℝ) (k : ℕ) : (x^k)^2 = x^(2*k) :=
    (pow_right_comm x k 2).trans (pow_mul x 2 k).symm
  obtain ⟨hG, hSum⟩ := hMass M hl hu hvu hCount S hS P z
  have hMajorant : Summable (fun m => c * g m) := hG.mul_left c
  have hPoint (m : ModeIndex) : f m ≤ c * g m := by
    by_cases hm : m.degree ∈ S
    · simp [f, g, hm]
    let t := 1+(m.degree:ℝ)/N
    let s := 1+(m.degree:ℝ)
    have ht : 0 ≤ t := by positivity
    have hts : t ≤ s := add_le_add_right (div_le_self (Nat.cast_nonneg m.degree) hNOne) 1
    have hSquared : (A * (N:ℝ)^(j+n) * t^(2*j))^2 ≤ A^2 * (N:ℝ)^(2*(j+n)) * s^(4*j) := by
      rw [mul_pow, mul_pow, hPow, hPow, show 2*(2*j) = 4*j by omega]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hts _) (by positivity)
    have hs : 0 ≤ s := by positivity
    have hMassNonneg := M.menu.modeMass_nonneg P z m
    calc
      f m = s^(2*q) * E m := by simp only [f, s, ite_eq_right hm]
      _ ≤ s^(2*q) * (X/N * (A * (N:ℝ)^(j+n) * t^(2*j))^2 * M.menu.modeMass P z m) :=
        mul_le_mul_of_nonneg_left (hJet m) (pow_nonneg hs _)
      _ ≤ s^(2*q) * (X * (A^2 * (N:ℝ)^(2*(j+n)) * s^(4*j)) * M.menu.modeMass P z m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul (div_le_self hX hNOne) hSquared (sq_nonneg _) hX) hMassNonneg)
          (pow_nonneg hs _)
      _ = c * g m := by
        simp only [s, c, g, ite_eq_right hm, pow_add]
        ring
  have hNonneg (m : ModeIndex) : 0 ≤ f m := by
    by_cases hm : m.degree ∈ S
    · simp [f, hm]
    · simp only [f, ite_eq_right hm]
      exact mul_nonneg (by positivity) (hE m)
  have hF := Summable.of_nonneg_of_le hNonneg hPoint hMajorant
  refine ⟨hF, (hF.tsum_le_tsum hPoint hMajorant).trans ?_⟩
  rw [tsum_mul_left]
  calc
    _ ≤ c * ((C/(N:ℝ)^(r+j+n))^2 * ∑ i, ∑ s, (z i s)^2) :=
      mul_le_mul_of_nonneg_left hSum hc
    _ = _ := by
      dsimp only [c]
      rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hX, sq_abs,
        show r+j+n = r+(j+n) by omega, pow_add (N:ℝ) r (j+n), mul_pow, hPow (N:ℝ) (j+n)]
      field_simp [hN.ne']

end QG.Scalar.Measurements.Stations
