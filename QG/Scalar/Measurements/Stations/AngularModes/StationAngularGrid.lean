import QG.Scalar.Measurements.Stations.AngularModes.StationScale
import Mathlib.Data.Fin.Embedding

/-! A reciprocal lattice rectangle in each middle half of the fixed angular aperture. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter QG.ScalarModel.Shares

set_option autoImplicit false

/-- The centre of band `i` in the uniform subdivision of `(u, u + D)`. -/
def stationBandCentre (u D : ℝ) {s : ℕ} (i : Fin s) : ℝ :=
  u + ((i.val : ℝ) + 1/2) * (D/s)

private def latticeOffsets (q n b w : ℝ) : Fin ⌊w/q*n⌋₊ ↪ ℕ where
  toFun i := ⌊b*n/q⌋₊ + 1 + i.val
  inj' := by
    intro i j hij
    exact Fin.ext (Nat.add_left_cancel hij)

private theorem latticeOffsets_bounds {q n b w : ℝ}
    (hq : 0 < q) (hn : 0 < n) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (i : Fin ⌊w/q*n⌋₊) :
    b < q * (latticeOffsets q n b w i : ℝ) / n ∧
      q * (latticeOffsets q n b w i : ℝ) / n ≤ b + w := by
  have hIndex : (i.val : ℝ) + 1 ≤ (⌊w/q*n⌋₊ : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hCount : (⌊w/q*n⌋₊ : ℝ) ≤ w*n/q := by
    rw [mul_div_right_comm]
    exact Nat.floor_le (by positivity)
  have hBase : (⌊b*n/q⌋₊ : ℝ) ≤ b*n/q := Nat.floor_le (by positivity)
  change b < q * ((⌊b*n/q⌋₊ + 1 + i.val : ℕ) : ℝ) / n ∧
    q * ((⌊b*n/q⌋₊ + 1 + i.val : ℕ) : ℝ) / n ≤ b + w
  simp only [Nat.cast_add, Nat.cast_one]
  constructor
  · apply (lt_div_iff₀ hn).mpr
    rw [mul_comm q]
    apply (div_lt_iff₀ hq).mp
    linarith only [Nat.lt_floor_add_one (b*n/q), Nat.cast_nonneg (α := ℝ) i.val]
  · apply (div_le_iff₀ hn).mpr
    rw [mul_comm q]
    apply (le_div_iff₀ hq).mp
    rw [add_mul, add_div]
    linarith

private theorem floor_half {x : ℝ} (hx : 2 ≤ x) : x/2 ≤ (⌊x⌋₊ : ℝ) := by
  linarith only [hx, Nat.lt_floor_add_one x]

private theorem eventually_log_le_linear {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, Real.log (2 + (N : ℝ)) ≤ c * N := by
  have hCast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hShift := tendsto_atTop_add_const_left atTop (2 : ℝ) hCast
  have hLog := hShift.eventually (Real.isLittleO_log_id_atTop.bound (half_pos hc))
  filter_upwards [hLog, eventually_ge_atTop (2 : ℕ)] with N hN hTwo
  change ‖Real.log (2 + (N : ℝ))‖ ≤ (c/2) * ‖(2 + (N : ℝ))‖ at hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 + N)] at hN
  have hTwoReal : (2 : ℝ) ≤ N := by exact_mod_cast hTwo
  calc
    Real.log (2 + (N : ℝ)) ≤ |Real.log (2 + (N : ℝ))| := le_abs_self _
    _ ≤ (c/2) * (2 + (N : ℝ)) := hN
    _ ≤ c * N := by nlinarith only [mul_le_mul_of_nonneg_left hTwoReal hc.le]

/-- Small fixed column density fits in the reciprocal lattice, with each column
and band using its original index in the prescribed scale. -/
theorem stationAngularGrid {h L A u D : ℝ} {p : ℕ} (hh : 0 < h) (hp : 0 < p)
    (hL : 0 < L) (hA : 0 < A) (hu : 0 < u) (hD : 0 < D) :
    ∃ δ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : Scale N,
      (k.cols : ℝ) * k.s ≤ δ * (N : ℝ)^2 →
      ∃ f : (Fin k.cols × Fin k.s) ↪ ℕ × ℕ, ∀ i,
        h * ((f i).1 : ℝ) / N ∈ Set.Ioo L (L+A) ∧
        (p : ℝ) * ((f i).2 : ℝ) / N ∈ Set.Ioo u (u+D) ∧
        |(p : ℝ) * ((f i).2 : ℝ) / N - stationBandCentre u D i.2| ≤ D/(4*k.s) := by
  have hpReal : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  let a := A/2/h
  let b := D/2/(p : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  let δ := (a/2) * (b/2)
  have hDensity : 0 < δ := by dsimp [δ]; positivity
  have hN : ∀ᶠ N : ℕ in atTop,
      2/a ≤ (N : ℝ) ∧ Real.log (2 + (N : ℝ)) ≤ (b/2) * N :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2/a)).and
      (eventually_log_le_linear (half_pos hb))
  obtain ⟨N₀, hTail⟩ := eventually_atTop.1 hN
  refine ⟨δ, hDensity, N₀, fun N hN k hCols => ?_⟩
  obtain ⟨hFirst, hLog⟩ := hTail N hN
  have hNPos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hFirst
  have hs : (0 : ℝ) < k.s := Nat.cast_pos.mpr k.usable.1
  let w := D/(k.s : ℝ)
  have hw : 0 < w := div_pos hD hs
  let r := ⌊a*(N : ℝ)⌋₊
  let t := ⌊w/2/(p : ℝ)*(N : ℝ)⌋₊
  have hRArg : 2 ≤ a*(N : ℝ) := by
    rw [mul_comm a]
    exact (div_le_iff₀ ha).mp hFirst
  have hTArgEq : w/2/(p : ℝ)*(N : ℝ) = b*N/k.s := by
    dsimp only [w, b]
    rw [div_right_comm D (k.s : ℝ) 2, div_right_comm (D/2) (k.s : ℝ) p, div_mul_eq_mul_div]
  have hTArg : 2 ≤ w/2/(p : ℝ)*(N : ℝ) := by
    rw [hTArgEq, le_div_iff₀ hs]
    linarith only [k.usable.2.1.trans hLog]
  have hrLow : (a/2)*N ≤ (r : ℝ) := by
    simpa only [r, mul_div_right_comm] using floor_half hRArg
  have htLow : (b/2)*N ≤ (t : ℝ)*k.s := by
    have h := floor_half hTArg
    rw [hTArgEq] at h
    have hMul := mul_le_mul_of_nonneg_right h hs.le
    rw [div_right_comm (b*N) (k.s : ℝ) 2, div_mul_cancel₀ _ hs.ne',
      mul_div_right_comm] at hMul
    simpa only [t, hTArgEq] using hMul
  have hCapacity : (k.cols : ℝ)*k.s ≤ ((r : ℝ)*t)*k.s := calc
    _ ≤ δ * (N : ℝ)^2 := hCols
    _ = ((a/2)*N) * ((b/2)*N) := by dsimp only [δ]; ring
    _ ≤ (r : ℝ) * ((t : ℝ)*k.s) := mul_le_mul hrLow htLow (by positivity) (by positivity)
    _ = _ := by ring
  have hFits : k.cols ≤ r*t := by
    exact_mod_cast le_of_mul_le_mul_right hCapacity hs

  let first : Fin r ↪ ℕ := latticeOffsets h N L (A/2)
  let start (j : Fin k.s) : ℝ := u + ((j.val : ℝ) + 1/4)*w
  let second (j : Fin k.s) : Fin t ↪ ℕ := latticeOffsets p N (start j) (w/2)
  have hSecond (j : Fin k.s) (y : Fin t) :
      start j < (p : ℝ) * (second j y : ℝ) / N ∧
        (p : ℝ) * (second j y : ℝ) / N ≤ start j + w/2 :=
    latticeOffsets_bounds hpReal hNPos (by dsimp [start]; positivity) (half_pos hw).le y
  have hBand (j : Fin k.s) (y : Fin t) :
      (p : ℝ) * (second j y : ℝ) / N ∈
        Set.Ioo (u + (j.val : ℝ)*w) (u + ((j.val : ℝ) + 1)*w) := by
    obtain ⟨hLower, hUpper⟩ := hSecond j y
    dsimp only [start] at hLower hUpper
    exact ⟨by linarith, by linarith⟩
  have hOrdered {j j' : Fin k.s} (hjj' : j < j') (y y' : Fin t) :
      (p : ℝ) * (second j y : ℝ) / N < (p : ℝ) * (second j' y' : ℝ) / N := by
    have hIndex : (j.val : ℝ) + 1 ≤ j'.val := by
      exact_mod_cast Nat.succ_le_of_lt (show j.val < j'.val from hjj')
    have hEdge := add_le_add_right (mul_le_mul_of_nonneg_right hIndex hw.le) u
    exact (hBand j y).2.trans_le (hEdge.trans (hBand j' y').1.le)
  let e : Fin k.cols ↪ Fin r × Fin t :=
    (Fin.castLEEmb hFits).trans finProdFinEquiv.symm.toEmbedding
  let f : (Fin k.cols × Fin k.s) ↪ ℕ × ℕ :=
    { toFun := fun i => (first (e i.1).1, second i.2 (e i.1).2)
      inj' := by
        rintro ⟨i, j⟩ ⟨i', j'⟩ hEq
        change (first (e i).1, second j (e i).2) =
          (first (e i').1, second j' (e i').2) at hEq
        have hSecondEq : second j (e i).2 = second j' (e i').2 := congrArg Prod.snd hEq
        have hFreqEq := congrArg (fun m : ℕ => (p : ℝ) * (m : ℝ) / N) hSecondEq
        have hBandEq : j = j' := by
          rcases lt_trichotomy j j' with hLt | hEqBand | hGt
          · exact ((hOrdered hLt _ _).ne hFreqEq).elim
          · exact hEqBand
          · exact ((hOrdered hGt _ _).ne hFreqEq.symm).elim
        subst j'
        have hRectEq : e i = e i' :=
          Prod.ext (first.injective (congrArg Prod.fst hEq)) ((second j).injective hSecondEq)
        exact Prod.ext (e.injective hRectEq) rfl }
  refine ⟨f, fun ⟨i, j⟩ => ?_⟩
  change h * (first (e i).1 : ℝ) / N ∈ Set.Ioo L (L+A) ∧
    (p : ℝ) * (second j (e i).2 : ℝ) / N ∈ Set.Ioo u (u+D) ∧
    |(p : ℝ) * (second j (e i).2 : ℝ) / N - stationBandCentre u D j| ≤ D/(4*k.s)
  obtain ⟨hFirstLower, hFirstUpper⟩ :=
    latticeOffsets_bounds hh hNPos hL.le (half_pos hA).le (e i).1
  have hFullBandLower : u ≤ u + (j.val : ℝ)*w := le_add_of_nonneg_right (by positivity)
  have hFullBandUpper : u + ((j.val : ℝ) + 1)*w ≤ u+D := by
    have hIndex : (j.val : ℝ) + 1 ≤ k.s := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    dsimp only [w]
    apply add_le_add_right
    calc
      ((j.val : ℝ) + 1) * (D/(k.s : ℝ)) ≤ (k.s : ℝ) * (D/(k.s : ℝ)) :=
        mul_le_mul_of_nonneg_right hIndex hw.le
      _ = D := mul_div_cancel₀ _ hs.ne'
  refine ⟨⟨hFirstLower, hFirstUpper.trans_lt (by linarith)⟩,
    ⟨hFullBandLower.trans_lt (hBand j (e i).2).1,
      (hBand j (e i).2).2.trans_le hFullBandUpper⟩, ?_⟩
  have hRadius : D/(4*(k.s : ℝ)) = w/4 := by rw [div_div, mul_comm (k.s : ℝ)]
  rw [hRadius, abs_le]
  obtain ⟨hLower, hUpper⟩ := hSecond j (e i).2
  dsimp only [stationBandCentre]
  change -(w/4) ≤ (p : ℝ) * (second j (e i).2 : ℝ) / N - (u + ((j.val : ℝ) + 1/2)*w) ∧
    (p : ℝ) * (second j (e i).2 : ℝ) / N - (u + ((j.val : ℝ) + 1/2)*w) ≤ w/4
  dsimp only [start] at hLower hUpper
  exact ⟨by linarith, by linarith⟩


end QG.Scalar.Measurements.Stations
