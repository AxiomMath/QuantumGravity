import QG.Scalar.Geometry.Radial.Mesh.RadialMeshStageInstallPhysical

/-! Rank of the actual scalar and tensor coordinates in the scheduled read. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Scalar.Geometry QG.Canonical.BH.FractionSymbol

/-- Count both species using all retained scalar and Cartesian tensor
columns, including the multiplicity of the log windows. -/
theorem regularHeatScheduledTube_rank_columns (s : Schedule) (j : ℕ) :
    let N := ⌈s.band j ^ (32 : ℕ)⌉₊
    (nativeRadialMeshSpeciesCoordinates s j).modes.d ≤
      10 * (nativeRadialMeshWindows s j).count * ((2 * N + 1) * (N + 1) * (2 * N + 1)) := by
  let W := nativeRadialMeshWindows s j
  let N := ⌈s.band j ^ (32 : ℕ)⌉₊
  have hRank : (nativeRadialMeshSpeciesCoordinates s j).modes.d ≤
      Fintype.card ((Fin W.count × W.Cutoff) ⊕ ((Fin W.count × W.Cutoff) × (Axis × Axis))) :=
    (nativeRadialMeshSpeciesCoordinates s j).rankBound
  have hCutoff : Fintype.card W.Cutoff ≤ (2 * N + 1) * (N + 1) * (2 * N + 1) := by
    rw [Fintype.card_coe]
    exact radialMesh_card_cutoff N
  refine hRank.trans ?_
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  calc
    _ = 10 * W.count * Fintype.card W.Cutoff := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hCutoff

/-- The installed rank has a fixed polynomial upper bound in the
bandwidth, with a separate linear factor in the scheduled depth. -/
theorem regularHeatScheduledTube_rank_polynomial (s : Schedule) (j : ℕ) :
    ((nativeRadialMeshSpeciesCoordinates s j).modes.d : ℝ) ≤
      (750 * (4 / Real.log 2 + 3)) * s.band j ^ (97 : ℕ) * (s.m j : ℝ) := by
  let b := s.band j
  let m : ℝ := s.m j
  let N := ⌈b ^ (32 : ℕ)⌉₊
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hbr : Real.log (r j) ≤ b := by linarith [s.aperture j]
  have hb : 1 ≤ b := by linarith [s.aperture j, Real.log_nonneg hr]
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hm : 1 ≤ m := by
    have hm₀ : 0 < s.m j := by
      exact_mod_cast (s.slow (fun j => (s.m j : ℝ)) (by simp)).2.2 j
    have hOne : 1 ≤ s.m j := Nat.succ_le_iff.mpr hm₀
    change (1 : ℝ) ≤ (s.m j : ℝ)
    exact_mod_cast hOne
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcount := nativeRadialMeshWindows_count s j
  change ((nativeRadialMeshWindows s j).count : ℝ) ≤
    2 * (radialMeshLog b - radialMeshLog ((r j ^ s.m j)⁻¹)) + 3 at hcount
  rw [radialMeshLog, radialMeshLog, Real.log_inv, Real.log_pow, ← sub_div, sub_neg_eq_add] at hcount
  have hlogb : Real.log b ≤ b := (Real.log_le_sub_one_of_pos hb₀).trans (by linarith)
  have hbm : b ≤ b * m := le_mul_of_one_le_right hb₀.le hm
  have hmb : m * Real.log (r j) ≤ b * m := by
    rw [mul_comm b m]
    exact mul_le_mul_of_nonneg_left hbr (zero_le_one.trans hm)
  have hcount' : ((nativeRadialMeshWindows s j).count : ℝ) ≤ (4 / Real.log 2 + 3) * b * m := by
    apply hcount.trans
    calc
      _ ≤ 2 * ((2 * (b * m)) / Real.log 2) + 3 := by
        gcongr
        linarith
      _ ≤ _ := by
        have hOne : 1 ≤ b * m := hb.trans hbm
        calc
          _ = (4 / Real.log 2) * b * m + 3 := by ring
          _ ≤ (4 / Real.log 2) * b * m + 3 * (b * m) := by linarith
          _ = _ := by ring
  have hB : 1 ≤ b ^ (32 : ℕ) := one_le_pow₀ hb
  have hN : (N : ℝ) ≤ 2 * b ^ (32 : ℕ) := by
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ b ^ (32 : ℕ) by positivity)).le
    change (N : ℝ) ≤ b ^ (32 : ℕ) + 1 at hceil
    linarith
  have hN₁ : 2 * (N : ℝ) + 1 ≤ 5 * b ^ (32 : ℕ) := by linarith
  have hN₂ : (N : ℝ) + 1 ≤ 3 * b ^ (32 : ℕ) := by linarith
  have hRank := regularHeatScheduledTube_rank_columns s j
  change _ ≤ 10 * _ * ((2 * N + 1) * (N + 1) * (2 * N + 1)) at hRank
  calc
    _ ≤ 10 * ((nativeRadialMeshWindows s j).count : ℝ) *
        ((2 * (N : ℝ) + 1) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1)) := by exact_mod_cast hRank
    _ ≤ 10 * ((4 / Real.log 2 + 3) * b * m) *
        ((5 * b ^ (32 : ℕ)) * (3 * b ^ (32 : ℕ)) * (5 * b ^ (32 : ℕ))) := by gcongr
    _ = _ := by ring

/-- The rank in the finite Taylor collar is subpower at the physical
dyads, as are the bandwidth and depth from which it is constructed. -/
theorem regularHeatScheduledTube_rank_subpower (s : Schedule) :
    subpower atTop r (fun j => ((nativeRadialMeshSpeciesCoordinates s j).modes.d : ℝ)) 0 := by
  intro ε hε
  let C : ℝ := 750 * (4 / Real.log 2 + 3)
  let α := ε / 99
  have hα : 0 < α := by dsimp [α]; positivity
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [(s.slow s.band (by simp)).2.1 α hα,
    (s.slow (fun j => (s.m j : ℝ)) (by simp)).2.1 α hα,
    ((tendsto_rpow_atTop hα).comp hr).eventually_ge_atTop C] with j hb hm hC
  have hr₀ : 0 < r j := by unfold r; positivity
  have hb₀ := (s.slow s.band (by simp)).2.2 j
  have hm₀ : (0 : ℝ) ≤ s.m j := Nat.cast_nonneg _
  rw [zero_add, abs_of_pos hb₀] at hb
  rw [zero_add, abs_of_nonneg hm₀] at hm
  rw [zero_add, abs_of_nonneg (Nat.cast_nonneg _)]
  refine (regularHeatScheduledTube_rank_polynomial s j).trans ?_
  calc
    _ ≤ r j ^ α * (r j ^ α) ^ (97 : ℕ) * r j ^ α := by
      gcongr
      exact hC
    _ = r j ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr₀.le, ← Real.rpow_add hr₀, ← Real.rpow_add hr₀]
      congr 1
      dsimp [α]
      ring

/-- The same rank budget applies to the coordinates of the physical-mesh
installation preserving the original calibrated projector. -/
theorem regularHeatScheduledTube_installed_rank_subpower {s : Schedule} (S : ∀ j, Stage s j)
    (hSame : ∀ j z, Amplitude z → nativeRadialPhysicalProject s j z = (S j).project z) :
    subpower atTop r
      (fun j => ((installNativeRadialPhysicalMesh (S j) (hSame j)).modes.d : ℝ)) 0 :=
  regularHeatScheduledTube_rank_subpower s

end QG.Scalar.Fields
