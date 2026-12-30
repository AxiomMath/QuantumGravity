import QG.Canonical.Stations

/-! A finite product mesh contained in the closed station prior. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}

private def pilotMeshLast (r : ℝ) (N : ℕ) : ℕ := ⌈2*r⌉₊ * N^5

private def pilotMeshCoordinate (v r : ℝ) (N i : ℕ) : ℝ :=
  min (v+r) (v-r + (i : ℝ)/(N : ℝ)^5)

private theorem pilotMeshCoordinate_mem {v r : ℝ} (hr : 0 ≤ r) (N i : ℕ) :
    pilotMeshCoordinate v r N i ∈ Icc (v-r) (v+r) := by
  exact ⟨le_min (by linarith) (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩

private theorem pilotMeshCoordinate_near {v r t : ℝ} (ht : t ∈ Icc (v-r) (v+r))
    {N : ℕ} (hN : 0 < N) :
    ∃ i : Fin (pilotMeshLast r N + 1),
      |pilotMeshCoordinate v r N i.val - t| ≤ (N : ℝ)^(-5 : ℤ) := by
  let n : ℝ := (N : ℝ)^5
  have hn : 0 < n := pow_pos (Nat.cast_pos.mpr hN) _
  let y := (t-(v-r))*n
  have hy : 0 ≤ y := mul_nonneg (sub_nonneg.mpr ht.1) hn.le
  have hyTop : y ≤ (pilotMeshLast r N : ℝ) := by
    have hWidth : t-(v-r) ≤ 2*r := by linarith [ht.2]
    simp only [pilotMeshLast, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (hWidth.trans (Nat.le_ceil _)) hn.le
  let i : Fin (pilotMeshLast r N + 1) := ⟨⌊y⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hyTop)⟩
  have hi₁ : ((i.val : ℝ)/n) ≤ t-(v-r) := (div_le_iff₀ hn).2 (Nat.floor_le hy)
  have hi₂ : (t-(v-r))*n < (i.val : ℝ)+1 := Nat.lt_floor_add_one y
  have hNode : v-r + (i.val : ℝ)/n ≤ t := by linarith
  have hErr : t-(v-r + (i.val : ℝ)/n) ≤ 1/n := by
    apply (le_div_iff₀ hn).2
    have hCancel : (i.val : ℝ)/n * n = i.val := div_mul_cancel₀ _ hn.ne'
    linarith only [hi₂, hCancel, mul_sub (t - (v-r)) ((i.val : ℝ)/n) n]
  have hMesh : (N : ℝ)^(-5 : ℤ) = 1/n := by
    rw [zpow_neg, one_div]
    exact congrArg Inv.inv (zpow_natCast (N : ℝ) 5)
  refine ⟨i, ?_⟩
  rw [pilotMeshCoordinate, min_eq_right (hNode.trans ht.2), abs_of_nonpos (sub_nonpos.mpr hNode), hMesh]
  simpa only [neg_sub] using hErr

private def pilotMeshNode (P : Prior e χ b H) (N : ℕ)
    (i : Fin (pilotMeshLast P.radius N + 1) × Fin (pilotMeshLast P.radius N + 1)) : P.box :=
  ⟨(pilotMeshCoordinate P.center.1 P.radius N i.1.val,
    pilotMeshCoordinate P.center.2 P.radius N i.2.val), by
    have hBounds (v : ℝ) (j : ℕ) : |pilotMeshCoordinate v P.radius N j - v| ≤ P.radius := by
      have hMem := pilotMeshCoordinate_mem (v := v) P.positive.1.le N j
      exact abs_le.mpr ⟨by linarith [hMem.1], by linarith [hMem.2]⟩
    change _ ∈ Metric.closedBall P.center P.radius
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (hBounds _ _) (hBounds _ _)⟩

/-- The mesh includes the separately chosen prediction for the initial rim pair. -/
def pilotGrid (N : ℕ) (rim : P.box) : Finset P.box :=
  insert rim (Finset.univ.image (pilotMeshNode P N))

theorem rim_mem_pilotGrid (N : ℕ) (rim : P.box) : rim ∈ pilotGrid N rim := by
  simp [pilotGrid]

theorem pilotGrid_near {N : ℕ} (hN : 0 < N) (rim β : P.box) :
    ∃ u ∈ pilotGrid N rim, ‖u.val-β.val‖ ≤ (N : ℝ)^(-5 : ℤ) := by
  have hDist : max |β.val.1-P.center.1| |β.val.2-P.center.2| ≤ P.radius := by
    have hMem : β.val ∈ Metric.closedBall P.center P.radius := β.property
    simpa only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq] using hMem
  have h₁ : β.val.1 ∈ Icc (P.center.1-P.radius) (P.center.1+P.radius) := by
    have h := abs_le.mp ((le_max_left _ _).trans hDist)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have h₂ : β.val.2 ∈ Icc (P.center.2-P.radius) (P.center.2+P.radius) := by
    have h := abs_le.mp ((le_max_right _ _).trans hDist)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨i, hi⟩ := pilotMeshCoordinate_near h₁ hN
  obtain ⟨j, hj⟩ := pilotMeshCoordinate_near h₂ hN
  refine ⟨pilotMeshNode P N (i,j), Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(i,j), Finset.mem_univ _, rfl⟩), ?_⟩
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le hi hj

/-- An explicit cardinality constant depending only on the prior radius. -/
theorem pilotGrid_card_le {N : ℕ} (hN : 0 < N) (rim : P.box) :
    (pilotGrid N rim).card ≤ ((⌈2*P.radius⌉₊+1)^2+1) * N^10 := by
  let m := pilotMeshLast P.radius N + 1
  have hCount : (Finset.univ.image (pilotMeshNode P N)).card ≤ m^2 := by
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, pow_two] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin m × Fin m)))
        (f := pilotMeshNode P N))
  have hPow : 1 ≤ N^5 := Nat.one_le_pow 5 N hN
  have hM : m ≤ (⌈2*P.radius⌉₊+1)*N^5 := by
    dsimp only [m, pilotMeshLast]
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_left hPow _
  calc
    _ ≤ (Finset.univ.image (pilotMeshNode P N)).card + 1 := Finset.card_insert_le _ _
    _ ≤ m^2 + 1 := by gcongr
    _ ≤ ((⌈2*P.radius⌉₊+1)*N^5)^2 + N^10 := by
      gcongr
      exact Nat.one_le_pow 10 N hN
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
