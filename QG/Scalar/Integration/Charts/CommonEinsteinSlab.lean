import QG.Scalar.Geometry.Flow.EinsteinFlow

/-! Restrict the radius, entrance size and signed time of the selected Einstein flow. -/

noncomputable section

open Set

namespace QG.Scalar.Integration

open ScalarModel QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option maxHeartbeats 1200000 in
/-- All three common slab bounds can be met with the same selected flow,
stationary energy, lift and gradient. The enlarged signed time domain in
`EinsteinFlow` and every higher Sobolev estimate are preserved. -/
theorem exists_einsteinFlow_with_gradient {c : Constants} (F : EinsteinFlow c)
    {r d τ : ℝ} (hr : 0 < r) (hd : 0 < d) (hτ : 0 < τ) :
    ∃ A : EinsteinFlow c, A.flow = F.flow ∧ A.base = F.base ∧
      A.gradient.grad = F.gradient.grad ∧ A.gradient.linearization = F.gradient.linearization ∧
      A.radius ≤ r ∧ A.size ≤ d ∧ A.time ≤ τ := by
  let S := strongBranchOf F.gradient (lt_min F.positive hr)
  have hS : S.radius ≤ min F.radius r := min_le_right _ _
  obtain ⟨C, hC, hStable⟩ := F.stable
  let H : HamiltonianBranch c := {
    toStrongBranch := S
    stable := ⟨C, hC, fun hs => hStable (hs.trans (hS.trans (min_le_left _ _)))⟩ }
  let G := max F.growth S.bound
  have hG : 0 < G := zero_lt_one.trans_le (S.bound_ge_one.trans (le_max_right _ _))
  let D := min (min F.size d) (S.radius / (4 * G))
  let T := min F.time τ
  have hD : 0 < D := lt_min (lt_min F.sizes.1 hd) (div_pos S.positive (by positivity))
  have hDF : D ≤ F.size := (min_le_left _ _).trans (min_le_left _ _)
  have hδ (δ : ℝ) (h : δ ∈ Ioc 0 (2 * D)) : δ ∈ Ioc 0 (2 * F.size) :=
    ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left hDF (by norm_num))⟩
  have hTime {δ t : ℝ} (hδ₀ : 0 ≤ δ) (ht : |t| ≤ 4 * T / δ) :
      |t| ≤ 4 * F.time / δ :=
    ht.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hδ₀)
  have hGD : D * (4 * G) ≤ S.radius :=
    (le_div_iff₀ (by positivity : 0 < 4 * G)).mp (min_le_right _ _)
  have hCap : G * D < S.radius := by nlinarith [S.positive]
  let A : EinsteinFlow c := {
    toHamiltonianBranch := H
    size := D
    time := T
    growth := G
    sizes := ⟨hD, lt_min F.sizes.2.1 hτ, le_max_right _ _, hCap⟩
    flow := F.flow
    solved := by
      intro y hy δ hyδ hδD
      obtain ⟨hSol, hSize⟩ := F.solved y hy δ hyδ (hδ δ hδD)
      have hB (t : ℝ) (ht : |t| ≤ 4 * T / δ) : xNorm 6 (F.flow y t) ≤ G * δ :=
        (hSize t (hTime hδD.1.le ht)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδD.1.le)
      refine ⟨⟨hSol.1, fun t ht => ?_⟩, hB⟩
      have ht' := hTime hδD.1.le (abs_le.mpr ht)
      obtain ⟨hb, hs, hEq⟩ := hSol.2 t (abs_le.mp ht')
      have h2 : xNorm 2 (F.flow y t) ≤ xNorm 6 (F.flow y t) := (lower_X (by decide) (hs 6)).2
      have hLimit : G * δ ≤ G * (2 * D) := mul_le_mul_of_nonneg_left hδD.2 hG.le
      have hEnd : G * (2 * D) < S.radius := by nlinarith [S.positive]
      exact ⟨⟨hb.1, (h2.trans ((hB _ (abs_le.mpr ht)).trans hLimit)).trans_lt hEnd⟩, hs, hEq⟩
    uniform := by
      intro δ hδD L
      obtain ⟨M, hM⟩ := F.uniform δ (hδ δ hδD) L
      exact ⟨M, fun y hy hs hl t ht => hM y hy hs hl t (hTime hδD.1.le ht)⟩ }
  exact ⟨A, rfl, rfl, rfl, rfl, hS.trans (min_le_right _ _),
    (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩

theorem exists_einsteinFlow_on_commonSlab {c : Constants} (F : EinsteinFlow c)
    {r d τ : ℝ} (hr : 0 < r) (hd : 0 < d) (hτ : 0 < τ) :
    ∃ A : EinsteinFlow c, A.flow = F.flow ∧ A.base = F.base ∧
      A.radius ≤ r ∧ A.size ≤ d ∧ A.time ≤ τ := by
  obtain ⟨A, hf, hb, _, _, hA⟩ := exists_einsteinFlow_with_gradient F hr hd hτ
  exact ⟨A, hf, hb, hA⟩

end QG.Scalar.Integration
