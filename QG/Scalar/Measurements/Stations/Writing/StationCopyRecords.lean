import QG.Scalar.Measurements.Stations.Writing.StationCopySlice

/-! Uniform equipment tests for one copied evolution and for finite families of records. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Witness
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {K Y : Hilbert}

/-- The finite record comparison uses the two total squared-norm bounds and the
total squared error, with no factor depending on the number of records. -/
theorem StationCopy.records (P : StationCopy x) (R : Split x.H K Y)
    {α : Type} [Fintype α] (U V : α → Op Y) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ z : K.E, ∑ i, ‖U i (R.pair x.o z)‖^2 ≤ ‖z‖^2)
    (hv : ∀ z : K.E, ∑ i, ‖V i (R.pair x.o z)‖^2 ≤ ‖z‖^2)
    (h : ∀ z : K.E, ∑ i, ‖V i (R.pair x.o z) -
      (P.install R).pair (U i (R.pair x.o z)) P.z‖^2 ≤ (δ*‖z‖)^2)
    (B : α → Op K) (hB : ∀ i, ‖B i‖ ≤ 1) :
    ‖(∑ i, stationVacuum x R (sandwich (U i) (R.right.pull (B i)))) -
      (∑ i, stationVacuum x R (sandwich (V i) (R.right.pull (B i))))‖ ≤ 2*δ := by
  let v (z : K.E) := R.pair x.o z
  let p (i : α) (z : K.E) := (P.install R).pair (U i (v z)) P.z
  let q (i : α) (z : K.E) := V i (v z)
  let e (i : α) (z : K.E) := q i z - p i z
  let T (i : α) := R.right.pull (B i)
  have hT (i : α) (w : Y.E) : ‖T i w‖ ≤ ‖w‖ :=
    ((T i).le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((pullNorm R.right.toOperation (B i)).trans (hB i)))
  have hInner (i : α) (u w : Y.E) : ‖⟪u, T i w⟫_ℂ‖ ≤ ‖u‖ * ‖w‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hT i w) (norm_nonneg _))
  have hLift (i : α) (y z : K.E) :
      ⟪U i (v y), T i (U i (v z))⟫_ℂ = ⟪p i y, T i (p i z)⟫_ℂ := by
    have hApply : T i (p i z) = (P.install R).pair (T i (U i (v z))) P.z := by
      calc
        _ = (P.install R).left.pull (T i) (p i z) :=
          congrArg (fun A : Op Y => A (p i z)) (P.equipment R (B i)).symm
        _ = _ := (P.install R).first (T i) (U i (v z)) P.z
    have hUnitInner : ⟪P.z, P.z⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, P.unit]
    rw [hApply]
    change _ = ⟪(P.install R).pair (U i (v y)) P.z,
      (P.install R).pair (T i (U i (v z))) P.z⟫_ℂ
    rw [(P.install R).inner, hUnitInner, mul_one]
  have hGap (i : α) (y z : K.E) :
      ‖⟪p i y, T i (p i z)⟫_ℂ - ⟪q i y, T i (q i z)⟫_ℂ‖ ≤
        ‖e i y‖ * ‖p i z‖ + ‖q i y‖ * ‖e i z‖ := by
    have hDiff : ⟪p i y, T i (p i z)⟫_ℂ - ⟪q i y, T i (q i z)⟫_ℂ =
        -(⟪e i y, T i (p i z)⟫_ℂ + ⟪q i y, T i (e i z)⟫_ℂ) := by
      simp only [e, map_sub, inner_sub_left, inner_sub_right]
      abel
    rw [hDiff, norm_neg]
    exact norm_add_le_of_le (hInner i _ _) (hInner i _ _)
  have hCross (a b : α → ℝ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
      (ha : ∑ i, (a i)^2 ≤ r^2) (hb : ∑ i, (b i)^2 ≤ s^2) :
      ∑ i, a i * b i ≤ r*s := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b).trans ?_
    exact mul_le_mul
      (by simpa only [Real.sqrt_sq hr] using Real.sqrt_le_sqrt ha)
      (by simpa only [Real.sqrt_sq hs] using Real.sqrt_le_sqrt hb)
      (Real.sqrt_nonneg _) hr
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (mul_nonneg (by norm_num) hδ)
  intro z y hz hy
  change (⟪_, y⟫_ℂ).re ≤ 2*δ
  rw [← inner_conj_symm, Complex.conj_re]
  apply (Complex.re_le_norm _).trans
  simp only [sub_apply, inner_sub_right, sum_apply, inner_sum, stationVacuum, sandwichEntry]
  change ‖(∑ i, ⟪U i (v y), T i (U i (v z))⟫_ℂ) -
    (∑ i, ⟪q i y, T i (q i z)⟫_ℂ)‖ ≤ _
  simp only [hLift, ← Finset.sum_sub_distrib]
  have hpMass : ∑ i, ‖p i z‖^2 ≤ (1 : ℝ)^2 := by
    simpa only [p, pairNorm, P.unit, mul_one, hz, v] using hu z
  have hqMass : ∑ i, ‖q i y‖^2 ≤ (1 : ℝ)^2 := by
    simpa only [q, hy, v] using hv y
  have hErr (w : K.E) (hw : ‖w‖ = 1) : ∑ i, ‖e i w‖^2 ≤ δ^2 := by
    simpa only [e, p, q, v, hw, mul_one] using h w
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hGap i y z).trans ?_)
  rw [Finset.sum_add_distrib]
  exact (add_le_add (hCross _ _ hδ zero_le_one (hErr y hy) hpMass)
    (hCross _ _ zero_le_one hδ hqMass (hErr z hz))).trans_eq (by ring)

/-- One unitary branch gives the same uniform equipment bound. -/
theorem StationCopy.test (P : StationCopy x) (R : Split x.H K Y)
    (U V : Unitary Y Y) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ z : K.E, ‖V (R.pair x.o z) -
      (P.install R).pair (U (R.pair x.o z)) P.z‖ ≤ δ*‖z‖)
    (B : Op K) (hB : ‖B‖ ≤ 1) :
    ‖stationVacuum x R (sandwich (unitaryOp U) (R.right.pull B)) -
      stationVacuum x R (sandwich (unitaryOp V) (R.right.pull B))‖ ≤ 2*δ := by
  have hMass (W : Unitary Y Y) (z : K.E) :
      (∑ _ : Unit, ‖unitaryOp W (R.pair x.o z)‖^2) ≤ ‖z‖^2 := by
    change (∑ _ : Unit, ‖W (R.pair x.o z)‖^2) ≤ _
    rw [W.norm_map, pairNorm, Cutoffs.vacuumNorm x.D, one_mul]
    simp
  have hErr (z : K.E) : (∑ _ : Unit, ‖unitaryOp V (R.pair x.o z) -
      (P.install R).pair (unitaryOp U (R.pair x.o z)) P.z‖^2) ≤ (δ*‖z‖)^2 := by
    change (∑ _ : Unit, ‖V (R.pair x.o z) - (P.install R).pair (U (R.pair x.o z)) P.z‖^2) ≤ _
    simpa using pow_le_pow_left₀ (norm_nonneg _) (h z) 2
  simpa using P.records R (fun _ : Unit => unitaryOp U) (fun _ => unitaryOp V) hδ
    (hMass U) (hMass V) hErr (fun _ => B) (fun _ => hB)

end QG.Scalar.Measurements.Stations
