import QG.Canonical.CurrentForm

/-! Pointwise comparison of the first-order and ADM densities. -/

noncomputable section

namespace QG.Canonical.Energy

open QG.ScalarModel QG.Geometry QG.Geometry.SpatialSimilarity

variable {c : Constants} {y : Amp} {a : Aux}

private theorem current_finsetSum {ι : Type*} (s : Finset ι) {V : ι → Vector3}
    (hV : ∀ i ∈ s, Current (V i)) : Current (∑ i ∈ s, V i) := by
  intro k
  rw [show (∑ i ∈ s, V i) k = (fun x => ∑ i ∈ s, V i k x) from
    funext fun x => by simp only [Finset.sum_apply]]
  exact ContDiff.sum fun i hi => hV i hi k

private theorem divergence_finsetSum {ι : Type*} (s : Finset ι) {V : ι → Vector3}
    (hV : ∀ i ∈ s, Current (V i)) (x : Space3) :
    divergence (∑ i ∈ s, V i) x = ∑ i ∈ s, divergence (V i) x := by
  have hD (k : Axis) : partialD ((∑ i ∈ s, V i) k) k x =
      ∑ i ∈ s, partialD (V i k) k x := by
    rw [show (∑ i ∈ s, V i) k = (fun z => ∑ i ∈ s, V i k z) from
      funext fun z => by simp only [Finset.sum_apply]]
    exact partialD_sum s (fun i hi => (hV i hi k).differentiable one_ne_zero x) k
  simp only [divergence, hD]
  exact Finset.sum_comm

private theorem boundary_current_and_divergence (h : RegularPoint c y a) (x : Space3) :
    let H := (data y).metric c (potentials a)
    let P := (data y).momentum c (potentials a)
    let F := flux H
    let L : Vector3 := fun k z => a.2.1 z * F k z
    let W (i : Axis) : Vector3 := fun k z => a.2.2 i z * momentumVector H P i k z
    Current (boundary c y a) ∧
      divergence (boundary c y a) x =
        c.gamma⁻¹ * (divergence F x + 2 * grad2 a.1.1 x + divergence L x) +
          2 * ∑ i, divergence (W i) x := by
  dsimp only
  let H := (data y).metric c (potentials a)
  let P := (data y).momentum c (potentials a)
  let F := flux H
  let L : Vector3 := fun k z => a.2.1 z * F k z
  let W (i : Axis) : Vector3 := fun k z => a.2.2 i z * momentumVector H P i k z
  have hF : Current F := flux_current h.metric (fun z => (h.positive z).det_pos)
  have hU : Current (partialD a.1.1) := fun k => partialD_smooth (m := 1) h.u k
  have hL : Current L := fun k => h.n.mul (hF k)
  have hW (i : Axis) : Current (W i) := fun k =>
    (h.v i).mul (momentumVector_current (h.metric.of_le (by decide)) h.momentum i k)
  have hScalar := (hF.add (hU.scale 2)).add hL
  have hVector : Current (∑ i, W i) := current_finsetSum Finset.univ (fun i _ => hW i)
  refine ⟨(hScalar.scale _).add (hVector.scale _), ?_⟩
  change divergence (c.gamma⁻¹ • (F + (2 : ℝ) • partialD a.1.1 + L) +
    (2 : ℝ) • (∑ i, W i)) x = c.gamma⁻¹ * (divergence F x + 2 * grad2 a.1.1 x +
      divergence L x) + 2 * ∑ i, divergence (W i) x
  rw [Current.div_add (hScalar.scale _) (hVector.scale _), div_scale, div_scale,
    Current.div_add (hF.add (hU.scale 2)) hL, Current.div_add hF (hU.scale 2), div_scale,
    divergence_finsetSum Finset.univ (fun i _ => hW i)]
  rfl

theorem boundary_current (h : RegularPoint c y a) : Current (boundary c y a) :=
  (boundary_current_and_divergence h 0).1

private theorem integrand_eq_residuals (h : RegularPoint c y a) (r : Space3 → Tensor) (x : Space3) :
    QG.ScalarModel.integrand c y r a x =
      (1 + a.2.1 x) * scalarResidual c (data y) (potentials a) x +
        (∑ i, a.2.2 i x * momentumResidual c (data y) (potentials a) x i) -
        2 * grad2 a.1.1 x / c.gamma + source c y r a x := by
  let H := spatialMetric c y a
  let P := spatialMomentum c y a
  let N := 1 + a.2.1 x
  let V : Axis → ℝ := fun i => a.2.2 i x
  let s := Real.sqrt (H x).det
  let π := velocity y sc x
  let d := fun i => partialD (position y sc) i x
  let M (j : Axis) := ∑ k, (partialD (fun z => P z j k) k x +
    ∑ l, gamma3 H x j k l * P x k l)
  have hpos : (H x).PosDef := h.positive x
  have hSource : scalarHamiltonian y (liftMetric c y a x + r x) x =
      scalarHamiltonian y (liftMetric c y a x) x + source c y r a x := by
    unfold source
    ring
  have hMatter : scalarHamiltonian y (liftMetric c y a x + r x) x =
      N * (π ^ 2 / (2 * s) + s / 2 * (∑ i, ∑ j, (H x)⁻¹ i j * d i * d j)) +
      π * (∑ i, V i * d i) + source c y r a x := by
    rw [hSource, scalarHamiltonian, liftMetric, spatialBlock_assemble,
      lapseOf_assemble _ _ _ hpos (h.lapse x), shiftOf_assemble _ _ _ hpos]
  have hMomentum (i : Axis) : a.2.2 i x * momentumResidual c (data y) (potentials a) x i =
      -2 * (∑ j, V i * H x i j * M j) + π * (V i * d i) := by
    rw [momentumResidual, metric_data c y a, momentum_data c y a]
    change V i * (-2 * (∑ j, H x i j * M j) + π * d i) = _
    have hPull : (∑ j, V i * H x i j * M j) = V i * (∑ j, H x i j * M j) := by
      simp only [mul_assoc, Finset.mul_sum]
    rw [hPull]
    ring
  have hShiftSum :
      (∑ i, a.2.2 i x * momentumResidual c (data y) (potentials a) x i) =
        -2 * (∑ i, ∑ j, V i * H x i j * M j) + π * (∑ i, V i * d i) := by
    simp only [hMomentum, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold QG.ScalarModel.integrand
  rw [hMatter, hShiftSum, scalarResidual, metric_data c y a, momentum_data c y a]
  dsimp only [N, s, π, d, H, V, M, P, data]
  ring

theorem density_eq_integrand_add_divergence (h : RegularPoint c y a)
    (r : Space3 → Tensor) (x : Space3) :
    density c y r a x = QG.ScalarModel.integrand c y r a x + divergence (boundary c y a) x := by
  let z := data y
  let p := potentials a
  have hSymm (w : Space3) : (z.metric c p w).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (h.positive w).1
  have hDet (w : Space3) : 0 < (z.metric c p w).det := (h.positive w).det_pos
  have hCurvature : curvatureVolume (z.metric c p) x =
      divergence (flux (z.metric c p)) x +
        connBulk (densInv (z.metric c p) x) (gamma3 (z.metric c p) x) :=
    curvatureVolume_eq_div_connFlux_add_connBulk h.metric hSymm hDet x
  have hBulk : bulk c z p x =
      scalarResidual c z p x + divergence (flux (z.metric c p)) x / c.gamma := by
    rw [bulk, z.scalarResidual_eq, hCurvature]
    ring
  have hLapse := lapse_eq c z p a.2.1 h.metric hSymm hDet h.n x
  have hShift (i : Axis) := shift_eq c z p i (a.2.2 i) h.metric hDet h.momentum h.symmetric (h.v i) x
  simp only [z, p] at hShift
  rw [density, hBulk, hLapse, integrand_eq_residuals h, (boundary_current_and_divergence h x).2]
  simp only [hShift, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end QG.Canonical.Energy
