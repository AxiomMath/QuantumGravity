import QG.Scalar.Geometry.MassVariation.MassRayMargin
import QG.Scalar.Geometry.MassVariation.MassRayCoefficient

/-! The actual continuation centres supply the bounded coefficient values
and a determinant floor used by the mass-ray argument. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.Calibration

private theorem exists_norm_bound_of_cobounded_end {E : Type*} [NormedAddCommGroup E]
    {F : Space3 → E} (hF : Continuous F) {u : E}
    (he : Tendsto F (Bornology.cobounded Space3) (𝓝 u)) :
    ∃ B : ℝ, ∀ x, ‖F x‖ ≤ B := by
  have hh := he.eventually (Metric.ball_mem_nhds u zero_lt_one)
  rw [Metric.cobounded_eq_cocompact] at hh
  obtain ⟨K, hK, htail⟩ := mem_cocompact.mp hh
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max B (1 + ‖u‖), fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hB x hx).trans (le_max_left _ _)
  · have ht : F x ∈ Metric.ball u 1 := htail hx
    rw [Metric.mem_ball, dist_eq_norm] at ht
    calc
      ‖F x‖ = ‖(F x - u) + u‖ := by rw [sub_add_cancel]
      _ ≤ ‖F x - u‖ + ‖u‖ := norm_add_le _ _
      _ ≤ 1 + ‖u‖ := add_le_add ht.le le_rfl
      _ ≤ max B (1 + ‖u‖) := le_max_right _ _

/-- Each actual radial entrance has bounded ADM coefficient values and a
positive spatial determinant floor on all Euclidean physical space. -/
theorem continuation_centre_value_margin {P : ScalarModel.BH.Shape} {δ J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} (A : Canonical.BH.Continuation g J) (t : ℝ) :
    ∃ R, ∃ m > (0 : ℝ), ∀ x,
      let V := baseDensityValues units (A.y t) (A.a t) x
      ‖V.coords‖ ≤ R ∧ m ≤ (DensityValues.ofCoords V.coords).metric.det := by
  let ψ (x : Space3) := conf (A.D t) ‖x‖
  let a := A.a t
  let V (x : Space3) := baseDensityValues units (A.y t) a x
  obtain ⟨hy, _, _, hfield, _, hstat, _⟩ := A.lift t
  obtain ⟨hmetric, _, hψ, hψEnd⟩ := conformal_stationary_geometry hstat hy
    (fun x => (hfield x).1) (fun x => Real.sqrt_nonneg _)
  have hV (x : Space3) : (V x).coords = ((fun i j => ψ x ^ 4 * (1 : Mat3) i j), a.2.1 x, fun i => a.2.2 i x) := by
    change (((Energy.data (A.y t)).metric units (Energy.potentials a) x : Mat3), _, _) = _
    rw [Energy.metric_data, hmetric]
    rfl
  have hu := hstat.regular a.2.1 (by simp [a, auxFields])
  have hY (i : Axis) := hstat.regular (a.2.2 i) (by
    change a.2.2 i ∈ auxFields a
    exact List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  have hc : Continuous (fun x => (V x).coords) := by
    simp_rw [hV]
    exact (continuous_pi fun i => continuous_pi fun j =>
      ((hψ 0).continuous.pow 4).mul continuous_const).prodMk
        (((hu.1 0).continuous).prodMk (continuous_pi fun i => (hY i).1 0 |>.continuous))
  have he : Tendsto (fun x => (V x).coords) (Bornology.cobounded Space3)
      (𝓝 (((1 : Mat3), 0, 0) : ValueCoordinates)) := by
    simp_rw [hV]
    have hm : Tendsto (fun x i j => ψ x ^ 4 * (1 : Mat3) i j) (Bornology.cobounded Space3)
        (𝓝 (1 : Mat3)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_pi_nhds.mpr
      intro j
      simpa only [one_pow, one_mul] using ((hψEnd.pow 4).mul_const ((1 : Mat3) i j))
    exact hm.prodMk_nhds (hu.2.1.prodMk_nhds (tendsto_pi_nhds.mpr fun i => (hY i).2.1))
  obtain ⟨R, hR⟩ := exists_norm_bound_of_cobounded_end hc he
  obtain ⟨m, hm, hb⟩ := continuation_centre_metric_det_floor A t
  exact ⟨R, m, hm, fun x => ⟨hR x, hb x⟩⟩

/-- The Hessian of the true integrated action for each direction in the
actual finite covariance packet. The compact entrance set supplies one
chart radius and auxiliary jet envelope. The remaining wide hypotheses
are on the selected auxiliary lift and on its actual value jets. -/
theorem continuation_finite_covariance_hessians_of_valueJets
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {p : Composite.Prior} (D : ∀ a n, Difference p n (A.tangent a p.date))
    (hwide : ∀ a ∈ K, ∀ n, ∀ i : Fin (D a n).size,
      let v := normalizedCovariance ((D a n).dir i)
      let y := A.y a
      let solve := A.solve a
      let H (t : ℝ) (x : Space3) :=
        (baseDensityValues units (packet y v t) (solve (packet y v t)) x).coords
      ∃ ρ > (0 : ℝ), ∃ L ≥ (0 : ℝ),
        (∀ q : AuxiliarySlot, ContDiffOn ℝ 4
          (fun p : ℝ × Space3 => auxiliarySlot (solve (packet y v p.1)) q p.2)
          (Metric.ball 0 ρ ×ˢ (univ : Set Space3))) ∧
        ∀ t ∈ Metric.ball (0 : ℝ) ρ, ∀ x, ContDiffAt ℝ 2 (H · x) t ∧
          ‖deriv (H · x) t‖ ≤ L ∧ ‖deriv (deriv (H · x)) t‖ ≤ L) :
    ∃ d > (0 : ℝ), ∃ B : ℕ → ℝ, ∀ a ∈ K,
      Canonical.BH.onBranch (A.y a) (A.a a) 6 d B (A.solve a) ∧
      ∀ n, ∀ i : Fin (D a n).size,
        let v := (D a n).dir i
        let F := fun t => Energy.action units (packet (A.y a) v t) 0
          (A.solve a (packet (A.y a) v t))
        ContDiffAt ℝ 2 F 0 ∧
        iteratedDeriv 2 F 0 = ∫ x, deriv (deriv (massRayDensity (A.y a) (A.solve a) v · x)) 0 := by
  obtain ⟨I, _, _, hKI, _, _, _, d, hd, _, _, _, ⟨B, hB⟩, _⟩ := A.moves K hK
  refine ⟨d, hd, B, fun a ha => ⟨hB a (hKI ha), fun n i => ?_⟩⟩
  have hs := hB a (hKI ha)
  have hy : SmoothEnergy (A.y a) := (A.lift a).2.1
  have hv := ((D a n).regular i).2
  obtain ⟨ρ, hρ, L, hL, hj, hjet⟩ := hwide a ha n i
  obtain ⟨R, m, hm, hvalue⟩ := continuation_centre_value_margin A a
  have h0 (v : Amp) : packet (A.y a) v 0 = A.y a := by simp [packet]
  apply onBranch_massRay hs hd hy hv
  apply onBranch_dominatedMassRay_of_valueJets hs hd hy hv hρ hm hL hj (R := R)
  exact ⟨fun x => by simpa only [h0, hs.1] using hvalue x, hjet⟩


end QG.Scalar.Geometry.Dirichlet
