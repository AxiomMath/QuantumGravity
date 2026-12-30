import QG.Scalar.Geometry.Radial.Evolution.RadialRepresentation
import QG.Scalar.Geometry.MassVariation.ContinuationAuxBounds
import QG.Scalar.Geometry.Flow.EinsteinFlow

/-! Exact radial solves from the selected continuation chart. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Canonical.BH.FractionSymbol

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem scalarDerivative_tendsto_cobounded (b : List Axis) (hb : b.length ≤ 1)
    (p : Dirichlet.ScalarCompletion 2) :
    Tendsto (Dirichlet.scalarDerivativeBCF b hb p : Space3 → ℝ)
      (Bornology.cobounded Space3) (𝓝 0) := by
  rw [Metric.cobounded_eq_cocompact]
  suffices Dirichlet.scalarDerivativeBCF b hb p ∈
      range (ZeroAtInftyContinuousMap.toBCF (α := Space3) (β := ℝ)) by
    obtain ⟨f, hf⟩ := this
    rw [← hf]
    exact zero_at_infty f
  refine (Dirichlet.dense_scalar 2).induction_on p
    (ZeroAtInftyContinuousMap.isClosed_range_toBCF.preimage
      (Dirichlet.scalarDerivativeBCF b hb).continuous) ?_
  intro f
  refine ⟨(testDerivatives b f).toZeroAtInfty, ?_⟩
  ext x
  change testDerivatives b f x =
    Dirichlet.scalarDerivativeBCF b hb (Dirichlet.includeScalar 2 f) x
  rw [Dirichlet.scalarDerivativeBCF_test]
  exact congrFun (testDerivatives_apply b f) x

/-- The strong stationary representative supplies the derivative end needed
for the radial constraint; no weighted decay rate is used. -/
theorem stationary_partialD_tendsto_cobounded {y : Amp} {a : Aux}
    (ha : Energy.Stationary units y 0 a)
    (hd : ∀ q, MemLp (SmallBranch.derivative a q) 2 volume)
    (i : AuxiliarySlot) (j : Axis) :
    Tendsto (partialD (auxiliarySlot a i) j) (Bornology.cobounded Space3) (𝓝 0) := by
  obtain ⟨p, rfl, _, _⟩ := Dirichlet.exists_auxiliary_of_smooth a
    (fun f hf => (ha.regular f hf).1) ha.dirichlet hd
  rw [Dirichlet.auxiliarySlot_realizeAux, Dirichlet.scalarDerivativeBCF_partialD]
  exact scalarDerivative_tendsto_cobounded [j] (by simp) (Dirichlet.slot i p)

theorem onBranch_partialD_tendsto_cobounded {y u : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (h : Canonical.BH.onBranch y a 6 d B solve)
    (hu : SmoothEnergy u) (hd : xNorm 6 (u - y) < d)
    (i : AuxiliarySlot) (j : Axis) :
    Tendsto (partialD (auxiliarySlot (solve u) i) j)
      (Bornology.cobounded Space3) (𝓝 0) :=
  stationary_partialD_tendsto_cobounded (h.2 u hu hd).1
    (Dirichlet.onBranch_memLp_derivative h hu hd) i j

private theorem conformal_momentum_limit_of_derivative_end {y : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (h : Energy.Stationary units y 0 a) (hy : ScalarOnly y)
    (hu : ∀ x : Space3, a.1.1 x = ψ ‖x‖ ^ 4 - 1) (hn : ∀ x : Space3, 0 ≤ ψ ‖x‖)
    (hd : ∀ i j : Axis, Tendsto (partialD (a.1.2 i) j) (Bornology.cobounded Space3) (𝓝 0)) :
    Tendsto (fun x : Space3 => ψ ‖x‖ ^ 4 • spatialMomentum units y a x)
      (Bornology.cobounded Space3) (𝓝 0) := by
  obtain ⟨_, _, _, hψ⟩ := conformal_stationary_geometry h hy hu hn
  have hsum : Tendsto (fun x => ∑ k, partialD (a.1.2 k) k x)
      (Bornology.cobounded Space3) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun k _ => hd k k)
  rw [scalar_momentum_longitudinal units hy]
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hentry : Tendsto (fun x => radialLongitudinal a.1.2 x i j)
      (Bornology.cobounded Space3) (𝓝 0) := by
    simpa only [radialLongitudinal, Matrix.of_apply, add_zero, mul_zero, sub_zero] using
      ((hd i j).add (hd j i)).sub (hsum.const_mul (2 / 3 * kr i j))
  have ht := hψ.pow 4 |>.mul hentry
  simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_zero] using ht

/-- The true radial input in an order-six stationary chart obeys the
regular radial equations, using only the unweighted Sobolev bounds at infinity. -/
theorem regularSolve_onBranch {q y : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} {ψ : ℝ → ℝ}
    (h : Canonical.BH.onBranch y a 6 d B solve)
    (hs : SmoothEnergy (toEnergy units q)) (hd : xNorm 6 (toEnergy units q - y) < d)
    (hy : ScalarOnly (toEnergy units q)) (hr : radialScalar q)
    (hu : ∀ x : Space3, (solve (toEnergy units q)).1.1 x = ψ ‖x‖ ^ 4 - 1)
    (hn : ∀ x : Space3, 0 ≤ ψ ‖x‖) :
    regularSolve q (solve (toEnergy units q)) ψ := by
  let a' := solve (toEnergy units q)
  have hstat := (h.2 _ hs hd).1
  obtain ⟨hm, hp, hsm, he⟩ := conformal_stationary_geometry hstat hy hu hn
  have ht x := scalar_momentum_trace units hy a' x
  have hAtrace (x : Space3) :
      (ψ ‖x‖ ^ 4 • spatialMomentum units (toEnergy units q) a' x).trace = 0 := by
    rw [Matrix.trace_smul, ht, smul_zero]
  have hP := conformal_momentum_covariance hstat hs hy hu hn
    (fun U x => (radial_scalar_fields hr U x).1)
    (fun U x => (radial_scalar_fields hr U x).2)
  have hend := conformal_momentum_limit_of_derivative_end hstat hy hu hn
    (fun i j => onBranch_partialD_tendsto_cobounded h hs hd (false, some i) j)
  exact ⟨hs, hstat, fun x => ⟨hp x, hu x, hAtrace x,
    fun i => conformal_shift_equation hstat hs hy hu hn i x,
    conformal_lapse_equation hstat hs hy hu hn x⟩, hsm,
    conformal_laplacian_integrable hstat hy hu hn, he, hend,
    fun ρ hρ p v hpr hv hpv => radial_angular_curvature hm hp ht hP hρ hpr hv hpv⟩

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
variable (A : Canonical.BH.Continuation g J)

/-- The selected chart has one radius and jet envelope on a buffered date
interval, and at every centre on that interval it gives the actual radial solve. -/
theorem continuation_regularSolve_centres {K : Set ℝ} (hK : IsCompact K) :
    ∃ I : Set ℝ, IsOpen I ∧ OrdConnected I ∧ K ⊆ I ∧
      ∃ d > 0, ∃ B : ℕ → ℝ, ∀ t ∈ I,
        Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t) ∧
        regularSolve (toAmp units (A.y t)) (A.solve t (A.y t)) (conf (A.D t)) := by
  obtain ⟨I, hI, hconn, hKI, _, _, _, d, hd, _, _, _, ⟨B, hB⟩, _⟩ := A.moves K hK
  refine ⟨I, hI, hconn, hKI, d, hd, B, fun t ht => ⟨hB t ht, ?_⟩⟩
  rw [(hB t ht).1]
  exact regularSolve_toAmp_of_represents (A.lift t)

/-- The selected solver is unchanged when the canonical centre is read
as an amplitude and converted back to energy. -/
theorem continuation_solve_centre_roundtrip (t : ℝ) :
    A.solve t (toEnergy units (toAmp units (A.y t))) = A.a t := by
  let K : Set ℝ := {t}
  obtain ⟨I, _, _, hKI, _, _, _, d, hd, _, _, _, ⟨B, hB⟩, _, hdesc, _⟩ :=
    A.moves K (isCompact_singleton (x := t))
  have ht : t ∈ I := hKI (by simp [K])
  have hs : A.solve t (A.y t) = A.a t := (hB t ht).1
  rw [← hs]
  let u := toEnergy units (toAmp units (A.y t))
  have he : u =ᵐ[volume] A.y t := energy_amp_ae _
  have hdiff : u - A.y t =ᵐ[volume] (0 : Amp) := by
    filter_upwards [he] with k hk
    simp [hk]
  have hu : Canonical.BH.RegularFlow.admissible (A.y t) d u := by
    refine ⟨(regularSolve_toAmp_of_represents (A.lift t)).1, ?_⟩
    rw [xNorm_eq_of_ae 6 hdiff, xNorm_zero]
    exact hd
  have hy : Canonical.BH.RegularFlow.admissible (A.y t) d (A.y t) :=
    ⟨(A.lift t).2.1, by simpa only [sub_self, xNorm_zero] using hd⟩
  exact hdesc t ht u (A.y t) hu hy he

/-- One compact-date radius works for every native stage and every admitted
input whose actual centred, tapered, spherical datum belongs to that chart. -/
theorem continuation_regularSolve_stages {K : Set ℝ} (hK : IsCompact K) :
    ∃ d > 0, ∃ B : ℕ → ℝ, ∀ t ∈ K,
      Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t) ∧
      ∀ {s : Schedule} {j : ℕ} (S : Stage s j) {z : Amp},
        let q := S.radialData z
        let u := toEnergy units q
        let ψ := S.conformal q
        SmoothEnergy u → xNorm 6 (u - A.y t) < d →
        S.solve q = A.solve t u →
        (∀ x : Space3, (S.solve q).1.1 x = ψ ‖x‖ ^ 4 - 1) →
        (∀ x : Space3, 0 ≤ ψ ‖x‖) →
        regularSolve q (S.solve q) ψ := by
  obtain ⟨I, _, _, hKI, d, hd, B, hB⟩ := continuation_regularSolve_centres A hK
  refine ⟨d, hd, B, fun t ht => ⟨(hB t (hKI ht)).1, ?_⟩⟩
  intro s j S z q u ψ hs hnear hsolve hconf hn
  rw [hsolve] at hconf ⊢
  exact regularSolve_onBranch (hB t (hKI ht)).1 hs hnear
    (scalarOnly_spherical_energy _) (spherical_is_radial _) hconf hn

/-- A late-stage tube can be installed once its actual inputs, including
the admitted projected ones, approach the selected compact-date charts
and have the required solver and conformal identifications. -/
theorem continuation_regularSolve_eventually_tubes {K : Set ℝ} (hK : IsCompact K)
    {s : Schedule} (S : ∀ j : ℕ, Stage s j)
    (hinputs : ∀ d > 0, ∀ᶠ j in atTop, ∀ z ∈ (S j).tube,
      let q := (S j).radialData z
      let u := toEnergy units q
      let ψ := (S j).conformal q
      ∃ t ∈ K, SmoothEnergy u ∧ xNorm 6 (u - A.y t) < d ∧
        (S j).solve q = A.solve t u ∧
        (∀ x : Space3, ((S j).solve q).1.1 x = ψ ‖x‖ ^ 4 - 1) ∧
        (∀ x : Space3, 0 ≤ ψ ‖x‖)) :
    ∀ᶠ j in atTop, ∀ z ∈ (S j).tube,
      let q := (S j).radialData z
      regularSolve q ((S j).solve q) ((S j).conformal q) := by
  obtain ⟨d, hd, B, hB⟩ := continuation_regularSolve_stages A hK
  filter_upwards [hinputs d hd] with j hj z hz
  obtain ⟨t, ht, hs, hnear, hsolve, hconf, hn⟩ := hj z hz
  exact (hB t ht).2 (S j) hs hnear hsolve hconf hn


end QG.Scalar.Geometry
