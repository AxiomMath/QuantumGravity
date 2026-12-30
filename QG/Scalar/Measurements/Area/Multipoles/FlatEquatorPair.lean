import QG.Scalar.Measurements.Area.Multipoles.FlatEquatorSource
import QG.Scalar.Measurements.Area.Multipoles.AreaSignedCauchyForm

/-! Signed time integration of the original compact Ward switch. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Canonical.Null
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private flatQ flatP flatQP_smooth flatQ_hasDerivAt flatSwitchComponent flatSwitchComponent_smooth
  flatEquatorSource from QG.Scalar.Measurements.Area.Multipoles.FlatEquatorSource
open private flatDiamond_vacuum from QG.Scalar.Measurements.NullFaces.Charts.FlatDiamond
open private vacuumTensor from QG.Scalar.Measurements.Area.VacuumArea

private def switchDensity (c : Constants) (θ : ℝ → ℝ) (u v : Label) (p : Four) :=
  ∑ i, flatSwitchComponent (c := c) θ u i p * flatQ (c := c) v i p

private def fluxDensity (c : Constants) (θ : ℝ → ℝ) (u v : Label) (p : Four) :=
  θ p.1 * ∑ i, (flatQ (c := c) v i p * flatP (c := c) u i p -
    flatQ (c := c) u i p * flatP (c := c) v i p)

private theorem vacuum_massElement : massElement vacuumTensor = 1 := by
  have he : vacuumTensor = Matrix.diagonal (Fin.cases (-1) (fun _ : Axis => (1 : ℝ))) := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [vacuumTensor, ScalarModel.assemble, Matrix.diagonal_apply, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]
  rw [he, massElement, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp

private theorem original_sourcePair_eq (c : Constants) {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} (D : Diamond e b 0) (B : StationaryEnergy c)
    (hB : e.lift = B.lift) (θ : ℝ → ℝ) (u v : Label) :
    let t := fun a : ℝ => e.flow (energyData c (0 + a • v))
    let h := fun p => deriv (fun a => metricPath c e.lift (t a) p) 0
    let φ := fun p => deriv (fun a => scalarPath (t a) p) 0
    sourcePair D.g (flatEquatorSource (c := c) θ u) (h,φ) = ∫ p, switchDensity c θ u v p := by
  dsimp only
  unfold sourcePair
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  rw [flatDiamond_vacuum D]
  dsimp only
  rw [vacuum_massElement, mul_one]
  erw [(flatMark_metricFlight e B hB v p).deriv, (flatMark_scalarFlight e v p).deriv]
  simp only [contract, flatEquatorSource, Matrix.of_apply, Fin.sum_univ_succ (n := 3),
    Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [switchDensity, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique (ι := Unit)]
  simp only [tt, sc, flatQ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  field_simp [(QG.Geometry.kappa_pos c).ne']

private theorem flatP_zero_off {c : Constants} {u : Label} {δ r : ℝ}
    (hQ : ∀ t, |t| ≤ δ → ∀ z, r < ‖z‖ → ∀ i, flatQ (c := c) u i (t,z) = 0)
    {t : ℝ} (ht : |t| < δ) {z : Space3} (hz : r < ‖z‖) (i : Component) :
    flatP (c := c) u i (t,z) = 0 := by
  have hNear : ∀ᶠ s in 𝓝 t, |s| < δ := (isOpen_lt continuous_abs continuous_const).mem_nhds ht
  have he : (fun s => flatQ (c := c) u i (s,z)) =ᶠ[𝓝 t] fun _ => 0 :=
    hNear.mono fun s hs => hQ s hs.le z hz i
  rw [← (flatQ_hasDerivAt u i t z).deriv, he.deriv_eq, deriv_const]

private theorem switch_integral_eq_flux {c : Constants} {θ : ℝ → ℝ} {δ r : ℝ}
    (hδ : 0 < δ) (hθ : ∀ n : ℕ, ContDiff ℝ n θ) (hNorm : (∫ t, θ t) = 1)
    (hSupport : tsupport θ ⊆ Icc (-(δ/2)) (δ/2)) (u v : Label)
    (hQ : ∀ t, |t| ≤ δ → ∀ z, r < ‖z‖ → ∀ i, flatQ (c := c) u i (t,z) = 0) :
    (∫ p, switchDensity c θ u v p) =
      2 * c.hbar * (pairAmp (amplitude c.hbar v) (amplitude c.hbar u)).im := by
  let S := switchDensity c θ u v
  let W := fluxDensity c θ u v
  let V (p : Four) := θ p.1 * ∑ i, flatQ (c := c) u i p * flatQ (c := c) v i p
  have hθ₀ {t : ℝ} (h : t ∉ Icc (-(δ/2)) (δ/2)) : θ t = 0 :=
    image_eq_zero_of_notMem_tsupport fun ht => h (hSupport ht)
  have hθ₁ {t : ℝ} (h : t ∉ Icc (-(δ/2)) (δ/2)) : deriv θ t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ht => h (hSupport (tsupport_deriv_subset ht)))
  have hT {p : Four} (hp : p.1 ∉ Icc (-(δ/2)) (δ/2)) :
      S p = 0 ∧ W p = 0 := by
    simp [S, W, switchDensity, fluxDensity, flatSwitchComponent, hθ₀ hp, hθ₁ hp]
  have hS' : Continuous S := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((flatSwitchComponent_smooth hθ u i 0).continuous).mul
      (flatQP_smooth v i 0).1.continuous
  have hW' : Continuous W := by
    refine ((hθ 0).continuous.comp continuous_fst).mul (continuous_finsetSum _ fun i _ => ?_)
    exact ((flatQP_smooth v i 0).1.continuous.mul (flatQP_smooth u i 0).2.continuous).sub
      ((flatQP_smooth u i 0).1.continuous.mul (flatQP_smooth v i 0).2.continuous)
  let K : Set Four := Icc (-δ) δ ×ˢ Metric.closedBall (0 : Space3) r
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hOff (p : Four) (hp : p ∉ K) : S p = 0 ∧ W p = 0 := by
    by_cases h : p.1 ∈ Icc (-(δ/2)) (δ/2)
    · have ht : |p.1| < δ := (abs_le.mpr h).trans_lt (half_lt_self hδ)
      have hz : r < ‖p.2‖ := by
        by_contra! hz
        exact hp ⟨abs_le.mp ht.le, by simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩
      simp [S, W, switchDensity, fluxDensity, flatSwitchComponent, hQ _ ht.le _ hz,
        flatP_zero_off hQ ht hz]
    · exact hT h
  have hIS : Integrable S := hS'.integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK fun p hp => (hOff p hp).1)
  have hIW : Integrable W := hW'.integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK fun p hp => (hOff p hp).2)
  have hd (t : ℝ) (z : Space3) : HasDerivAt (fun s => V (s,z)) (S (t,z) - W (t,z)) t := by
    have hV := ((hθ 1).differentiable one_ne_zero t).hasDerivAt.fun_mul
      (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
        (flatQ_hasDerivAt (c := c) u i t z).fun_mul (flatQ_hasDerivAt (c := c) v i t z))
    convert hV using 1
    simp only [S, W, switchDensity, fluxDensity, flatSwitchComponent, Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hZero (z : Space3) : (∫ t, (S (t,z) - W (t,z))) = 0 := by
    have hAt (t : ℝ) (ht : t ∉ Ioc (-δ) δ) : S (t,z) - W (t,z) = 0 := by
      have ho : t ∉ Icc (-(δ/2)) (δ/2) := by
        intro hm
        apply ht
        exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
      obtain ⟨h1,h2⟩ := hT (p := (t,z)) ho
      rw [h1,h2,sub_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hAt,
      ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
    have hContinuous : Continuous (fun t => S (t,z) - W (t,z)) :=
      (hS'.comp (continuous_id.prodMk continuous_const)).sub
        (hW'.comp (continuous_id.prodMk continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t z)
      (hContinuous.intervalIntegrable _ _)]
    have hLeft : θ (-δ) = 0 := hθ₀ fun h => by linarith [h.1]
    have hRight : θ δ = 0 := hθ₀ fun h => by linarith [h.2]
    simp [V, hLeft, hRight]
  have hSame : (∫ p, S p) = ∫ p, W p := by
    apply sub_eq_zero.mp
    rw [← integral_sub hIS hIW]
    change (∫ p, (S - W) p ∂(volume : Measure ℝ).prod (volume : Measure Space3)) = 0
    rw [integral_prod_symm _ (hIS.sub hIW)]
    change (∫ z : Space3, ∫ t : ℝ, S (t,z) - W (t,z)) = 0
    simp only [hZero, integral_zero]
  change (∫ p, S p) = _
  rw [hSame]
  change (∫ p, W p ∂(volume : Measure ℝ).prod (volume : Measure Space3)) = _
  rw [integral_prod _ hIW]
  have hFlux (t : ℝ) : (∫ z : Space3, W (t,z)) =
      θ t * (2 * c.hbar * (pairAmp (amplitude c.hbar v) (amplitude c.hbar u)).im) := by
    simp only [W, fluxDensity, integral_const_mul]
    rw [← areaSignedCauchyForm c u v t]
    rfl
  simp_rw [hFlux]
  rw [integral_mul_const, hNorm, one_mul]

/-- The complete compact equator source has the signed initial duality
on every physical Schwartz label, with its original normalization. -/
theorem flatEquatorSource_initialDual {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} (D : Diamond e b 0)
    (B : StationaryEnergy c) (hB : e.lift = B.lift) {u : Label}
    (hu : pairSupport (Metric.ball 0 b) u) :
    ∃ J : Source, completeIn D J ∧ initialDual D J (amplitude c.hbar u) := by
  obtain ⟨δ,hδ,r,_,θ,hθ,hSupport,hNorm,_,hQ,hComplete⟩ := flatEquatorSource_exists_complete D hu
  refine ⟨flatEquatorSource (c := c) θ u, hComplete, ?_⟩
  intro v
  exact (original_sourcePair_eq c D B hB θ u v).trans
    (switch_integral_eq_flux hδ hθ hNorm hSupport u v hQ)

/-- The Ward access supplier on the matched stationary Einstein lift. -/
theorem flatWardData_stationaryEquator {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b B C : ℝ} {H : ScalarModel.Null.Harmonics} {D : Diamond e b 0}
    (V : Inverse H D false C) {S : History → Tangent} (hS : QG.Canonical.Linearizes e S)
    (hB : 0 < B) (E : StationaryEnergy c) (hE : e.lift = E.lift) :
    FlatWardData V S B :=
  flatWardData_of_switchDual V hS hB E hE fun _ => flatEquatorSource_initialDual D E hE

/-- Both physical fixed-mark inclusions hold on the matched stationary
lift for every positive radius, before any spectral price. -/
theorem flatAccess_stationaryEquator {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b B C : ℝ} {H : ScalarModel.Null.Harmonics}
    {D : Diamond e b 0} (w : Field x) (V : Inverse H D false C)
    {S : History → Tangent} (hS : QG.Canonical.Linearizes e S)
    (hB : 0 < B) (E : StationaryEnergy c) (hE : e.lift = E.lift) :
    FlatAccess w V S B :=
  flatAccess_of_ward w V S hB (flatWardData_stationaryEquator V hS hB E hE)

end QG.Scalar.Laboratory
