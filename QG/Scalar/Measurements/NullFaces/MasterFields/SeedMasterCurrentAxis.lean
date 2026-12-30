import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrent

/-! Continuous extensions of the scalar energy currents to the axis. -/

noncomputable section

open Filter QG.ScalarModel.Null Set
open scoped BigOperators ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  radialSliceDeriv_contDiffAt from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterReduced_radial_radius from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false

private theorem seedMasterCurrent_axis_angular_continuous {X : QuotientPoint → ℝ}
    {p : QuotientPoint} (hX : ContDiffAt ℝ 1 X p) : ContinuousAt (angularSliceDeriv X) p := by
  have hDX : ContDiffAt ℝ 0 (fderiv ℝ X) p := hX.fderiv_right (by norm_num)
  apply (hDX.continuousAt.clm_apply (continuousAt_const (y := ((1,0) : QuotientPoint)))).congr_of_eventuallyEq
  filter_upwards [hX.eventually (by norm_num)] with q hq
  exact angularSliceDeriv_eq hq.differentiableAt_one

/-- The factored scalar field gives continuous extensions of its energy and
flux, including the full vertex energy and zero flux at radius zero. -/
theorem seedMasterCurrent_axis (Ω A : Set QuotientPoint) (hΩ : IsOpen Ω) (hA : A ⊆ Ω)
    (hR : ∀ p ∈ A, 0 ≤ p.2) (D k : QuotientPoint → ℝ) (a : ℝ) (Y Y₀ : QuotientPoint → ℝ)
    (hD : ∀ p ∈ Ω, ContDiffAt ℝ 1 D p) (hk : ∀ p ∈ Ω, ContDiffAt ℝ 1 k p)
    (hY₁ : ∀ p ∈ Ω, 0 < p.2 → ContDiffAt ℝ 1 Y p)
    (hY₀ : ∀ p ∈ Ω, p.2 = 0 → ContDiffAt ℝ 1 Y₀ p)
    (hY : ∀ p ∈ Ω, 0 < p.2 → Y p = p.2 * Y₀ p) :
    ∃ E₀ F₀ : QuotientPoint → ℝ, ContinuousOn E₀ A ∧ ContinuousOn F₀ A ∧
      (∀ p ∈ A, p.2 = 0 → E₀ p = (D p+a*k p)*(Y₀ p)^2 ∧ F₀ p = 0) ∧
      ∀ p ∈ A, 0 < p.2 → E₀ p = seedMasterEnergy D k a Y p ∧ F₀ p = seedMasterFlux D Y p := by
  let X (p : QuotientPoint) := p.2 * Y₀ p
  let E₀ (p : QuotientPoint) := D p*(radialSliceDeriv X p)^2 + (p.2^2+a*k p)*(Y₀ p)^2
  let F₀ := seedMasterFlux D X
  have hPosNear (p : QuotientPoint) (hp : p ∈ Ω) (hr : 0 < p.2) :
      ∀ᶠ q in 𝓝 p, q ∈ Ω ∧ 0 < q.2 := by
    have hNear : ∀ᶠ q in 𝓝 p, q ∈ Ω := hΩ.mem_nhds hp
    exact hNear.and (continuousAt_const.eventually_lt continuous_snd.continuousAt hr)
  have hFactor (p : QuotientPoint) (hp : p ∈ A) : ContDiffAt ℝ 1 Y₀ p := by
    obtain hr | hr := (hR p hp).eq_or_lt
    · exact hY₀ p (hA hp) hr.symm
    · apply ((hY₁ p (hA hp) hr).div contDiffAt_snd hr.ne').congr_of_eventuallyEq
      filter_upwards [hPosNear p (hA hp) hr] with q hq
      exact (div_eq_iff hq.2.ne').2 (by rw [hY q hq.1 hq.2, mul_comm]) |>.symm
  have hX (p : QuotientPoint) (hp : p ∈ A) : ContDiffAt ℝ 1 X p :=
    contDiffAt_snd.mul (hFactor p hp)
  refine ⟨E₀,F₀,?_,?_,?_,?_⟩
  · intro p hp
    have hDr := (hD p (hA hp)).continuousAt
    have hKr := (hk p (hA hp)).continuousAt
    have hRadius : ContinuousAt (Prod.snd : QuotientPoint → ℝ) p := continuous_snd.continuousAt
    have hXr := (radialSliceDeriv_contDiffAt (m := 0) (hX p hp)).continuousAt
    exact ((hDr.mul (hXr.pow 2)).add
      (((hRadius.pow 2).add (hKr.const_mul a)).mul ((hFactor p hp).continuousAt.pow 2))).continuousWithinAt
  · intro p hp
    have hDr := (hD p (hA hp)).continuousAt
    have hXr := (radialSliceDeriv_contDiffAt (m := 0) (hX p hp)).continuousAt
    have hXu := seedMasterCurrent_axis_angular_continuous (hX p hp)
    exact (((hXu.pow 2).const_mul 2).sub (((hDr.const_mul 2).mul hXr).mul hXu)).continuousWithinAt
  · intro p hp hr
    have hXr : radialSliceDeriv X p = Y₀ p := by
      rw [seedMasterReduced_radial_radius (hFactor p hp).differentiableAt_one, hr, zero_mul, add_zero]
    have hXu : angularSliceDeriv X p = 0 := by
      change deriv (fun u : ℝ => p.2 * Y₀ (u,p.2)) p.1 = 0
      simp [hr]
    constructor
    · dsimp only [E₀]
      rw [hXr, hr]
      ring
    · simp [F₀, seedMasterFlux, hXu]
  · intro p hp hr
    have hEq : Y =ᶠ[𝓝 p] X := (hPosNear p (hA hp) hr).mono fun q hq => hY q hq.1 hq.2
    have hDiffY := (hY₁ p (hA hp) hr).differentiableAt_one
    have hDiffX := (hX p hp).differentiableAt_one
    have hXr : radialSliceDeriv Y p = radialSliceDeriv X p := by
      rw [radialSliceDeriv_eq hDiffY, radialSliceDeriv_eq hDiffX, hEq.fderiv_eq]
    have hXu : angularSliceDeriv Y p = angularSliceDeriv X p := by
      rw [angularSliceDeriv_eq hDiffY, angularSliceDeriv_eq hDiffX, hEq.fderiv_eq]
    constructor
    · dsimp only [E₀, seedMasterEnergy]
      rw [hXr, hY p (hA hp) hr]
      field_simp [hr.ne']
    · simp only [F₀, seedMasterFlux, hXr, hXu]

/-- Continuous extensions of the summed currents for a finite family of
factored fields, with the same pointwise vertex formulas summed over modes. -/
theorem seedMasterCurrent_axis_modes {ι : Type*} [Fintype ι]
    (Ω A : Set QuotientPoint) (hΩ : IsOpen Ω) (hA : A ⊆ Ω) (hR : ∀ p ∈ A, 0 ≤ p.2)
    (D k : QuotientPoint → ℝ) (a : ι → ℝ) (Y Y₀ : ι → QuotientPoint → ℝ)
    (hD : ∀ p ∈ Ω, ContDiffAt ℝ 1 D p) (hk : ∀ p ∈ Ω, ContDiffAt ℝ 1 k p)
    (hY₁ : ∀ i p, p ∈ Ω → 0 < p.2 → ContDiffAt ℝ 1 (Y i) p)
    (hY₀ : ∀ i p, p ∈ Ω → p.2 = 0 → ContDiffAt ℝ 1 (Y₀ i) p)
    (hY : ∀ i p, p ∈ Ω → 0 < p.2 → Y i p = p.2 * Y₀ i p) :
    ∃ E₀ F₀ : QuotientPoint → ℝ, ContinuousOn E₀ A ∧ ContinuousOn F₀ A ∧
      (∀ p ∈ A, p.2 = 0 → E₀ p = ∑ i, (D p+a i*k p)*(Y₀ i p)^2 ∧ F₀ p = 0) ∧
      ∀ p ∈ A, 0 < p.2 → E₀ p = ∑ i, seedMasterEnergy D k (a i) (Y i) p ∧
        F₀ p = ∑ i, seedMasterFlux D (Y i) p := by
  choose E F h using fun i =>
    seedMasterCurrent_axis Ω A hΩ hA hR D k (a i) (Y i) (Y₀ i) hD hk (hY₁ i) (hY₀ i) (hY i)
  refine ⟨fun p => ∑ i, E i p, fun p => ∑ i, F i p,
    continuousOn_finsetSum _ (fun i _ => (h i).1),
    continuousOn_finsetSum _ (fun i _ => (h i).2.1),?_,?_⟩
  · intro p hp hr
    constructor
    · exact Finset.sum_congr rfl fun i _ => ((h i).2.2.1 p hp hr).1
    · exact Finset.sum_eq_zero fun i _ => ((h i).2.2.1 p hp hr).2
  · intro p hp hr
    exact ⟨Finset.sum_congr rfl fun i _ => ((h i).2.2.2 p hp hr).1,
      Finset.sum_congr rfl fun i _ => ((h i).2.2.2 p hp hr).2⟩

end QG.Scalar.Laboratory
