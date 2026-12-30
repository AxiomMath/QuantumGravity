import QG.Scalar.Measurements.Area.Multipoles.FlatFlightFourier
import QG.Scalar.Measurements.Area.Multipoles.FlatSwitchDual
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! The compact Ward test obtained by switching the two real free Cauchy slots. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Canonical.Null
open QG.Scalar.Fields QG.Scalar.Geometry
open private flatFlight_parameters from QG.Scalar.Measurements.Area.Multipoles.FlatMarkFlight
open private vacuumTensor vacuumConnection from QG.Scalar.Measurements.Area.VacuumArea
open private flatDiamond_vacuum from QG.Scalar.Measurements.NullFaces.Charts.FlatDiamond

private def flatQ {c : Constants} (u : Label) (i : Component) (p : Four) :=
  position (freeFlight p.1 (energyData c u)) i p.2

private def flatP {c : Constants} (u : Label) (i : Component) (p : Four) :=
  velocity (freeFlight p.1 (energyData c u)) i p.2

private theorem flatQP_smooth {c : Constants} (u : Label) (i : Component) (n : ℕ) :
    ContDiff ℝ n (flatQ (c := c) u i) ∧ ContDiff ℝ n (flatP (c := c) u i) :=
  flat_freeFlight_spacetime_smooth (QG.Canonical.CarrierLabels.smoothLabels c u) i n

private theorem flatQ_hasDerivAt {c : Constants} (u : Label) (i : Component) (t : ℝ)
    (z : Space3) : HasDerivAt (fun s => flatQ (c := c) u i (s,z)) (flatP (c := c) u i (t,z)) t := by
  have hLine : HasDerivAt (fun s : ℝ => (s,z)) (unit4 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t z)
  have h := ((flatQP_smooth (c := c) u i 1).1.differentiable one_ne_zero (t,z)).hasFDerivAt
  have hD : d4 (flatQ (c := c) u i) 0 (t,z) = flatP (c := c) u i (t,z) :=
    flat_freeFlight_position_time (QG.Canonical.CarrierLabels.smoothLabels c u) i (t,z)
  have hTime := h.comp_hasDerivAt t hLine
  change HasDerivAt (fun s => flatQ (c := c) u i (s,z)) (d4 (flatQ (c := c) u i) 0 (t,z)) t at hTime
  rwa [hD] at hTime

private theorem flat_spatial_read_d4 (f : Function4) (hf : DifferentiableAt ℝ f p)
    (i : Axis) :
    d4 f i.succ p = partialD (fun z => f (p.1,z)) i p.2 := by
  let L := ContinuousLinearMap.inr ℝ ℝ Space3
  have hL : HasFDerivAt (fun z => (p.1,z)) L p.2 := by
    exact (hasFDerivAt_const p.2 (c := p.1)).prodMk (hasFDerivAt_id p.2)
  have hd := hf.hasFDerivAt.comp p.2 hL
  change HasFDerivAt (fun z => f (p.1,z)) _ p.2 at hd
  rw [partialD, hd.fderiv]
  rfl

private def flatSwitchComponent {c : Constants} (θ : ℝ → ℝ) (u : Label)
    (i : Component) (p : Four) :=
  deriv θ p.1 * flatQ (c := c) u i p + 2 * θ p.1 * flatP (c := c) u i p

private def flatEquatorSource {c : Constants} (θ : ℝ → ℝ) (u : Label) : Source :=
  (fun p => Matrix.of fun i j => Fin.cases 0
      (fun a => Fin.cases 0 (fun b => flatSwitchComponent (c := c) θ u (tt a b) p / c.kappa) j) i,
   flatSwitchComponent (c := c) θ u sc)

private theorem flatSwitchComponent_smooth {c : Constants} {θ : ℝ → ℝ}
    (hθ : ∀ n : ℕ, ContDiff ℝ n θ) (u : Label) (i : Component) (n : ℕ) :
    ContDiff ℝ n (flatSwitchComponent (c := c) θ u i) := by
  have hθ' : ContDiff ℝ n (deriv θ) := ContDiff.deriv' (by exact_mod_cast hθ (n+1))
  exact (hθ'.comp contDiff_fst).mul (flatQP_smooth u i n).1
    |>.add ((contDiff_const.mul ((hθ n).comp contDiff_fst)).mul (flatQP_smooth u i n).2)

private theorem flatSwitch_metric_smooth {c : Constants} {θ : ℝ → ℝ}
    (hθ : ∀ n : ℕ, ContDiff ℝ n θ) (u : Label) (n : ℕ) :
    ContDiff ℝ n (flatEquatorSource (c := c) θ u).1 := by
  let E : (Index → Index → ℝ) ≃L[ℝ] Tensor := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  change ContDiff ℝ n (E ∘ fun p i j => (flatEquatorSource (c := c) θ u).1 p i j)
  apply E.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  cases i using Fin.cases <;> cases j using Fin.cases
  all_goals
    first
    | exact contDiff_const
    | exact (flatSwitchComponent_smooth (c := c) hθ u _ n).div_const _

private theorem flatDiamond_field_zero {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} (D : Diamond e b 0) : D.field = 0 := by
  funext p
  let y := e.flow (energyData c (0 + (0 : ℝ) • (0 : Label))) p.1
  have hEq : D.field p = position y sc p.2 := by
    change position (e.flow (0 + energyData c (0 : Label)) p.1) sc p.2 = _
    simp only [y, zero_smul, zero_add]
  rw [hEq]
  obtain ⟨h₀, hS, _, _⟩ := flatFlight_parameters e (0 : Label) p.1
  have he := QG.Canonical.SmallBranch.coordinates_congr (hS 2) (x_zero 2) h₀
  rw [← positionEvaluation_eq le_rfl (show X 2 y from hS 2) sc p.2,
    show QG.Canonical.BH.RegularFlow.coordinates 2 y = 0 from he.trans (by exact coordinates_zero 2),
    map_zero]
  rfl

private theorem flatSwitch_symm {c : Constants} (θ : ℝ → ℝ) (u : Label) (p : Four) :
    ((flatEquatorSource (c := c) θ u).1 p).IsSymm := by
  have h := QG.Canonical.Energy.tensor_fields_symm
    (fun n => freeFlight_X p.1 (QG.Canonical.CarrierLabels.smoothLabels c u n))
  apply Matrix.IsSymm.ext
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  all_goals
    first
    | rfl
    | rename_i i j
      simp only [flatEquatorSource, Matrix.of_apply, Fin.cases_succ,
        flatSwitchComponent, flatQ, flatP, (h i j).1, (h i j).2]

private theorem flatSwitch_d4_divergence {c : Constants} {θ : ℝ → ℝ}
    (hθ : ∀ n : ℕ, ContDiff ℝ n θ) (u : Label) (j : Index) (p : Four) :
    ∑ i, d4 (fun z => (flatEquatorSource (c := c) θ u).1 z i j) i p = 0 := by
  cases j using Fin.cases with
  | zero => simp [flatEquatorSource, d4]
  | succ j =>
    rw [Fin.sum_univ_succ]
    simp only [flatEquatorSource, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      show d4 (fun _ => 0) 0 p = 0 by simp [d4], zero_add]
    have hs (i : Axis) : DifferentiableAt ℝ
        (fun z => flatSwitchComponent (c := c) θ u (tt i j) z / c.kappa) p :=
      ((flatSwitchComponent_smooth (c := c) hθ u (tt i j) 1).div_const _).differentiable
        one_ne_zero p
    simp_rw [flat_spatial_read_d4 _ (hs _)]
    have hEntry (i : Axis) :
        partialD (fun z => flatSwitchComponent (c := c) θ u (tt i j) (p.1,z) / c.kappa) i p.2 =
          (deriv θ p.1 * partialD (fun z => flatQ (c := c) u (tt i j) (p.1,z)) i p.2 +
            2 * θ p.1 * partialD (fun z => flatP (c := c) u (tt i j) (p.1,z)) i p.2) / c.kappa := by
      have hC : ContDiff ℝ 1 (fun z : Space3 => (p.1,z)) := contDiff_const.prodMk contDiff_id
      have hQ : DifferentiableAt ℝ (fun z => flatQ (c := c) u (tt i j) (p.1,z)) p.2 :=
        ((flatQP_smooth u (tt i j) 1).1.comp hC).differentiable one_ne_zero p.2
      have hP : DifferentiableAt ℝ (fun z => flatP (c := c) u (tt i j) (p.1,z)) p.2 :=
        ((flatQP_smooth u (tt i j) 1).2.comp hC).differentiable one_ne_zero p.2
      simp only [partialD, flatSwitchComponent, div_eq_mul_inv, mul_comm _ c.kappa⁻¹]
      have hd := ((hQ.hasFDerivAt.const_mul (deriv θ p.1)).add
        (hP.hasFDerivAt.const_mul (2 * θ p.1))).const_mul c.kappa⁻¹
      change HasFDerivAt (fun z => c.kappa⁻¹ *
        (deriv θ p.1 * flatQ (c := c) u (tt i j) (p.1,z) +
          2 * θ p.1 * flatP (c := c) u (tt i j) (p.1,z))) _ p.2 at hd
      rw [hd.fderiv]
      simp [mul_add]
    simp_rw [hEntry]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hT := free_transverse
      (fun n => freeFlight_X p.1 (QG.Canonical.CarrierLabels.smoothLabels c u n))
    simp [flatQ, flatP, hT.2.1 j p.2, hT.2.2.2 j p.2]


/-- A single temporal cutoff works for the complete physical switch. The
source has only a spatial symmetric tensor slot and the scalar slot. -/
theorem flatEquatorSource_exists_complete {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} (D : Diamond e b 0) {u : Label}
    (hu : pairSupport (Metric.ball 0 b) u) :
    ∃ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∃ θ : ℝ → ℝ,
      (∀ n : ℕ, ContDiff ℝ n θ) ∧
      tsupport θ ⊆ Icc (-(δ / 2)) (δ / 2) ∧ (∫ t, θ t) = 1 ∧
      Icc (-δ) δ ×ˢ Metric.closedBall (0 : Space3) r ⊆ D.domain ∧
      (∀ t, |t| ≤ δ → ∀ z, r < ‖z‖ → ∀ i, flatQ (c := c) u i (t,z) = 0) ∧
      completeIn D (flatEquatorSource (c := c) θ u) := by
  obtain ⟨δ, hδ, r, hr, hK, hInside, hQ⟩ := flatMark_compactSwitchStrip D hu
  let β : ContDiffBump (0 : ℝ) :=
    ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let θ := β.normed volume
  have hθ (n : ℕ) : ContDiff ℝ n θ := β.contDiff_normed
  have hSupp : tsupport θ ⊆ Icc (-(δ / 2)) (δ / 2) := by
    rw [β.tsupport_normed_eq]
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
    exact abs_le.mp ht
  have hComp (i : Component) (p : Four)
      (hp : p ∉ Icc (-δ) δ ×ˢ Metric.closedBall (0 : Space3) r) :
      flatSwitchComponent (c := c) θ u i p = 0 := by
    by_cases hTime : p.1 ∈ Icc (-(δ / 2)) (δ / 2)
    · have hT : |p.1| ≤ δ / 2 := abs_le.mpr hTime
      have hOutside : r < ‖p.2‖ := by
        by_contra! h
        exact hp ⟨by apply abs_le.mp; linarith,
          by simpa [Metric.mem_closedBall, dist_zero_right] using h⟩
      have hNear : ∀ᶠ s in 𝓝 p.1, |s| < δ :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds (show |p.1| < δ by linarith)
      have hEqual : (fun s => flatQ (c := c) u i (s,p.2)) =ᶠ[𝓝 p.1] fun _ => 0 :=
        hNear.mono fun s hs => hQ s hs.le p.2 hOutside i
      have hp0 := (flatQ_hasDerivAt (c := c) u i p.1 p.2).deriv
      rw [hEqual.deriv_eq, deriv_const] at hp0
      simp [flatSwitchComponent, hEqual.self_of_nhds, ← hp0]
    · have ht : p.1 ∉ tsupport θ := fun h => hTime (hSupp h)
      have h0 : θ p.1 = 0 := image_eq_zero_of_notMem_tsupport ht
      have h1 : deriv θ p.1 = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => ht (tsupport_deriv_subset h))
      simp [flatSwitchComponent, h0, h1]
  let J := flatEquatorSource (c := c) θ u
  have hMJ : tsupport J.1 ⊆ Icc (-δ) δ ×ˢ Metric.closedBall (0 : Space3) r := by
    apply closure_minimal _ hK.isClosed
    intro p hp
    by_contra h
    apply hp
    apply Matrix.ext
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [J, flatEquatorSource, hComp _ p h]
  have hSJ : tsupport J.2 ⊆ Icc (-δ) δ ×ˢ Metric.closedBall (0 : Space3) r := by
    apply closure_minimal _ hK.isClosed
    exact fun p hp => by_contra fun h => hp (hComp sc p h)
  have hL : locus J ⊆ D.domain := union_subset (hMJ.trans hInside) (hSJ.trans hInside)
  refine ⟨δ, hδ, r, hr, θ, hθ, hSupp, β.integral_normed, hInside, hQ, ?_⟩
  refine ⟨⟨⟨hK.of_isClosed_subset (isClosed_tsupport _) hMJ, flatSwitch_metric_smooth hθ u,
    flatSwitch_symm θ u⟩, hK.of_isClosed_subset (isClosed_tsupport _) hSJ,
    flatSwitchComponent_smooth hθ u sc, ?_, ?_⟩, hL⟩
  · rintro t ⟨p,hp,rfl⟩
    have hD := hL hp
    rw [flatDiamond_domain] at hD
    change ‖p.2‖ + |p.1| < b at hD
    obtain ⟨hPast, hFuture⟩ := flatDiamond_tip_dates D
    apply D.regular.2.1
    rw [hPast, hFuture]
    exact abs_le.mp (by linarith [norm_nonneg p.2])
  · intro p _ j
    have hZero (i : Index) : d4 D.field i p = 0 := by
      rw [flatDiamond_field_zero D]
      change d4 (fun _ => 0) i p = 0
      simp [d4]
    simp only [flatDiamond_vacuum D, vacuumConnection, hZero, zero_mul, add_zero,
      Finset.sum_const_zero, mul_zero]
    change 2 * (∑ i, d4 (fun z => J.1 z i j) i p) = 0
    rw [flatSwitch_d4_divergence hθ u, mul_zero]

end QG.Scalar.Laboratory
