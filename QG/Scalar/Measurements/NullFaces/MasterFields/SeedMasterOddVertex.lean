import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddWave
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterRadialZero

/-! Vanishing of the radially constant odd defect from its vertex limit. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMasterOdd_radial_congr seedMasterOdd_angular_congr
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddWave

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x₀ : Realized c} {e : QG.Canonical.Background x₀}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- A function with zero radial derivative and zero right limit at the vertex
vanishes on every positive-radius leaf of the original chart. -/
theorem SeedDiamondRawInputs.seedMaster_radial_zero
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (F : QuotientPoint → ℝ) :
    let D := P.realize hχ hz
    (∀ p ∈ D.patch, DifferentiableAt ℝ F p ∧ radialSliceDeriv F p = 0) →
    (∀ u ∈ P.U, Tendsto (fun r => F (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 0)) →
    ∀ p ∈ D.patch, F p = 0 := by
  intro D hd ht p hp
  have hS₀ : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  have hSub : Icc 0 p.2 ⊆ P.S := P.convex_s.ordConnected.out hS₀ hp.2.1
  refine seedMaster_cut_zero (R := p.2) (f := fun r => F (p.1,r)) ?_ (ht p.1 hp.1)
    _ ⟨hp.2.2,le_rfl⟩
  intro r hr
  have h := hd (p.1,r) ⟨hp.1,hSub (Ioc_subset_Icc_self hr),hr.1⟩
  exact (seedUpper_sliceR h.1).congr_deriv h.2

private theorem seedMasterOddVertex_angular_continuousAt {F : QuotientPoint → ℝ} {p : QuotientPoint}
    (hF : ContDiffAt ℝ 1 F p) : ContinuousAt (angularSliceDeriv F) p := by
  have hD : ContDiffAt ℝ 0 (fderiv ℝ F) p := hF.fderiv_right (by simp)
  apply (hD.clm_apply (contDiffAt_const (c := ((1,0) : QuotientPoint)))).continuousAt.congr
  exact (hF.eventually (by simp)).mono fun _ hq => (angularSliceDeriv_eq hq.differentiableAt_one).symm

private theorem seedMasterOddVertex_eq_jets {A : Set QuotientPoint}
    (hA : IsOpen A) {F G : QuotientPoint → ℝ} (he : EqOn F G A) {q : QuotientPoint} (hq : q ∈ A) :
    radialSliceDeriv F q = radialSliceDeriv G q ∧
      angularSliceDeriv F q = angularSliceDeriv G q := by
  have hNear : ∀ᶠ s in 𝓝 q, s ∈ A := hA.mem_nhds hq
  have hEq : F =ᶠ[𝓝 q] G := hNear.mono fun s hs => he hs
  exact ⟨seedMasterOdd_radial_congr hEq, seedMasterOdd_angular_congr hEq⟩

private theorem SeedDiamondRawInputs.seedMasterOddDefect_tendsto
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (a : ℝ) {x U X₀ U₀ : QuotientPoint → ℝ} {u : ℝ} (hu : u ∈ P.U) :
    let D := P.realize hχ hz
    (∀ q ∈ D.patch, radialSliceDeriv (seedMasterOddQ D U) q =
      (a - 2) * q.2^2 * radialSliceDeriv x q) →
    ContDiffAt ℝ 2 X₀ (u,0) → ContDiffAt ℝ 2 U₀ (u,0) →
    EqOn x X₀ D.patch → EqOn U U₀ D.patch →
    Tendsto (fun r => seedMasterOddDefect D a x U (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro D hQ' hX₀ hU₀ hXe hUe
  let G (q : QuotientPoint) := radialSliceDeriv U₀ q / D.k q
  have hS₀ : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  have hSigned : P.U ×ˢ P.S ∈ 𝓝 ((u,0) : QuotientPoint) :=
    (P.open_u.prod P.open_s).mem_nhds ⟨hu,hS₀⟩
  have hk : ContDiffAt ℝ 1 D.k (u,0) := (contDiffOn_infty.mp P.fields.smooth.1 1).contDiffAt hSigned
  have hV : ContinuousAt D.V (u,0) := P.fields.smooth.2.1.continuousOn.continuousAt hSigned
  have hk₀ : D.k (u,0) ≠ 0 := (P.fields.k_pos (u,0) ⟨hu,hS₀⟩).ne'
  have hG : ContDiffAt ℝ 1 G (u,0) := (radialSliceDeriv_contDiffAt (m := 1) hU₀).div hk hk₀
  have hG₁ := seedMasterOddVertex_angular_continuousAt hG
  have hXr := (radialSliceDeriv_contDiffAt (m := 1) hX₀).continuousAt
  have hXu := seedMasterOddVertex_angular_continuousAt (hX₀.of_le (by norm_num))
  let E (q : QuotientPoint) := q.2^4 * angularSliceDeriv G q -
    (a-2) * D.V q * q.2 * radialSliceDeriv X₀ q +
    (a-2) * q.2^2 * (U₀ q + angularSliceDeriv X₀ q)
  have hE : ContinuousAt E (u,0) := by
    have hFirst := (continuous_snd.continuousAt.pow 4).mul hG₁
    have hSecond := (hV.const_mul (a-2)).mul continuous_snd.continuousAt |>.mul hXr
    have hThird := ((continuous_snd.continuousAt.pow 2).const_mul (a-2)).mul (hU₀.continuousAt.add hXu)
    exact (hFirst.sub hSecond).add hThird
  have hE₀ : E (u,0) = 0 := by simp [E]
  have hLine : ContinuousAt (fun r : ℝ => ((u,r) : QuotientPoint)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have hLimit : Tendsto (fun r => E (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun r => E (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 (E (u,0))) :=
      (hE.comp hLine).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [hE₀] using h
  have hQe : EqOn (seedMasterOddQ D U) (fun q => q.2^4 * G q) D.patch := by
    intro q hq
    change q.2^4 * radialSliceDeriv U q / D.k q = q.2^4 * (radialSliceDeriv U₀ q / D.k q)
    rw [(seedMasterOddVertex_eq_jets D.chart.1 hUe hq).1, mul_div_assoc]
  have hNear : ∀ᶠ r in 𝓝[>] (0 : ℝ), (u,r) ∈ D.patch := by
    filter_upwards [Ioo_mem_nhdsGT P.rim_pos] with r hr
    exact ⟨hu, P.arc ⟨hr.1.le,hr.2.le⟩, hr.1⟩
  refine hLimit.congr' ?_
  filter_upwards [hNear] with r hr
  have hq : r ≠ 0 := (D.chart.2.2.2 (u,r) hr).2.1.ne'
  have hQa := (seedMasterOddVertex_eq_jets D.chart.1 hQe hr).2
  have hXa := seedMasterOddVertex_eq_jets D.chart.1 hXe hr
  have hUAt := hUe hr
  have hRadial := hQ' (u,r) hr
  have hScale : angularSliceDeriv (fun q => q.2^4 * G q) (u,r) =
      r^4 * angularSliceDeriv G (u,r) :=
    deriv_const_mul_field (r^4)
  simp only [seedMasterOddDefect,E]
  rw [hQa,hScale,hRadial,hXa.1,hXa.2,hUAt]
  field_simp [hq]

/-- Signed vertex extensions of the shape and shift with two continuous derivatives
give the vanishing odd defect on the entire positive-radius patch. -/
theorem SeedDiamondRawInputs.seedMasterOddDefect_zero
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (a : ℝ) {x U : QuotientPoint → ℝ} :
    let D := P.realize hχ hz
    ContDiffOn ℝ 2 x D.patch → ContDiffOn ℝ 3 U D.patch →
    (∀ q ∈ D.patch, radialSliceDeriv (seedMasterOddQ D U) q =
      (a - 2) * q.2^2 * radialSliceDeriv x q) →
    (∀ q ∈ D.patch, 2*q.2*radialSliceDeriv (angularSliceDeriv (fun s => s.2*x s)) q =
      radialSliceDeriv (fun s => s.2 * D.V s * radialSliceDeriv x s) q -
        radialSliceDeriv (fun s => s.2^2 * U s) q) →
    ∀ (X₀ U₀ : QuotientPoint → ℝ),
    (∀ u ∈ P.U, ContDiffAt ℝ 2 X₀ (u,0)) →
    (∀ u ∈ P.U, ContDiffAt ℝ 2 U₀ (u,0)) →
    EqOn x X₀ D.patch → EqOn U U₀ D.patch →
    ∀ p ∈ D.patch, seedMasterOddDefect D a x U p = 0 := by
  intro D hx hU hQ' hShape X₀ U₀ hx₀ hU₀ hXe hUe
  refine P.seedMaster_radial_zero hχ hz (seedMasterOddDefect D a x U)
    (P.seedMasterOddDefect_radial hχ hz a hx hU hQ' hShape) fun u hu => ?_
  exact SeedDiamondRawInputs.seedMasterOddDefect_tendsto P hχ hz a hu hQ'
    (hx₀ u hu) (hU₀ u hu) hXe hUe

end QG.Scalar.Laboratory
