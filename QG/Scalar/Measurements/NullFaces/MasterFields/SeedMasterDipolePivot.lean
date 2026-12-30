import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointQuotient
import QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
import QG.Scalar.Measurements.NullFaces.Flux.SeedLowEnergyPivots

/-! The original dipole momentum pivot on the signed seed chart. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Canonical.Null
open QG.ScalarModel.Null (Completion Param Seed QuotientPoint polarA)
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedFibreDerivative_eq from QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointQuotient
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarM seedHighPolarW seedHighPolarX seedHighPolarY
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private polarEntries from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private lowEnergy_nonzero from QG.Scalar.Measurements.NullFaces.Flux.SeedLowEnergyPivots

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

/-- The dipole pivot of the original polar momentum matrix. -/
def seedMasterDipolePivot (E : SeedDiamondRawInputs e z τ b) (p : QuotientPoint) : ℝ :=
  seedHighPolarW E 2 p - p.2^2 * radialSliceDeriv E.fields.φ p * monopoleG E p

private theorem seedMaster_dipolePivot_eq (E : SeedDiamondRawInputs e z τ b)
    (p : QuotientPoint) :
    seedMasterDipolePivot E p =
      6/c.gamma * (p.2 * E.fields.k p - E.fields.V p) +
        E.fields.V p * p.2^2 * (radialSliceDeriv E.fields.φ p)^2/2 -
        (p.2^2 * radialSliceDeriv E.fields.φ p) * (p.2 * angularSliceDeriv E.fields.φ p) := by
  unfold seedMasterDipolePivot seedHighPolarW monopoleG
  ring

private theorem seedMaster_dipolePivot_cut (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (r : ℝ) :
    seedMasterDipolePivot E (0,r) = lowW (E.realize hχ hz) r := by
  unfold seedMasterDipolePivot seedHighPolarW monopoleG lowW polarW c₁
  rw [show (E.realize hχ hz).k (0,r) = E.fields.k (0,r) from rfl,
    show (E.realize hχ hz).V (0,r) = E.fields.V (0,r) from rfl,
    show φr (E.realize hχ hz) r = radialSliceDeriv E.fields.φ (0,r) from rfl,
    show φu (E.realize hχ hz) r = angularSliceDeriv E.fields.φ (0,r) from rfl]
  ring

private theorem seedMaster_dipolePivot_det (E : SeedDiamondRawInputs e z τ b)
    (p : QuotientPoint) :
    (seedHighPolarM E 2 p).det = (seedMasterDipolePivot E p)^2 := by
  simp [seedHighPolarM, polarEntries, Matrix.det_fin_two, seedHighPolarX, polarA, seedHighPolarY,
    seedMasterDipolePivot]
  ring

/-- The fifth-radius quotient is jointly smooth on the original signed
chart and agrees with the actual matrix pivot at every positive radius. -/
theorem SeedDiamondRawInputs.seedMaster_dipoleFactor (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    ∃ W₀ : QuotientPoint → ℝ, ContDiffOn ℝ ∞ W₀ (E.U ×ˢ E.S) ∧
      ∀ p ∈ (E.realize hχ hz).patch, seedMasterDipolePivot E p = p.2^5 * W₀ p := by
  let F := radialSliceDeriv E.fields.φ
  let A := angularSliceDeriv E.fields.φ
  have hZero : (0 : ℝ) ∈ E.S := E.arc ⟨le_rfl,E.rim_pos.le⟩
  obtain ⟨hA,hF⟩ := seedUpper_sliceSmooth (E.open_u.prod E.open_s) E.fields.smooth.2.2
  have hK := E.fields.smooth.1
  obtain ⟨W₀,hW₀,hTaylor⟩ := seedDipoleJoint_quotient_of_reads E.open_u E.open_s E.convex_s
    hZero hK hF hA
  refine ⟨W₀,hW₀,?_⟩
  rintro ⟨u,r⟩ hp
  have hu : u ∈ E.U := hp.1
  have hrS : r ∈ E.S := hp.2.1
  have hr : 0 < r := hp.2.2
  have hSub := E.convex_s.ordConnected.out hZero hrS
  obtain ⟨hF₀,hK'₀,_⟩ := E.vertexScalarJet hχ hz hu
  obtain ⟨hK₀,hV₀⟩ := (E.fields.vertex u hu).2.2.2
  have hK₁ : seedFibreDerivative E.fields.k (u,0) = 0 :=
    (seedFibreDerivative_eq E.open_u E.open_s hK hu hZero).deriv.symm.trans hK'₀
  have hSmooth : ContDiffOn ℝ ∞ (seedMasterDipolePivot E) (E.U ×ˢ E.S) := by
    unfold seedMasterDipolePivot seedHighPolarW monopoleG
    exact ((contDiffOn_const.mul
      (((contDiffOn_const.mul contDiffOn_snd).mul hK).sub
        (contDiffOn_const.mul E.fields.smooth.2.1))).add
      (((contDiffOn_const.mul E.fields.smooth.2.1).mul (contDiffOn_snd.pow 2)).mul
        (hF.pow 2))).sub
      (((contDiffOn_snd.pow 2).mul hF).mul (contDiffOn_snd.mul hA))
  have hCont : ContinuousOn (fun s => seedMasterDipolePivot E (u,s)) (Icc 0 r) :=
    hSmooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨hu,hSub hs⟩)
  have hTip : seedMasterDipolePivot E (u,0) = 0 := by
    simp [seedMaster_dipolePivot_eq,hV₀]
  have h := hTaylor u hu hK₀ hK₁ hF₀ r hrS hr 1
    (fun s => seedMasterDipolePivot E (u,s)) hTip hCont
  rw [one_pow,mul_one] at h
  apply h
  intro s hs
  rw [one_mul]
  have hsS := hSub (Ioo_subset_Icc_self hs)
  have hA' := seedFibreDerivative_eq E.open_u E.open_s hA hu hsS
  have hF' := seedFibreDerivative_eq E.open_u E.open_s hF hu hsS
  have hC := ((hasDerivAt_id' s).fun_pow 2).fun_mul hF'
  have hG := (hasDerivAt_id' s).fun_mul hA'
  simp only [seedMaster_dipolePivot_eq]
  apply (E.lowPolar_derivative hχ hz ⟨hu,hsS⟩ hs.1).congr_deriv
  change s^2 * F (u,s) * deriv (fun t => t * A (u,t)) s -
    deriv (fun t => t^2 * F (u,t)) s * (s * A (u,s)) +
    s^2 * E.fields.k (u,s) * (F (u,s))^2 = _
  rw [hC.deriv,hG.deriv]
  ring

/-- Strictness on the central cut gives a signed neighborhood covering
the whole cut where all three dipole reads stay nonzero. -/
theorem SeedDiamondRawInputs.seedMaster_dipoleNeighborhood (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (hStrict : Strict (E.realize hχ hz) B true) :
    ∃ W₀ : QuotientPoint → ℝ, ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧ ∃ l < 0, ∃ R > E.rim,
      U ×ˢ Ioo l R ⊆ E.U ×ˢ E.S ∧
      ContDiffOn ℝ ∞ W₀ (U ×ˢ Ioo l R) ∧
      ∀ p ∈ U ×ˢ Ioo l R,
        W₀ p ≠ 0 ∧ radialSliceDeriv E.fields.φ p ≠ 0 ∧ angularSliceDeriv E.fields.φ p ≠ 0 ∧
        (0 < p.2 → seedMasterDipolePivot E p = p.2^5 * W₀ p ∧
          (seedHighPolarM E 2 p).det = (p.2^5 * W₀ p)^2 ∧
          IsUnit (seedHighPolarM E 2 p).det) := by
  obtain ⟨W₀,hW₀,hFactor⟩ := E.seedMaster_dipoleFactor hχ hz
  let P := E.U ×ˢ E.S
  let F := radialSliceDeriv E.fields.φ
  let A := angularSliceDeriv E.fields.φ
  have hP : IsOpen P := E.open_u.prod E.open_s
  obtain ⟨hA,hF⟩ := seedUpper_sliceSmooth hP E.fields.smooth.2.2
  have hZero : (0,0) ∈ P := ⟨E.zero_u,E.arc ⟨le_rfl,E.rim_pos.le⟩⟩
  have hLine : Continuous (fun r : ℝ => ((0,r) : QuotientPoint)) :=
    continuous_const.prodMk continuous_id
  have hNonzero {f : QuotientPoint → ℝ} (hf : ContDiffOn ℝ ∞ f P)
      (hBound : ∀ r ∈ Ioc 0 E.rim, B⁻¹ ≤ |f (0,r)|) :
      ∀ r ∈ Icc 0 E.rim, f (0,r) ≠ 0 :=
    lowEnergy_nonzero E.rim_pos hStrict.1
      ((hf.continuousOn.continuousAt (hP.mem_nhds hZero)).comp hLine.continuousAt) hBound
  have hFN : ∀ r ∈ Icc 0 E.rim, F (0,r) ≠ 0 :=
    hNonzero hF (fun r hr => ((hStrict.2 r hr).1 rfl).2.1)
  have hAN : ∀ r ∈ Icc 0 E.rim, A (0,r) ≠ 0 :=
    hNonzero hA (fun r hr => ((hStrict.2 r hr).1 rfl).1)
  have hWN : ∀ r ∈ Icc 0 E.rim, W₀ (0,r) ≠ 0 := by
    apply hNonzero hW₀
    intro r hr
    have hBound := ((hStrict.2 r hr).1 rfl).2.2
    have hPatch : (0,r) ∈ (E.realize hχ hz).patch :=
      ⟨E.zero_u, E.arc (Ioc_subset_Icc_self hr),hr.1⟩
    rw [← seedMaster_dipolePivot_cut E hχ hz, hFactor _ hPatch] at hBound
    rwa [mul_div_cancel_left₀ _ (pow_ne_zero 5 hr.1.ne')] at hBound
  let N := P ∩ {p | W₀ p ≠ 0 ∧ F p ≠ 0 ∧ A p ≠ 0}
  have hN : IsOpen N := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    have hNear := hP.mem_nhds hp.1
    have hRead {f : QuotientPoint → ℝ} (hf : ContDiffOn ℝ ∞ f P) (hn : f p ≠ 0) :
        {q | f q ≠ 0} ∈ 𝓝 p :=
      (hf.continuousOn.continuousAt hNear).tendsto
        (isClosed_singleton.isOpen_compl.mem_nhds hn)
    exact inter_mem hNear
      (inter_mem (hRead hW₀ hp.2.1) (inter_mem (hRead hF hp.2.2.1) (hRead hA hp.2.2.2)))
  have hCore : ({0} : Set ℝ) ×ˢ Icc 0 E.rim ⊆ N := by
    rintro ⟨u,r⟩ ⟨hu,hr⟩
    change u = 0 at hu
    subst u
    exact ⟨⟨E.zero_u,E.arc hr⟩,hWN r hr,hFN r hr,hAN r hr⟩
  obtain ⟨U,S,hU,hS,h₀,hArc,hTube⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hN hCore
  obtain ⟨l,hl,R,hR,hSub⟩ := seedUpper_signedInterval hS E.rim_pos hArc
  obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp hU 0 (h₀ (mem_singleton 0))
  have hMaps : Metric.ball 0 δ ×ˢ Ioo l R ⊆ N :=
    (prod_mono hBall hSub).trans hTube
  have hSigned : Metric.ball 0 δ ×ˢ Ioo l R ⊆ E.U ×ˢ E.S := fun _ hp => (hMaps hp).1
  refine ⟨W₀,Metric.ball 0 δ,Metric.isOpen_ball,Metric.mem_ball_self hδ,l,hl,R,hR,
    hSigned,hW₀.mono hSigned,?_⟩
  intro p hp
  have hNon := (hMaps hp).2
  refine ⟨hNon.1,hNon.2.1,hNon.2.2,fun hr => ?_⟩
  have hp' := hSigned hp
  have hPivot := hFactor p ⟨hp'.1,hp'.2,hr⟩
  have hDet := (seedMaster_dipolePivot_det E p).trans (congrArg (fun w => w^2) hPivot)
  refine ⟨hPivot,hDet,?_⟩
  rw [hDet]
  exact (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 5 hr.ne') hNon.1)).isUnit

end QG.Scalar.Laboratory
