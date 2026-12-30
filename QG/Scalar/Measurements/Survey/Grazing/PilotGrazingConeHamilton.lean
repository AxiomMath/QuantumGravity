import QG.Scalar.Measurements.Survey.Rim.PilotUniformRaySpray
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingQuantizedSymbol
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingHamilton

/-! The spatial and momentum Hamiltonian jets of the canonical cone. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Phase" => Space3 × Space3

private def coneHamiltonPos : Space3 →L[ℝ] PilotRayState :=
  (0 : Space3 →L[ℝ] Param).prod ((0 : Space3 →L[ℝ] ℝ).prod
    ((ContinuousLinearMap.id ℝ Space3).prod (0 : Space3 →L[ℝ] Space3)))

private def coneHamiltonMom : Space3 →L[ℝ] PilotRayState :=
  (0 : Space3 →L[ℝ] Param).prod ((0 : Space3 →L[ℝ] ℝ).prod
    ((0 : Space3 →L[ℝ] Space3).prod (ContinuousLinearMap.id ℝ Space3)))

private def coneHamiltonEmbed : Phase →L[ℝ] PilotRayState :=
  coneHamiltonPos.comp (ContinuousLinearMap.fst ℝ Space3 Space3) +
    coneHamiltonMom.comp (ContinuousLinearMap.snd ℝ Space3 Space3)

private theorem coneHamiltonEmbed_apply (w : Phase) :
    coneHamiltonEmbed w = (0, 0, w.1, w.2) := by
  simp [coneHamiltonEmbed, coneHamiltonPos, coneHamiltonMom]

private theorem coneHamiltonHessian_slice {U : Set PilotRayState}
    {f : PilotRayState → ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {a : PilotRayState} (ha : a ∈ U) (w : Phase) :
    iteratedFDeriv ℝ 2 (fun e => f (a + coneHamiltonEmbed e)) 0 (fun _ => w) =
      fderiv ℝ (fderiv ℝ f) a (coneHamiltonEmbed w) (coneHamiltonEmbed w) := by
  let S := (fun b : PilotRayState => a + b) ⁻¹' U
  let f₀ (b : PilotRayState) := f (a + b)
  have hS : IsOpen S := hU.preimage (continuous_const.add continuous_id)
  have hS' := hS.preimage coneHamiltonEmbed.continuous
  have hf₀ : ContDiffOn ℝ ∞ f₀ S :=
    hf.comp ((contDiff_const.add contDiff_id).contDiffOn) (fun _ hb => hb)
  have h0 : (0 : PilotRayState) ∈ S := by simpa only [S, mem_preimage, add_zero] using ha
  have h0' : coneHamiltonEmbed (0 : Phase) ∈ S := by simpa only [map_zero] using h0
  have h := coneHamiltonEmbed.iteratedFDerivWithin_comp_right hf₀ hS.uniqueDiffOn
    hS'.uniqueDiffOn h0' (by simp : (2 : ℕ∞ω) ≤ ∞)
  rw [iteratedFDerivWithin_of_isOpen 2 hS' h0', iteratedFDerivWithin_of_isOpen 2 hS h0',
    map_zero] at h
  change iteratedFDeriv ℝ 2 (fun e => f (a + coneHamiltonEmbed e)) 0 =
    (iteratedFDeriv ℝ 2 (fun b => f (a + b)) 0).compContinuousLinearMap
      (fun _ => coneHamiltonEmbed) at h
  rw [iteratedFDeriv_comp_add_left, add_zero] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply]

private theorem coneHamiltonLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Space3 →L[ℝ] E) (z : Space3) :
    L z = ∑ i, z i • L (axis i) := by
  conv_lhs => rw [← QG.Geometry.axis_sum z]
  simp only [map_sum, map_smul]

private theorem coneHamiltonBilinear
    (D : PilotRayState →L[ℝ] PilotRayState →L[ℝ] ℂ)
    (L R : Space3 →L[ℝ] PilotRayState) (x z : Space3) :
    D (L x) (R z) =
      ∑ i, ∑ j, D (L (axis i)) (R (axis j)) * ((x i:ℂ) * (z j:ℂ)) := by
  rw [coneHamiltonLinear L x, coneHamiltonLinear R z]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    Complex.real_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem pilotGrazingConeHamilton {g : Param → Metric4} {U : Set PilotRayState}
    (hU : IsOpen U)
    (hC : ContDiffOn ℝ ∞ (fun a : PilotRayState =>
      ScalarModel.Stations.coneFrequency (g a.1) a.2.1 a.2.2.1 a.2.2.2) U)
    (hEuler : ∀ a ∈ U, ScalarModel.Stations.coneFrequency (g a.1) a.2.1 a.2.2.1 a.2.2.2 =
      ⟪a.2.2.2,(pilotConeVector (g a.1) a.2.1 a.2.2.1 a.2.2.2).1⟫_ℝ) :
    ∃ A B C : PilotRayState → Mat, ContDiffOn ℝ ∞ A U ∧ ContDiffOn ℝ ∞ B U ∧
      ContDiffOn ℝ ∞ C U ∧ (∀ a ∈ U, (A a)ᵀ = A a) ∧ (∀ a ∈ U, (C a)ᵀ = C a) ∧
      ∀ a ∈ U, ∀ F : Space3 × Space3 → ℂ,
        F =ᶠ[𝓝 0] (fun w => (ScalarModel.Stations.coneFrequency (g a.1) a.2.1
          (a.2.2.1+w.1) (a.2.2.2+w.2) : ℂ)) →
        let v := pilotConeVector (g a.1) a.2.1 a.2.2.1 a.2.2.2
        PilotGrazingHamiltonJets F a.2.2.2 v.1 v.2 (A a) (B a) (C a) := by
  let f (a : PilotRayState) := ScalarModel.Stations.coneFrequency (g a.1) a.2.1 a.2.2.1 a.2.2.2
  let fC (a : PilotRayState) := (f a : ℂ)
  have hfC : ContDiffOn ℝ ∞ fC U := Complex.ofRealCLM.contDiff.comp_contDiffOn hC
  let D := fderiv ℝ (fderiv ℝ fC)
  have hD : ContDiffOn ℝ ∞ D U :=
    (hfC.fderiv_of_isOpen (m := ∞) hU (by simp)).fderiv_of_isOpen hU (by simp)
  let block (L R : Space3 →L[ℝ] PilotRayState) (a : PilotRayState) : Mat :=
    fun i j => D a (L (axis i)) (R (axis j))
  have hBlock (L R : Space3 →L[ℝ] PilotRayState) : ContDiffOn ℝ ∞ (block L R) U :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
      (hD.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hSym (a : PilotRayState) (ha : a ∈ U) :
      ∀ v w, D a v w = D a w v :=
    (hfC.contDiffAt (hU.mem_nhds ha)).isSymmSndFDerivAt (by simp)
  have hBlockSym (L : Space3 →L[ℝ] PilotRayState) (a : PilotRayState) (ha : a ∈ U) :
      (block L L a)ᵀ = block L L a := by
    ext i j
    exact hSym a ha _ _
  refine ⟨block coneHamiltonPos coneHamiltonPos, block coneHamiltonPos coneHamiltonMom,
    block coneHamiltonMom coneHamiltonMom, hBlock _ _, hBlock _ _, hBlock _ _,
    hBlockSym _, hBlockSym _, ?_⟩
  intro a ha F hF v
  let J (w : Phase) := fC (a + coneHamiltonEmbed w)
  have hJ : F =ᶠ[𝓝 0] J := by
    simpa only [J, coneHamiltonEmbed_apply, Prod.fst_add, Prod.snd_add, add_zero, fC, f] using hF
  have hfA : DifferentiableAt ℝ f a :=
    (hC.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)
  have hfC' : fderiv ℝ fC a = Complex.ofRealCLM.comp (fderiv ℝ f a) :=
    (Complex.ofRealCLM.hasFDerivAt.comp a hfA.hasFDerivAt).fderiv
  have hPosition (i : Axis) : fderiv ℝ f a (coneHamiltonPos (axis i)) = -(v.2 i) := by
    have hInsert : HasFDerivAt (fun y : Space3 => (a.1,a.2.1,y,a.2.2.2))
        coneHamiltonPos a.2.2.1 :=
      (hasFDerivAt_const a.1 a.2.2.1).prodMk
        ((hasFDerivAt_const a.2.1 a.2.2.1).prodMk
          ((hasFDerivAt_id a.2.2.1).prodMk (hasFDerivAt_const a.2.2.2 a.2.2.1)))
    have h := hfA.hasFDerivAt.comp a.2.2.1 hInsert
    change fderiv ℝ f a (coneHamiltonPos (axis i)) =
      -(-fderiv ℝ (fun y => ScalarModel.Stations.coneFrequency (g a.1) a.2.1 y a.2.2.2)
        a.2.2.1 (axis i))
    rw [neg_neg]
    exact (congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis i)) h.fderiv).symm
  have hMomentum (i : Axis) : fderiv ℝ f a (coneHamiltonMom (axis i)) = v.1 i := by
    have hInsert : HasFDerivAt (fun p : Space3 => (a.1,a.2.1,a.2.2.1,p))
        coneHamiltonMom a.2.2.2 :=
      (hasFDerivAt_const a.1 a.2.2.2).prodMk
        ((hasFDerivAt_const a.2.1 a.2.2.2).prodMk
          ((hasFDerivAt_const a.2.2.1 a.2.2.2).prodMk (hasFDerivAt_id a.2.2.2)))
    have h := hfA.hasFDerivAt.comp a.2.2.2 hInsert
    change fderiv ℝ f a (coneHamiltonMom (axis i)) =
      fderiv ℝ (ScalarModel.Stations.coneFrequency (g a.1) a.2.1 a.2.2.1) a.2.2.2 (axis i)
    exact (congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis i)) h.fderiv).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hJ.eq_of_nhds]
    simpa only [J, map_zero, add_zero, fC, f, v] using congrArg Complex.ofReal (hEuler a ha)
  · intro X z
    have hA : HasFDerivAt fC (fderiv ℝ fC a) (a + coneHamiltonEmbed 0) := by
      simpa only [map_zero, add_zero] using
        ((hfC.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
    have hSlice := hA.comp 0 ((coneHamiltonEmbed.hasFDerivAt (x := 0)).const_add a)
    rw [hJ.fderiv_eq, show fderiv ℝ J 0 = _ from hSlice.fderiv]
    change (fderiv ℝ fC a) (coneHamiltonPos X + coneHamiltonMom z) = _
    rw [hfC', ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, map_add,
      ← ContinuousLinearMap.comp_apply (fderiv ℝ f a) coneHamiltonPos,
      ← ContinuousLinearMap.comp_apply (fderiv ℝ f a) coneHamiltonMom,
      coneHamiltonLinear _ X, coneHamiltonLinear _ z]
    simp only [ContinuousLinearMap.comp_apply, smul_eq_mul, hPosition, hMomentum, neg_mul, mul_comm
      (X _), mul_comm (z _), Finset.sum_neg_distrib, grazingInner_coords, Complex.ofReal_add,
      Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul]
  · intro X z
    rw [(hJ.iteratedFDeriv ℝ 2).eq_of_nhds, coneHamiltonHessian_slice hU hfC ha]
    change D a (coneHamiltonPos X + coneHamiltonMom z) (coneHamiltonPos X + coneHamiltonMom z) = _
    dsimp only [block]
    simp only [map_add, add_apply]
    rw [hSym a ha (coneHamiltonMom z) (coneHamiltonPos X),
      coneHamiltonBilinear, coneHamiltonBilinear, coneHamiltonBilinear]
    ring

end QG.Scalar.Measurements.Stations
