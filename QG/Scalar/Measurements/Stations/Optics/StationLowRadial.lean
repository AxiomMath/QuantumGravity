import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipolePivot
import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointTaylor

/-! Radial field reads on the closed segment and the joint dipole quotient. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedFibreDerivative_eq from QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointQuotient
open private seedMaster_dipolePivot_eq from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipolePivot

set_option maxHeartbeats 1200000

/-- The scalar reads extend to the axis and the joint fifth-radius
quotient matches the physical dipole pivot at positive radius. -/
theorem stationLowRadial {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {u : ℝ} (hu : u ∈ P.U)
    {O : Set (Param × ℝ)} {I : Set ℝ} (ho : IsOpen O) (hi : IsOpen I)
    (hc : Convex ℝ I) (h₀ : (0:ℝ) ∈ I)
    {p : Param × ℝ} (hp : p ∈ O) {η : ℝ} (hη : η ≠ 0)
    {k F U Q : (Param × ℝ) × ℝ → ℝ}
    (hk : ContDiffOn ℝ ∞ k (O ×ˢ I))
    (hF : ContDiffOn ℝ ∞ F (O ×ˢ I)) (hU : ContDiffOn ℝ ∞ U (O ×ˢ I))
    (hQ : k (p,0) = 1 → seedFibreDerivative k (p,0) = 0 → F (p,0) = U (p,0) →
      ∀ r ∈ I, 0 < r → ∀ (η : ℝ) (W : ℝ → ℝ),
      W 0 = 0 → ContinuousOn W (Icc 0 r) →
      (∀ s ∈ Ioo 0 r, HasDerivAt W
        (η^2 * s^2 * (F (p,s) * (k (p,s) * F (p,s) - U (p,s)) +
          s * (F (p,s) * seedFibreDerivative U (p,s) - U (p,s) * seedFibreDerivative F (p,s)))) s) →
      W r = r^5 * η^2 * Q (p,r))
    (hRead : ∀ r ∈ I ∩ P.S, 0 < r →
      P.fields.k (u,r) = k (p,r) ∧ radialSliceDeriv P.fields.φ (u,r) = η * F (p,r) ∧
        angularSliceDeriv P.fields.φ (u,r) = η * U (p,r)) :
    ∀ r ∈ I ∩ P.S, 0 ≤ r →
      radialSliceDeriv P.fields.φ (u,r) = η * F (p,r) ∧
      angularSliceDeriv P.fields.φ (u,r) = η * U (p,r) ∧
      (0 < r → seedMasterDipolePivot P (u,r) = r^5 * η^2 * Q (p,r)) := by
  let κ (s : ℝ) := P.fields.k (u,s)
  let f (s : ℝ) := radialSliceDeriv P.fields.φ (u,s)
  let g (s : ℝ) := angularSliceDeriv P.fields.φ (u,s)
  let W (s : ℝ) := seedMasterDipolePivot P (u,s)
  have hS₀ : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl, P.rim_pos.le⟩
  have hReadNear (s : ℝ) (hs : s ∈ I ∩ P.S) (hpos : 0 < s) :
      ∀ᶠ t in 𝓝 s, κ t = k (p,t) ∧ f t = η * F (p,t) ∧ g t = η * U (p,t) := by
    have h := ((hi.inter P.open_s).inter isOpen_Ioi).eventually_mem
      (show s ∈ (I ∩ P.S) ∩ Ioi 0 from ⟨hs, hpos⟩)
    exact h.mono fun t ht => hRead t ht.1 ht.2
  have hRight : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I ∩ P.S ∧ 0 < s := by
    have hInside : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I ∩ P.S :=
      nhdsWithin_le_nhds ((hi.inter P.open_s).mem_nhds ⟨h₀, hS₀⟩)
    exact hInside.and self_mem_nhdsWithin
  have hLimit {a d : ℝ → ℝ} (ha : ContinuousAt a 0) (hd : ContinuousAt d 0)
      (he : a =ᶠ[𝓝[>] (0 : ℝ)] d) : a 0 = d 0 :=
    tendsto_nhds_unique_of_eventuallyEq (ha.tendsto.mono_left nhdsWithin_le_nhds)
      (hd.tendsto.mono_left nhdsWithin_le_nhds) he
  have hSeedLine : ContDiff ℝ ∞ (fun s : ℝ => (u,s)) := contDiff_const.prodMk contDiff_id
  have hChartLine : ContDiff ℝ ∞ (fun s : ℝ => (p,s)) := contDiff_const.prodMk contDiff_id
  have hSeedAt {A : QuotientPoint → ℝ} (hA : ContDiffOn ℝ ∞ A (P.U ×ˢ P.S)) :
      ContDiffAt ℝ ∞ (fun s => A (u,s)) 0 :=
    (hA.contDiffAt ((P.open_u.prod P.open_s).mem_nhds ⟨hu, hS₀⟩)).comp 0 hSeedLine.contDiffAt
  have hChartAt {A : (Param × ℝ) × ℝ → ℝ} (hA : ContDiffOn ℝ ∞ A (O ×ˢ I)) :
      ContDiffAt ℝ ∞ (fun s => A (p,s)) 0 :=
    (hA.contDiffAt ((ho.prod hi).mem_nhds ⟨hp, h₀⟩)).comp 0 hChartLine.contDiffAt
  obtain ⟨hg, hf⟩ := seedUpper_sliceSmooth (P.open_u.prod P.open_s) P.fields.smooth.2.2
  have hκ : ContDiffAt ℝ ∞ κ 0 := hSeedAt P.fields.smooth.1
  have hCutK := hChartAt hk
  have hVertex := P.vertexScalarJet hχ hz hu
  obtain ⟨hVertexK, hVertexV⟩ := (P.fields.vertex u hu).2.2.2
  have hK₀ : k (p,0) = 1 :=
    (hLimit hκ.continuousAt hCutK.continuousAt
      (hRight.mono fun s hs => (hRead s hs.1 hs.2).1)).symm.trans hVertexK
  have hK₁ : seedFibreDerivative k (p,0) = 0 := by
    have hDeriv : deriv κ =ᶠ[𝓝[>] (0 : ℝ)] deriv (fun s => k (p,s)) := by
      filter_upwards [hRight] with s hs
      have hEq : κ =ᶠ[𝓝 s] fun t => k (p,t) :=
        (hReadNear s hs.1 hs.2).mono fun _ ht => ht.1
      exact hEq.deriv_eq
    have hAtZero := hLimit (hκ.derivWithin (m := 1) (by simp)).continuousAt
      (hCutK.derivWithin (m := 1) (by simp)).continuousAt hDeriv
    exact (seedFibreDerivative_eq ho hi hk hp h₀).deriv.symm.trans
      (hAtZero.symm.trans hVertex.2.1)
  have hF₀ : f 0 = η * F (p,0) :=
    hLimit (hSeedAt hf).continuousAt (continuousAt_const.mul (hChartAt hF).continuousAt)
      (hRight.mono fun s hs => (hRead s hs.1 hs.2).2.1)
  have hU₀ : g 0 = η * U (p,0) :=
    hLimit (hSeedAt hg).continuousAt (continuousAt_const.mul (hChartAt hU).continuousAt)
      (hRight.mono fun s hs => (hRead s hs.1 hs.2).2.2)
  have hFU : F (p,0) = U (p,0) :=
    mul_left_cancel₀ hη (hF₀.symm.trans (hVertex.1.trans hU₀))
  have hW₀ : W 0 = 0 := by
    simp [W, seedMaster_dipolePivot_eq, hVertexV]
  intro r hr hrNonneg
  rcases eq_or_lt_of_le hrNonneg with rfl | hrPos
  · exact ⟨hF₀, hU₀, fun hpos => (lt_irrefl _ hpos).elim⟩
  obtain ⟨_, hFr, hUr⟩ := hRead r hr hrPos
  refine ⟨hFr, hUr, fun _ => ?_⟩
  have hSubI := hc.ordConnected.out h₀ hr.1
  have hSubS := P.convex_s.ordConnected.out hS₀ hr.2
  have hWCont : ContinuousOn W (Icc 0 r) := by
    have hLine := hSeedLine.continuous.continuousOn (s := Icc 0 r)
    have hMaps : MapsTo (fun s => (u,s)) (Icc 0 r) (P.U ×ˢ P.S) :=
      fun s hs => ⟨hu, hSubS hs⟩
    have hKc : ContinuousOn κ (Icc 0 r) := P.fields.smooth.1.continuousOn.comp hLine hMaps
    have hVc := P.fields.smooth.2.1.continuousOn.comp hLine hMaps
    have hFc : ContinuousOn f (Icc 0 r) := hf.continuousOn.comp hLine hMaps
    have hUc : ContinuousOn g (Icc 0 r) := hg.continuousOn.comp hLine hMaps
    have hId : ContinuousOn (fun s : ℝ => s) (Icc 0 r) := continuous_id.continuousOn
    simp only [W, seedMaster_dipolePivot_eq]
    exact (((hId.mul hKc).sub hVc).const_mul (6/c.gamma)).add
      (((hVc.mul (hId.pow 2)).mul (hFc.pow 2)).div_const 2) |>.sub
      (((hId.pow 2).mul hFc).mul (hId.mul hUc))
  refine hQ hK₀ hK₁ hFU r hr.1 hrPos η W hW₀ hWCont ?_
  intro s hs
  have hsI := hSubI (Ioo_subset_Icc_self hs)
  have hsS := hSubS (Ioo_subset_Icc_self hs)
  have hNear := hReadNear s ⟨hsI, hsS⟩ hs.1
  have hFNear : f =ᶠ[𝓝 s] fun t => η * F (p,t) := hNear.mono fun _ ht => ht.2.1
  have hUNear : g =ᶠ[𝓝 s] fun t => η * U (p,t) := hNear.mono fun _ ht => ht.2.2
  have hF' := ((seedFibreDerivative_eq ho hi hF hp hsI).const_mul η).congr_of_eventuallyEq hFNear
  have hU' := ((seedFibreDerivative_eq ho hi hU hp hsI).const_mul η).congr_of_eventuallyEq hUNear
  have hC := ((hasDerivAt_id' s).fun_pow 2).fun_mul hF'
  have hG := (hasDerivAt_id' s).fun_mul hU'
  simp only [W, seedMaster_dipolePivot_eq]
  apply (P.lowPolar_derivative hχ hz ⟨hu, hsS⟩ hs.1).congr_deriv
  change s^2 * f s * deriv (fun t => t * g t) s -
      deriv (fun t => t^2 * f t) s * (s * g s) + s^2 * κ s * (f s)^2 = _
  rw [hC.deriv, hG.deriv, (hNear.mono fun _ ht => ht.1).self_of_nhds,
    hFNear.self_of_nhds, hUNear.self_of_nhds]
  ring

/-- The same smooth quotient works for every physical radial line
whose positive-radius reads agree with the joint chart. -/
theorem stationLowJointPivot {O : Set (Param × ℝ)} {I : Set ℝ} (ho : IsOpen O) (hi : IsOpen I)
    (hc : Convex ℝ I) (h₀ : (0:ℝ) ∈ I)
    {k F U : (Param × ℝ) × ℝ → ℝ}
    (hk : ContDiffOn ℝ ∞ k (O ×ˢ I))
    (hF : ContDiffOn ℝ ∞ F (O ×ˢ I)) (hU : ContDiffOn ℝ ∞ U (O ×ˢ I)) :
    ∃ Q : (Param × ℝ) × ℝ → ℝ, ContDiffOn ℝ ∞ Q (O ×ˢ I) ∧
      ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
        {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
        (P : SeedDiamondRawInputs e z τ b) (_hχ : Completion χ) (_hz : Seed c χ θ z)
        {u : ℝ}, u ∈ P.U → ∀ p ∈ O, ∀ η : ℝ, η ≠ 0 →
        (∀ r ∈ I ∩ P.S, 0 < r →
          P.fields.k (u,r) = k (p,r) ∧ radialSliceDeriv P.fields.φ (u,r) = η * F (p,r) ∧
          angularSliceDeriv P.fields.φ (u,r) = η * U (p,r)) →
        ∀ r ∈ I ∩ P.S, 0 ≤ r →
          radialSliceDeriv P.fields.φ (u,r) = η * F (p,r) ∧
          angularSliceDeriv P.fields.φ (u,r) = η * U (p,r) ∧
          (0 < r → seedMasterDipolePivot P (u,r) = r^5 * η^2 * Q (p,r)) := by
  obtain ⟨Q, hSmooth, hTaylor⟩ := seedDipoleJoint_quotient_of_reads ho hi hc h₀ hk hF hU
  refine ⟨Q, hSmooth, ?_⟩
  intro c x e z τ b χ θ P hχ hz u hu p hp η hη hRead
  exact stationLowRadial P hχ hz hu ho hi hc h₀ hp hη hk hF hU (hTaylor p hp) hRead

end QG.Scalar.Measurements.Stations
