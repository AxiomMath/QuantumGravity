import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledRotation

/-! Joint smooth high-degree rotation and scaled connection across the axis. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation

set_option autoImplicit false
set_option maxHeartbeats 1200000

local notation "JointPoint" => ℝ × (Param × ℝ) × QuotientPoint

/-- The determinant, rotation and scaled connection depend smoothly on the
inverse degree and the translated chart wherever the scaled determinant is nonzero. -/
theorem stationJointRotation (c : Constants)
    {Ω : Set ((Param × ℝ) × QuotientPoint)} (ho : IsOpen Ω)
    {k F U D : (Param × ℝ) × QuotientPoint → ℝ}
    (hk : ContDiffOn ℝ ∞ k Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (hU : ContDiffOn ℝ ∞ U Ω) (hD : ContDiffOn ℝ ∞ D Ω) :
    ∃ V : Set (ℝ × (Param × ℝ) × QuotientPoint), IsOpen V ∧
      (∀ q ∈ Icc 0 (1/6:ℝ), ∀ d ∈ Ω, d.2.2 = 0 → k d ≠ 0 → D d = k d → (q,d) ∈ V) ∧
      ∃ δ : ℝ × (Param × ℝ) × QuotientPoint → ℝ,
      ∃ O A : ℝ × (Param × ℝ) × QuotientPoint → Block2,
        ContDiffOn ℝ ∞ δ V ∧ ContDiffOn ℝ ∞ O V ∧ ContDiffOn ℝ ∞ A V ∧
        (∀ v ∈ V, v.1 < 1/2 ∧ v.2 ∈ Ω ∧ δ v ≠ 0) ∧
        ∀ {x : Realized c} {e : Canonical.Background x} {z : Label} {τ b : ℝ}
          {χ : Test} {θ : Param} (P : SeedDiamondRawInputs e z τ b)
          (hχ : Completion χ) (hz : Seed c χ θ z) (a : ℝ), 6 ≤ a →
          ∀ (y : Param × ℝ) (p : QuotientPoint), p ∈ (P.realize hχ hz).patch →
          (a⁻¹,y,p) ∈ V →
          (∀ᶠ r in 𝓝 p, P.fields.k r = k (y,r) ∧ radialSliceDeriv P.fields.φ r = F (y,r) ∧
            angularSliceDeriv P.fields.φ r = U (y,r) ∧ P.fields.V r = r.2 * D (y,r)) →
          seedMasterScaledDet P (fun r => D (y,r)) (a⁻¹,p) = δ (a⁻¹,y,p) ∧
          seedMasterO P a p = O (a⁻¹,y,p) ∧
          seedMasterPolarConnection P a p = a⁻¹ • A (a⁻¹,y,p) := by
  let S : Set JointPoint := Iio (1/2 : ℝ) ×ˢ Ω
  let den (v : JointPoint) := 1 - 2*v.1
  let B (v : JointPoint) := Real.sqrt (c.gamma / den v)
  let ζ (v : JointPoint) := B v * v.2.2.2 * U v.2
  let Θ (v : JointPoint) := B v * v.2.2.2 * F v.2 / 2
  let Z (v : JointPoint) := v.1 * ζ v
  let W (v : JointPoint) := k v.2 + v.1 * (3*(k v.2 - D v.2) +
    c.gamma * D v.2 * v.2.2.2^2 * (F v.2)^2 / 4) / den v
  let pivot (v : JointPoint) := W v - Θ v * Z v
  let δ (v : JointPoint) := (pivot v)^2 + (Z v)^2
  let V := S ∩ {v | δ v ≠ 0}
  let O₁ (v : JointPoint) : Block2 :=
    (δ v)⁻¹ • !![-2*v.1*(ζ v)^2, -2*ζ v*pivot v; 2*ζ v*pivot v, -2*v.1*(ζ v)^2]
  let O (v : JointPoint) : Block2 := 1 + v.1 • O₁ v
  let A (v : JointPoint) : Block2 := (O v)ᵀ *
    (fderiv ℝ O₁ v (0,0,(1,0)) - (D v.2/2) • fderiv ℝ O₁ v (0,0,(0,1)))
  have hS : IsOpen S := isOpen_Iio.prod ho
  have hProj : MapsTo Prod.snd S Ω := fun _ hv => hv.2
  have hDen : ContDiffOn ℝ ∞ den S :=
    contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_fst)
  have hDenPos (v : JointPoint) (hv : v ∈ S) : 0 < den v := by
    have hq : v.1 < 1/2 := hv.1
    dsimp [den]
    linarith
  have hB : ContDiffOn ℝ ∞ B S := by
    apply (contDiffOn_const.div hDen (fun v hv => (hDenPos v hv).ne')).sqrt
    exact fun v hv => div_ne_zero (QG.Geometry.gamma_pos c).ne' (hDenPos v hv).ne'
  have hRad : ContDiffOn ℝ ∞ (fun v : JointPoint => v.2.2.2) S := contDiffOn_snd.snd.snd
  have hk' := hk.comp contDiffOn_snd hProj
  have hF' := hF.comp contDiffOn_snd hProj
  have hD' := hD.comp contDiffOn_snd hProj
  have hζ : ContDiffOn ℝ ∞ ζ S := (hB.mul hRad).mul (hU.comp contDiffOn_snd hProj)
  have hΘ : ContDiffOn ℝ ∞ Θ S := ((hB.mul hRad).mul hF').div_const 2
  have hZ : ContDiffOn ℝ ∞ Z S := contDiffOn_fst.mul hζ
  have hW : ContDiffOn ℝ ∞ W S :=
    hk'.add ((contDiffOn_fst.mul ((contDiffOn_const.mul (hk'.sub hD')).add
      ((((contDiffOn_const.mul hD').mul (hRad.pow 2)).mul (hF'.pow 2)).div_const 4))).div
        hDen (fun v hv => (hDenPos v hv).ne'))
  have hPivot : ContDiffOn ℝ ∞ pivot S := hW.sub (hΘ.mul hZ)
  have hδ : ContDiffOn ℝ ∞ δ S := (hPivot.pow 2).add (hZ.pow 2)
  have hV : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr fun v hv => ?_
    have hNear := hS.mem_nhds hv.1
    exact inter_mem hNear ((hδ.continuousOn.continuousAt hNear).tendsto
      (isClosed_singleton.isOpen_compl.mem_nhds hv.2))
  have hCore (q : ℝ) (hq : q ∈ Icc 0 (1/6:ℝ))
      (d : (Param × ℝ) × QuotientPoint) (hd : d ∈ Ω) (hr : d.2.2 = 0)
      (hk₀ : k d ≠ 0) (hDk : D d = k d) : (q,d) ∈ V := by
    refine ⟨⟨hq.2.trans_lt (by norm_num), hd⟩, ?_⟩
    simpa [δ, pivot, W, Θ, Z, ζ, hr, hDk] using pow_ne_zero 2 hk₀
  have hSub : V ⊆ S := inter_subset_left
  have hO₁ : ContDiffOn ℝ ∞ O₁ V := by
    let L : (Fin 2 → Fin 2 → ℝ) ≃L[ℝ] Block2 :=
      (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
    have hInv := (hδ.mono hSub).inv (fun _ hv => hv.2)
    have hDiag : ContDiffOn ℝ ∞ (fun v : JointPoint => (δ v)⁻¹ * (-2*v.1*(ζ v)^2)) V :=
      hInv.mul ((contDiffOn_const.mul contDiffOn_fst).mul ((hζ.mono hSub).pow 2))
    have hOff (s : ℝ) :
        ContDiffOn ℝ ∞ (fun v : JointPoint => (δ v)⁻¹ * (s*ζ v*pivot v)) V :=
      hInv.mul ((contDiffOn_const.mul (hζ.mono hSub)).mul (hPivot.mono hSub))
    have hEntries : ∀ i j, ContDiffOn ℝ ∞ (fun v => O₁ v i j) V := by
      intro i j
      fin_cases i <;> fin_cases j
      · exact hDiag
      · exact hOff (-2)
      · exact hOff 2
      · exact hDiag
    exact L.contDiff.contDiffOn.comp (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hEntries i))
      (fun _ _ => mem_univ _)
  have hO : ContDiffOn ℝ ∞ O V := contDiffOn_const.add (contDiffOn_fst.smul hO₁)
  have hA : ContDiffOn ℝ ∞ A V := by
    let tr : Block2 ≃L[ℝ] Block2 :=
      (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toContinuousLinearEquiv
    have hOt : ContDiffOn ℝ ∞ (fun v => (O v)ᵀ) V :=
      tr.contDiff.contDiffOn.comp hO (fun _ _ => mem_univ _)
    have hDeriv := hO₁.fderiv_of_isOpen hV (m := ∞) (by simp)
    exact hOt.mul ((hDeriv.clm_apply contDiffOn_const).sub
      (((hD'.mono hSub).div_const 2).smul (hDeriv.clm_apply contDiffOn_const)))
  refine ⟨V, hV, hCore, δ, O, A, hδ.mono hSub, hO, hA, fun v hv => ⟨hv.1.1, hv.1.2, hv.2⟩, ?_⟩
  intro x e z τ b χ θ P hχ hz a ha y p hp hIn hRead
  let q := a⁻¹
  let D₀ (r : QuotientPoint) := D (y,r)
  have ha₂ : 2 < a := by linarith
  have hReads (r : QuotientPoint) (hkEq : P.fields.k r = k (y,r))
      (hFEq : radialSliceDeriv P.fields.φ r = F (y,r))
      (hUEq : angularSliceDeriv P.fields.φ r = U (y,r)) :
      seedMasterScaledDet P D₀ (q,r) = δ (q,y,r) ∧
      seedMasterScaledO₁ P D₀ (q,r) = O₁ (q,y,r) := by
    have hζEq : seedMasterScaledZFactor P (q,r) = ζ (q,y,r) := by
      simp only [seedMasterScaledZFactor, seedMasterScaledB, ζ, B, den, hUEq]
    have hPivotEq : seedMasterScaledPivot P D₀ (q,r) = pivot (q,y,r) := by
      simp only [seedMasterScaledPivot, seedMasterScaledW, seedMasterScaledTheta, seedMasterScaledZ,
        seedMasterScaledB, pivot, W, Θ, Z, B, den, D₀, hkEq, hFEq, hζEq]
    have hDetEq : seedMasterScaledDet P D₀ (q,r) = δ (q,y,r) := by
      simp only [seedMasterScaledDet, seedMasterScaledZ, δ, Z, hPivotEq, hζEq]
    exact ⟨hDetEq, by simp only [seedMasterScaledO₁, O₁, hDetEq, hPivotEq, hζEq]⟩
  have hEq : seedMasterO P a =ᶠ[𝓝 p] fun r => O (q,y,r) := by
    filter_upwards [(P.realize hχ hz).chart.1.eventually_mem hp, hRead] with r hr hReadR
    have hOEq := P.seedMaster_scaledO_eq D₀ ha₂ hReadR.2.2.2
      (P.seedMaster_det_pos hχ hz ha₂ hr).ne'.isUnit
    rw [hOEq, (hReads r hReadR.1 hReadR.2.1 hReadR.2.2.1).2]
  have hReadP := hRead.self_of_nhds
  refine ⟨(hReads p hReadP.1 hReadP.2.1 hReadP.2.2.1).1, hEq.eq_of_nhds, ?_⟩
  have hDiff : DifferentiableAt ℝ O₁ (q,y,p) :=
    (hO₁.contDiffAt (hV.mem_nhds hIn)).differentiableAt (by simp)
  have hu : HasDerivAt (fun s : ℝ => (q,y,(s,p.2))) (0,0,(1,0)) p.1 :=
    (hasDerivAt_const p.1 q).prodMk ((hasDerivAt_const p.1 y).prodMk
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)))
  have hr : HasDerivAt (fun s : ℝ => (q,y,(p.1,s))) (0,0,(0,1)) p.2 :=
    (hasDerivAt_const p.2 q).prodMk ((hasDerivAt_const p.2 y).prodMk
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)))
  have hPathU : Tendsto (fun s : ℝ => (s,p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have hPathR : Tendsto (fun s : ℝ => (p.1,s)) (𝓝 p.2) (𝓝 p) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hu' := (hDiff.hasFDerivAt.comp_hasDerivAt _ hu).const_smul q |>.const_add (1 : Block2)
  have hr' := (hDiff.hasFDerivAt.comp_hasDerivAt _ hr).const_smul q |>.const_add (1 : Block2)
  have hDu : angularSliceDeriv (seedMasterO P a) p = q • fderiv ℝ O₁ (q,y,p) (0,0,(1,0)) :=
    (hu'.congr_of_eventuallyEq (hEq.comp_tendsto hPathU)).deriv
  have hDr : radialSliceDeriv (seedMasterO P a) p = q • fderiv ℝ O₁ (q,y,p) (0,0,(0,1)) :=
    (hr'.congr_of_eventuallyEq (hEq.comp_tendsto hPathR)).deriv
  have hSpeed : monopoleD P p = D (y,p) := by
    have hPos : 0 < p.2 := hp.2.2
    rw [monopoleD, hReadP.2.2.2, mul_div_cancel_left₀ _ hPos.ne']
  change (seedMasterO P a p)ᵀ * (angularSliceDeriv (seedMasterO P a) p -
    (monopoleD P p/2) • radialSliceDeriv (seedMasterO P a) p) = q • A (q,y,p)
  rw [hEq.eq_of_nhds, hDu, hDr, hSpeed]
  change (O (q,y,p))ᵀ * (q • fderiv ℝ O₁ (q,y,p) (0,0,(1,0)) -
    (D (y,p)/2) • (q • fderiv ℝ O₁ (q,y,p) (0,0,(0,1)))) = q •
    ((O (q,y,p))ᵀ * (fderiv ℝ O₁ (q,y,p) (0,0,(1,0)) -
      (D (y,p)/2) • fderiv ℝ O₁ (q,y,p) (0,0,(0,1))))
  rw [smul_comm (D (y,p)/2) q, ← smul_sub, mul_smul_comm]

end QG.Scalar.Measurements.Stations
