import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTiltedPrimitive
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMixedPolar
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAnnularPiece

/-! Reconstruct the literal polar shape, momentum, and read from a tilted master. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD monopoleS seedMonopole_coefficientsSmooth
  from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarM seedHighPolarB seedHighPolarJ seedHighPolarB₁
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedHighPolarS seedHighPolarD₁ from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private seedMaster_block_contDiffAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCoefficients
open private seedMasterPolarEndomorphism from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMixedPolar
open private seedMasterAnnularPiece_slices_congr seedMasterAnnularPiece_zero_slices
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAnnularPiece

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The reconstructed triangular orbit, anchored at the tilted graph. -/
def seedMasterTiltedOrbit (E : SeedDiamondRawInputs e z τ b) (a s R : ℝ)
    (T : QuotientPoint → Duo) : QuotientPoint → Duo :=
  seedMasterTiltedTriangular s R (fun p => E.fields.k p/p.2^2)
    (fun p => seedMasterP E a p *ᵥ radialSliceDeriv T p)

/-- The original shape from the prescribed master and reconstructed orbit. -/
def seedMasterTiltedOrbitShape (E : SeedDiamondRawInputs e z τ b) (a s R : ℝ)
    (T : QuotientPoint → Duo) (p : QuotientPoint) : Duo :=
  T p + seedHighPolarB E a p *ᵥ seedMasterTiltedOrbit E a s R T p

/-- The original momentum of the reconstructed orbit. -/
def seedMasterTiltedOrbitMomentum (E : SeedDiamondRawInputs e z τ b) (a s R : ℝ)
    (T : QuotientPoint → Duo) (p : QuotientPoint) : Duo :=
  seedHighPolarM E a p *ᵥ seedMasterTiltedOrbit E a s R T p

/-- The original read, using the back-substitution identity. -/
def seedMasterTiltedOrbitRead (E : SeedDiamondRawInputs e z τ b) (a s R : ℝ)
    (T : QuotientPoint → Duo) (p : QuotientPoint) : Duo :=
  let t := seedMasterTiltedOrbit E a s R T
  angularSliceDeriv t p + seedHighPolarS E a p *ᵥ t p -
    (monopoleD E p/2) • (seedMasterP E a p *ᵥ radialSliceDeriv T p) +
    ((seedHighPolarM E a p)⁻¹ * seedHighPolarC₁ E a p) *ᵥ T p

private theorem tiltedOrbit_mulVec_smooth {U : Set QuotientPoint}
    {A : QuotientPoint → Block2} {w : QuotientPoint → Duo}
    (hA : ContDiffOn ℝ ∞ A U) (hw : ContDiffOn ℝ ∞ w U) :
    ContDiffOn ℝ ∞ (fun p => A p *ᵥ w p) U :=
  (seedMasterPolarEndomorphism.contDiff.comp_contDiffOn hA).clm_apply hw

private theorem tiltedOrbit_slices_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set QuotientPoint} (hU : IsOpen U) {f : QuotientPoint → F}
    (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (angularSliceDeriv f) U ∧ ContDiffOn ℝ ∞ (radialSliceDeriv f) U := by
  have hD := hf.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hd (p : QuotientPoint) (hp : p ∈ U) :=
    (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  exact ⟨(hD.clm_apply contDiffOn_const).congr (fun p hp => angularSliceDeriv_eq (hd p hp)),
    (hD.clm_apply contDiffOn_const).congr (fun p hp => radialSliceDeriv_eq (hd p hp))⟩

private theorem tiltedOrbit_block_smooth {U : Set QuotientPoint} (hU : IsOpen U)
    {A : QuotientPoint → Block2}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) U) : ContDiffOn ℝ ∞ A U :=
  fun _p hp => (seedMaster_block_contDiffAt
    (fun i j => (hA i j).contDiffAt (hU.mem_nhds hp))).contDiffWithinAt

private theorem tiltedOrbit_read_coefficients (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    {U : Set QuotientPoint} (hU : IsOpen U) (hSigned : U ⊆ E.U ×ˢ E.S)
    (hPositive : ∀ p ∈ U, 0 < p.2)
    (hM : ContDiffOn ℝ ∞ (seedHighPolarM E a) U)
    (hB : ContDiffOn ℝ ∞ (seedHighPolarB E a) U)
    (hd : ContDiffOn ℝ ∞ (monopoleD E) U)
    (hm : ContDiffOn ℝ ∞ (fun p : QuotientPoint => E.fields.k p/p.2^2) U) :
    ContDiffOn ℝ ∞ (seedHighPolarS E a) U ∧ ContDiffOn ℝ ∞ (seedHighPolarC₁ E a) U := by
  have hF := (tiltedOrbit_slices_smooth hU (E.fields.smooth.2.2.mono hSigned)).2
  have hSlope : ContDiffOn ℝ ∞ (monopoleS E) U :=
    (seedMonopole_coefficientsSmooth E).2.2.mono
      (fun p hp => ⟨(hSigned hp).1,(hSigned hp).2,hPositive p hp⟩)
  have hS : ContDiffOn ℝ ∞ (seedHighPolarS E a) U := by
    apply tiltedOrbit_block_smooth hU
    intro i j
    fin_cases i <;> fin_cases j
    · exact ((hm.neg.mul contDiffOn_const).mul contDiffOn_snd).div_const 2
    · exact (hm.neg.mul hd)
    · exact (contDiffOn_const.mul (contDiffOn_const.add
        (((contDiffOn_const.mul (contDiffOn_snd.pow 2)).mul (hF.pow 2)).div_const 4))).div_const 2
    · exact hSlope.add (((contDiffOn_const.mul contDiffOn_snd).mul hm).div_const 2)
  have hD₁ : ContDiffOn ℝ ∞ (seedHighPolarD₁ E) U := by
    apply tiltedOrbit_block_smooth hU
    intro i j
    fin_cases i <;> fin_cases j
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact (contDiffOn_const.mul hF).div_const 2
  have hJ : ContDiffOn ℝ ∞ (seedHighPolarJ E) U := by
    apply tiltedOrbit_block_smooth hU
    intro i j
    fin_cases i <;> fin_cases j
    · exact contDiffOn_const
    · exact hm
    · exact contDiffOn_const
    · exact contDiffOn_const
  obtain ⟨hBu,hBr⟩ := tiltedOrbit_slices_smooth hU hB
  have hB₁ : ContDiffOn ℝ ∞ (seedHighPolarB₁ E a) U := hBr.add (hB.mul hJ)
  let tr : Block2 ≃L[ℝ] Block2 :=
    (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toContinuousLinearEquiv
  have hG := (tr.contDiff.comp_contDiffOn ((hD₁.mul hB).sub hS)).mul
    (tr.contDiff.comp_contDiffOn hB)
  have hBuT := tr.contDiff.comp_contDiffOn hBu
  exact ⟨hS,((((((hM.mul hD₁).sub hBuT).sub hBuT).add
    (hd.smul (tr.contDiff.comp_contDiffOn hB₁))).sub hG).sub hG)⟩

/-- Recover the orbit equations on an open neighborhood of each tilted graph
point. The literal wave equation for the prescribed master then supplies the
wave part of `seedMasterPolarAt` for the same reconstructed fields. -/
theorem seedMasterTiltedOrbit_local (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (a : ℝ)
    {O : Set QuotientPoint} (hO : IsOpen O) (hPatch : O ⊆ (E.realize hχ hz).patch)
    (hDet : ∀ p ∈ O, IsUnit (seedHighPolarM E a p).det)
    {s R r : ℝ} (hs : 0 < s) (h₀ : (s*(R-r),r) ∈ O)
    {T : QuotientPoint → Duo} (hT : ContDiff ℝ ∞ T) :
    let t := seedMasterTiltedOrbit E a s R T
    let H := seedMasterTiltedOrbitShape E a s R T
    let n := seedMasterTiltedOrbitMomentum E a s R T
    let R₀ := seedMasterTiltedOrbitRead E a s R T
    ∃ V : Set QuotientPoint, IsOpen V ∧ (s*(R-r),r) ∈ V ∧ V ⊆ O ∧
      ContDiffOn ℝ ∞ t V ∧ ContDiffOn ℝ ∞ H V ∧
      ContDiffOn ℝ ∞ n V ∧ ContDiffOn ℝ ∞ R₀ V ∧
      (∀ p ∈ V, radialSliceDeriv t p = seedHighPolarJ E p *ᵥ t p +
        seedMasterP E a p *ᵥ radialSliceDeriv T p) ∧
      (∀ p ∈ V, seedMasterOrbit E a n p = t p ∧ seedMasterTransform E a H n p = T p) ∧
      ∀ p ∈ V,
        ((2 : ℝ) • (radialSliceDeriv (angularSliceDeriv T) p +
          seedMasterPolarConnection E a p *ᵥ radialSliceDeriv T p) =
            radialSliceDeriv (fun q => monopoleD E q • radialSliceDeriv T q) p +
              seedMasterPolarPotential E a p *ᵥ T p) → seedMasterPolarAt E a H n R₀ p := by
  intro t H n R₀
  let M := seedHighPolarM E a
  let B := seedHighPolarB E a
  let P := seedMasterP E a
  let X (p : QuotientPoint) := (M p)⁻¹ * seedHighPolarC₁ E a p
  let m (p : QuotientPoint) := E.fields.k p/p.2^2
  let Q (p : QuotientPoint) := P p *ᵥ radialSliceDeriv T p
  have hSigned : O ⊆ E.U ×ˢ E.S := fun p hp => ⟨(hPatch hp).1,(hPatch hp).2.1⟩
  have hPositive (p : QuotientPoint) (hp : p ∈ O) : 0 < p.2 := (hPatch hp).2.2
  have hd : ContDiffOn ℝ ∞ (monopoleD E) O :=
    (E.fields.smooth.2.1.mono hSigned).div contDiffOn_snd (fun p hp => (hPositive p hp).ne')
  have hm : ContDiffOn ℝ ∞ m O :=
    (E.fields.smooth.1.mono hSigned).div (contDiffOn_snd.pow 2)
      (fun p hp => pow_ne_zero _ (hPositive p hp).ne')
  have hCoefficients (p : QuotientPoint) (hp : p ∈ O) (k : ℕ) :=
    E.seedMaster_momentumColumns_contDiffAt a (hSigned hp) k
  have hInv (p : QuotientPoint) (hp : p ∈ O) (k : ℕ) :=
    E.seedMaster_inverse_contDiffAt a (hSigned hp) (hDet p hp) k
  have hM : ContDiffOn ℝ ∞ M O :=
    contDiffOn_infty.mpr fun k p hp => (hCoefficients p hp k).1.contDiffWithinAt
  have hB : ContDiffOn ℝ ∞ B O :=
    contDiffOn_infty.mpr fun k p hp => (hCoefficients p hp k).2.contDiffWithinAt
  have hP : ContDiffOn ℝ ∞ P O :=
    contDiffOn_infty.mpr fun k p hp => (hInv p hp k).2.1.contDiffWithinAt
  have hMi : ContDiffOn ℝ ∞ (fun p => (M p)⁻¹) O :=
    contDiffOn_infty.mpr fun k p hp => (hInv p hp k).1.contDiffWithinAt
  obtain ⟨hS,hC₁⟩ := tiltedOrbit_read_coefficients E a hO hSigned hPositive hM hB hd hm
  have hX : ContDiffOn ℝ ∞ X O := hMi.mul hC₁
  have hTr := (tiltedOrbit_slices_smooth hO hT.contDiffOn).2
  have hQ : ContDiffOn ℝ ∞ Q O := tiltedOrbit_mulVec_smooth hP hTr
  obtain ⟨V,hV,hV₀,hVO,ht,htr⟩ := seedMasterTiltedTriangular_local hs hO h₀ hm hQ
  have htr' (p : QuotientPoint) (hp : p ∈ V) :
      radialSliceDeriv t p = seedHighPolarJ E p *ᵥ t p + Q p := htr p hp
  have hH : ContDiffOn ℝ ∞ H V := hT.contDiffOn.add (tiltedOrbit_mulVec_smooth (hB.mono hVO) ht)
  have hn : ContDiffOn ℝ ∞ n V := tiltedOrbit_mulVec_smooth (hM.mono hVO) ht
  have htU := (tiltedOrbit_slices_smooth hV ht).1
  have hR₀ : ContDiffOn ℝ ∞ R₀ V :=
    ((htU.add (tiltedOrbit_mulVec_smooth (hS.mono hVO) ht)).sub
      (((hd.mono hVO).div_const 2).smul (hQ.mono hVO))).add
        (tiltedOrbit_mulVec_smooth (hX.mono hVO) hT.contDiffOn)
  have hOrb (p : QuotientPoint) (hp : p ∈ V) : seedMasterOrbit E a n p = t p := by
    change (M p)⁻¹ *ᵥ (M p *ᵥ t p) = t p
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hDet p (hVO hp)), Matrix.one_mulVec]
  have hTrans (p : QuotientPoint) (hp : p ∈ V) : seedMasterTransform E a H n p = T p := by
    change T p + B p *ᵥ t p - B p *ᵥ seedMasterOrbit E a n p = T p
    rw [hOrb p hp,add_sub_cancel_right]
  refine ⟨V,hV,hV₀,hVO,ht,hH,hn,hR₀,htr',fun p hp => ⟨hOrb p hp,hTrans p hp⟩,?_⟩
  intro p hp hWave
  have hVnp : ∀ᶠ q in 𝓝 p, q ∈ V := hV.mem_nhds hp
  have hOrbitGerm : seedMasterOrbit E a n =ᶠ[𝓝 p] t :=
    hVnp.mono hOrb
  have hMasterGerm : seedMasterTransform E a H n =ᶠ[𝓝 p] T :=
    hVnp.mono hTrans
  have hOrbitSlice := seedMasterAnnularPiece_slices_congr hOrbitGerm
  have hMasterSlice := seedMasterAnnularPiece_slices_congr hMasterGerm
  have hu : angularSliceDeriv (seedMasterTransform E a H n) =ᶠ[𝓝 p] angularSliceDeriv T :=
    hMasterGerm.eventuallyEq_nhds.mono fun _ hq => (seedMasterAnnularPiece_slices_congr hq).2
  have hFlux : (fun q => monopoleD E q • radialSliceDeriv (seedMasterTransform E a H n) q) =ᶠ[𝓝 p]
      fun q => monopoleD E q • radialSliceDeriv T q :=
    hMasterGerm.eventuallyEq_nhds.mono fun q hq =>
      congrArg (fun y => monopoleD E q • y) (seedMasterAnnularPiece_slices_congr hq).1
  unfold seedMasterPolarAt
  dsimp only
  refine ⟨((ht.contDiffAt (hV.mem_nhds hp)).of_le (by simp)).congr_of_eventuallyEq hOrbitGerm,
    (hT.contDiffAt.of_le (by simp)).congr_of_eventuallyEq hMasterGerm,?_,?_,?_⟩
  · rw [hOrbitSlice.1,hOrb p hp,hMasterSlice.1]
    exact htr' p hp
  · rw [hOrbitSlice.2,hOrb p hp,hTrans p hp,hMasterSlice.1]
    rfl
  · rw [(seedMasterAnnularPiece_slices_congr hu).1,(seedMasterAnnularPiece_slices_congr hFlux).1,
      hMasterSlice.1,hTrans p hp]
    exact hWave

/-- A zero master germ gives zero shape, momentum, and read germs at the
same tilted graph point. -/
theorem seedMasterTiltedOrbit_zeroGerm (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    {s R r : ℝ} (hs : 0 < s) {T : QuotientPoint → Duo}
    (hT : T =ᶠ[𝓝 (s*(R-r),r)] 0) :
    seedMasterTiltedOrbitShape E a s R T =ᶠ[𝓝 (s*(R-r),r)] 0 ∧
      seedMasterTiltedOrbitMomentum E a s R T =ᶠ[𝓝 (s*(R-r),r)] 0 ∧
      seedMasterTiltedOrbitRead E a s R T =ᶠ[𝓝 (s*(R-r),r)] 0 := by
  let t := seedMasterTiltedOrbit E a s R T
  have hTr : radialSliceDeriv T =ᶠ[𝓝 (s*(R-r),r)] 0 :=
    hT.eventuallyEq_nhds.mono fun p hp =>
      (seedMasterAnnularPiece_slices_congr hp).1.trans (seedMasterAnnularPiece_zero_slices p).1
  have hQ : (fun p => seedMasterP E a p *ᵥ radialSliceDeriv T p) =ᶠ[𝓝 (s*(R-r),r)] 0 :=
    hTr.mono fun p hp => by simp [show radialSliceDeriv T p = 0 from hp]
  have ht : t =ᶠ[𝓝 (s*(R-r),r)] 0 := seedMasterTiltedTriangular_zeroGerm hs hQ
  have htU : angularSliceDeriv t =ᶠ[𝓝 (s*(R-r),r)] 0 :=
    ht.eventuallyEq_nhds.mono fun p hp =>
      (seedMasterAnnularPiece_slices_congr hp).2.trans (seedMasterAnnularPiece_zero_slices p).2
  have h : ∀ᶠ p in 𝓝 (s*(R-r),r),
      seedMasterTiltedOrbitShape E a s R T p = 0 ∧
      seedMasterTiltedOrbitMomentum E a s R T p = 0 ∧
      seedMasterTiltedOrbitRead E a s R T p = 0 := by
    filter_upwards [hT,ht,hTr,htU] with p hT₀ ht₀ hTr₀ htU₀
    change T p = 0 at hT₀
    change t p = 0 at ht₀
    change radialSliceDeriv T p = 0 at hTr₀
    change angularSliceDeriv t p = 0 at htU₀
    simp only [seedMasterTiltedOrbitShape,seedMasterTiltedOrbitMomentum,seedMasterTiltedOrbitRead,
      ← show t = seedMasterTiltedOrbit E a s R T from rfl, hT₀,ht₀,hTr₀,htU₀,
      Matrix.mulVec_zero,smul_zero,add_zero,sub_zero,and_self]
  exact ⟨h.mono fun _ hp => hp.1,h.mono fun _ hp => hp.2.1,h.mono fun _ hp => hp.2.2⟩

end QG.Scalar.Laboratory
