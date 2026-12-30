import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipoleMoments
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCoefficientsTemporal
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

/-! The dipole row brackets in the actual signed master coefficients. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleD monopoleG monopoleS from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarB seedHighPolarB₁ seedHighPolarJ seedHighPolarM seedHighPolarW
  seedHighPolarX seedHighPolarY from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private polarColumns polarEntries from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedHighPolarS seedHighPolarD₁ from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private seedHighPolarBu seedHighPolarBu_hasDerivAt from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarMixedGauge
open private seedHighPolarK seedHighPolarN seedHighPolarE seedHighPolarF₀
  from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarReducedGauge
open private seedMaster_orbitSliceR seedMaster_orbitSliceU from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial
open private seedMaster_dipolePivot_radial from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipoleMoments
open private seedMasterReduced_radial_congr from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private def dipolePotentialBracket (B U : Block2) : ℝ := B 1 0 * U 1 1 - B 1 1 * U 1 0

private def dipolePotentialC (E : SeedDiamondRawInputs e z τ b) (p : QuotientPoint) : ℝ :=
  p.2^2 * radialSliceDeriv E.fields.φ p

private def dipolePotentialU₁ (E : SeedDiamondRawInputs e z τ b) (p : QuotientPoint) : Block2 :=
  seedHighPolarBu E 2 p - seedHighPolarB E 2 p * seedHighPolarS E 2 p

private def dipolePotentialTau (E : SeedDiamondRawInputs e z τ b) (p : QuotientPoint) : ℝ :=
  c.gamma * monopoleG E p * radialSliceDeriv E.fields.φ p / 2 - monopoleS E p

private theorem dipolePotential_shapes (E : SeedDiamondRawInputs e z τ b) (p : QuotientPoint) :
    let C := dipolePotentialC E p
    let g := monopoleG E p
    let w := seedMasterDipolePivot E p
    seedHighPolarB E 2 p = !![0,0;C,g] ∧
      seedHighPolarM E 2 p = !![C^2,C*g+w;C*g-w,g^2] := by
  intro C g w
  have hX : seedHighPolarX E 2 p = 0 := by simp [seedHighPolarX,polarA]
  have hY : seedHighPolarY E 2 p = C := by simp [seedHighPolarY,C,dipolePotentialC]; ring
  constructor
  · rw [seedHighPolarB,hX,hY]
    rfl
  · rw [seedHighPolarM,hX,hY]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [polarEntries,C,w,g,dipolePotentialC,seedMasterDipolePivot]
    ring

private theorem dipolePotential_backgroundSmooth (E : SeedDiamondRawInputs e z τ b) :
    let Ω := E.U ×ˢ E.S
    ContDiffOn ℝ ∞ (radialSliceDeriv E.fields.φ) Ω ∧
      ContDiffOn ℝ ∞ (dipolePotentialC E) Ω ∧ ContDiffOn ℝ ∞ (monopoleG E) Ω ∧
      ContDiffOn ℝ ∞ (seedMasterDipolePivot E) Ω ∧ ContDiffOn ℝ ∞ (dipolePotentialTau E) Ω := by
  intro Ω
  have hOpen : IsOpen Ω := E.open_u.prod E.open_s
  obtain ⟨hφu,hF⟩ := seedUpper_sliceSmooth hOpen E.fields.smooth.2.2
  have hC : ContDiffOn ℝ ∞ (dipolePotentialC E) Ω := (contDiffOn_snd.pow 2).mul hF
  have hg : ContDiffOn ℝ ∞ (monopoleG E) Ω := contDiffOn_snd.mul hφu
  have hW : ContDiffOn ℝ ∞ (seedHighPolarW E 2) Ω := by
    unfold seedHighPolarW
    exact (contDiffOn_const.mul (((contDiffOn_const.mul contDiffOn_snd).mul E.fields.smooth.1).sub
      (contDiffOn_const.mul E.fields.smooth.2.1))).add
      (((contDiffOn_const.mul E.fields.smooth.2.1).mul (contDiffOn_snd.pow 2)).mul (hF.pow 2))
  have hw : ContDiffOn ℝ ∞ (seedMasterDipolePivot E) Ω := hW.sub (hC.mul hg)
  have hs : ContDiffOn ℝ ∞ (monopoleS E) Ω :=
    (seedUpper_sliceSmooth hOpen E.fields.smooth.1).1.div E.fields.smooth.1
      (fun p hp => (E.fields.k_pos p hp).ne')
  exact ⟨hF,hC,hg,hw,((contDiffOn_const.mul hg).mul hF |>.div_const 2).sub hs⟩

private theorem dipolePotential_bracketDeriv {B U : ℝ → Block2} {Br Ur : Block2} {r : ℝ}
    (hB : HasDerivAt B Br r) (hU : HasDerivAt U Ur r) :
    HasDerivAt (fun s => dipolePotentialBracket (B s) (U s))
      (dipolePotentialBracket Br (U r) + dipolePotentialBracket (B r) Ur) r := by
  have hB' := hasDerivAt_pi.mp hB 1
  have hU' := hasDerivAt_pi.mp hU 1
  apply (((hasDerivAt_pi.mp hB' 0).mul (hasDerivAt_pi.mp hU' 1)).sub
    ((hasDerivAt_pi.mp hB' 1).mul (hasDerivAt_pi.mp hU' 0))).congr_deriv
  unfold dipolePotentialBracket
  ring

private theorem dipolePotential_radialBracket (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {p : QuotientPoint}
    (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2) :
    dipolePotentialBracket (seedHighPolarB E 2 p) (seedHighPolarB₁ E 2 p) =
      radialSliceDeriv (seedMasterDipolePivot E) p := by
  let B := seedHighPolarB E 2
  let C := dipolePotentialC E
  let g := monopoleG E
  let m := E.fields.k p/p.2^2
  have hBr := (E.highPolar_columns_derivative 2 hp).differentiableAt.hasDerivAt
  change HasDerivAt (fun r => B (p.1,r)) (radialSliceDeriv B p) p.2 at hBr
  obtain ⟨hC,hg,hw⟩ := seedMaster_dipolePivot_radial E hχ hz ⟨hp.1,hp.2,hr⟩
  have hBr₀ : radialSliceDeriv B p 1 0 = radialSliceDeriv C p :=
    ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hBr 1) 0).congr_of_eventuallyEq
      (Eventually.of_forall fun r =>
        (congrArg (fun Q : Block2 => Q 1 0) (dipolePotential_shapes E (p.1,r)).1).symm)).unique hC
  have hBr₁ : radialSliceDeriv B p 1 1 = radialSliceDeriv g p :=
    ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hBr 1) 1).congr_of_eventuallyEq
      (Eventually.of_forall fun r =>
        (congrArg (fun Q : Block2 => Q 1 1) (dipolePotential_shapes E (p.1,r)).1).symm)).unique hg
  have hwd : radialSliceDeriv (seedMasterDipolePivot E) p =
      C p * radialSliceDeriv g p - radialSliceDeriv C p * g p + m*(C p)^2 := hw.deriv
  rw [hwd,seedHighPolarB₁,(dipolePotential_shapes E p).1]
  change dipolePotentialBracket !![0,0;C p,g p]
    (radialSliceDeriv B p + !![0,0;C p,g p] * seedHighPolarJ E p) = _
  simp [dipolePotentialBracket,seedHighPolarJ,← hBr₀,← hBr₁,m]
  ring

private theorem dipolePotential_temporalBracket (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {p : QuotientPoint}
    (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2) :
    let B := seedHighPolarB E 2
    let w := seedMasterDipolePivot E
    let D := monopoleD E
    dipolePotentialBracket (B p) (dipolePotentialU₁ E p) =
      D p * radialSliceDeriv w p - angularSliceDeriv w p - dipolePotentialTau E p * w p := by
  intro B w D
  let C := dipolePotentialC E
  let g := monopoleG E
  let Bu := seedHighPolarBu E 2 p
  let B₁ := seedHighPolarB₁ E 2 p
  let M := seedHighPolarM E 2
  let S := seedHighPolarS E 2 p
  let D₁ := seedHighPolarD₁ E p
  obtain ⟨_,hC,hg,hw,_⟩ := dipolePotential_backgroundSmooth E
  have hNear := (E.open_u.prod E.open_s).mem_nhds hp
  have hCu := seedMaster_orbitSliceU ((hC.contDiffAt hNear).differentiableAt (by simp))
  have hgu := seedMaster_orbitSliceU ((hg.contDiffAt hNear).differentiableAt (by simp))
  have hwu := seedMaster_orbitSliceU ((hw.contDiffAt hNear).differentiableAt (by simp))
  have ⟨hMs,hBs⟩ := E.seedMaster_momentumColumns_contDiffAt 2 hp 1
  have hBu := seedMaster_orbitSliceU hBs.differentiableAt_one
  have hMu := seedMaster_orbitSliceU hMs.differentiableAt_one
  change HasDerivAt (fun u => B (u,p.2)) Bu p.1 at hBu
  change HasDerivAt (fun u => M (u,p.2)) (angularSliceDeriv M p) p.1 at hMu
  have hBu₀ : Bu 1 0 = angularSliceDeriv C p :=
    ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hBu 1) 0).congr_of_eventuallyEq
      (Eventually.of_forall fun u =>
        (congrArg (fun Q : Block2 => Q 1 0) (dipolePotential_shapes E (u,p.2)).1).symm)).unique hCu
  have hBu₁ : Bu 1 1 = angularSliceDeriv g p :=
    ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hBu 1) 1).congr_of_eventuallyEq
      (Eventually.of_forall fun u =>
        (congrArg (fun Q : Block2 => Q 1 1) (dipolePotential_shapes E (u,p.2)).1).symm)).unique hgu
  have hMu₀₁ : angularSliceDeriv M p 0 1 =
      angularSliceDeriv C p * g p + C p * angularSliceDeriv g p + angularSliceDeriv w p :=
    ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hMu 0) 1).congr_of_eventuallyEq
      (Eventually.of_forall fun u =>
        (congrArg (fun Q : Block2 => Q 0 1) (dipolePotential_shapes E (u,p.2)).2).symm)).unique
        ((hCu.mul hgu).add hwu)
  have hEq := E.seedMaster_temporal_matrix hχ hz hp hr 2
  change (M p*D₁-(Buᵀ+Buᵀ)+(D p/2) • (B₁ᵀ+B₁ᵀ))*B p + angularSliceDeriv M p -
    M p*S-(D p/2) • ((B p)ᵀ*B₁+(B p)ᵀ*B₁) = (D₁*B p-S)ᵀ*(M p)ᵀ at hEq
  have hEntry := congrArg (fun Q : Block2 => Q 0 1) hEq
  have hWr := dipolePotential_radialBracket E hχ hz hp hr
  change dipolePotentialBracket (B p) B₁ = radialSliceDeriv w p at hWr
  rw [← hWr]
  change dipolePotentialBracket (B p) (Bu-B p*S) = _
  have hB : B p = !![0,0;C p,g p] := (dipolePotential_shapes E p).1
  have hM : M p = !![C p^2,C p*g p+w p;C p*g p-w p,g p^2] := (dipolePotential_shapes E p).2
  rw [hB,hM] at hEntry
  rw [hB]
  simp [dipolePotentialBracket,Matrix.mul_apply,Fin.sum_univ_two] at hEntry ⊢
  rw [hMu₀₁,← hBu₀,← hBu₁] at hEntry
  dsimp only [D₁,S,dipolePotentialTau] at hEntry ⊢
  simp [seedHighPolarD₁,seedHighPolarS,smul_eq_mul] at hEntry ⊢
  change _ = _ - (c.gamma * g p * radialSliceDeriv E.fields.φ p / 2 - monopoleS E p) * w p
  linarith only [hEntry]

end QG.Scalar.Laboratory
