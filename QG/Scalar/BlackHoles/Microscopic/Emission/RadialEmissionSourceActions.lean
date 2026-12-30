import QG.Scalar.BlackHoles.Microscopic.Emission.RadialEmissionParity
import QG.Scalar.BlackHoles.Microscopic.Emission.RadialBankActions

/-! The full physical Cartesian source, with both scalar parities,
intertwines its actual symmetries with the fixed-radial vacancy bank. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BindingRanges
open QG.Scalar.Binding QG.Scalar.Microscopic.RadialInsertion
open scoped Classical

namespace QG.Scalar.Microscopic.RadialEmissionBank

open EmissionBanks (Key radius)
open BindingPhysicalSource (SourceAtRadius)
open private frameFamily count cone slot from QG.Scalar.BlackHoles.Microscopic.Emission.RadialEmissionBank
open private sourcePiece pieceCoefficients piece piece_sign extendLp
  from QG.Scalar.BlackHoles.Microscopic.Emission.RadialEmissionParity
open private BindingBankSourcePiece.Inputs.coefficients_cut
  BindingBankSourcePiece.Inputs.coefficients_rotation from QG.Scalar.BlackHoles.Binding.Vacancies.BindingBankSourcePiece

variable {c : Constants} (x : Realized c) (i : Key) (d : ℕ)
variable (Q : SourceAtRadius (x := x) (radius i))

private theorem momentumCut_zero {U : Set Space3} (hU : MeasurableSet U) :
    vacancyMomentumFrameCut (r := radius i) hU 0 = 0 := by
  apply Lp.ext
  filter_upwards [vacancyMomentumFrameCut_ae (r := radius i) hU 0,
    Lp.coeFn_zero ℂ 2 (vacancyMomentumFrameReference (radius i))]
    with k hk h0
  rw [hk, h0]
  by_cases h : k.1 ∈ U <;> simp only [indicator_apply, mem_preimage, h, ite_true, ite_false, h0, Pi.zero_apply]

private theorem piece_coefficients_cut (even : Bool) {U : Set Space3} (hU : MeasurableSet U)
    (v : (Q.parity even).space) (j : ℕ) :
    pieceCoefficients x i d Q even ⟨RowMomentum.cut x U v.val, (Q.parity even).momentum U hU v.property⟩ j =
      vacancyMomentumFrameCut hU (pieceCoefficients x i d Q even v j) := by
  let P := sourcePiece x i d Q even
  let e := BindingSourceBasis.slot
  let w : (Q.parity even).space := ⟨RowMomentum.cut x U v.val, (Q.parity even).momentum U hU v.property⟩
  change Function.extend e (P.coefficients w) 0 j =
    vacancyMomentumFrameCut hU (Function.extend e (P.coefficients v) 0 j)
  by_cases hj : j ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hj
    simp only [e.injective.extend_apply]
    exact BindingBankSourcePiece.Inputs.coefficients_cut P hU v k
  · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj]
    exact (momentumCut_zero i hU).symm

private theorem piece_coefficients_rotate (even : Bool) (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (v : (Q.parity even).space) (j : ℕ) :
    pieceCoefficients x i d Q even ⟨x.F.boost A v.val, (Q.parity even).rotation A hA v.property⟩ j =
      vacancyMomentumFrameCoefficientRotation (vacancyLorentzRotation A hA)
        (pieceCoefficients x i d Q even v j) := by
  let P := sourcePiece x i d Q even
  let e := BindingSourceBasis.slot
  let w : (Q.parity even).space := ⟨x.F.boost A v.val, (Q.parity even).rotation A hA v.property⟩
  change Function.extend e (P.coefficients w) 0 j =
    vacancyMomentumFrameCoefficientRotation (vacancyLorentzRotation A hA)
      (Function.extend e (P.coefficients v) 0 j)
  by_cases hj : j ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hj
    simp only [e.injective.extend_apply]
    exact BindingBankSourcePiece.Inputs.coefficients_rotation P A hA v k
  · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj, Pi.zero_apply, map_zero]

private theorem piece_momentum (even : Bool) {U : Set Space3} (hU : MeasurableSet U)
    (v : (Q.parity even).space) :
    RowMomentum.cut x U (piece x i d Q even v) =
      piece x i d Q even ⟨RowMomentum.cut x U v.val, (Q.parity even).momentum U hU v.property⟩ :=
  insertRealFrameSum_momentum (frameFamily even) c (radius i) (emissionPrice i.1 i.2)
    (count even) (cone i) x (slot i d even) (sourcePiece x i d Q even).sourceMate
    (pieceCoefficients x i d Q even) hU
    (fun w => ⟨RowMomentum.cut x U w.val, (Q.parity even).momentum U hU w.property⟩)
    (fun w => ⟨RowMomentum.cut x ((fun q : Space3 => -q) ⁻¹' U) w.val,
      (Q.parity even).momentum _ (measurable_neg hU) w.property⟩)
    (BindingSourceMate.restrict_momentumCut x (Q.parity even).space (Q.parity even).mate
      hU ((Q.parity even).momentum U hU))
    (piece_coefficients_cut x i d Q even hU)
    (piece_coefficients_cut x i d Q even (measurable_neg hU)) v

private theorem piece_rotation (even : Bool) (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (v : (Q.parity even).space) :
    x.F.boost A (piece x i d Q even v) =
      piece x i d Q even ⟨x.F.boost A v.val, (Q.parity even).rotation A hA v.property⟩ :=
  insertRealFrameSum_rotation (frameFamily even) c (radius i) (emissionPrice i.1 i.2)
    (count even) (cone i) x (slot i d even) (sourcePiece x i d Q even).sourceMate
    (pieceCoefficients x i d Q even) A hA
    (fun w => ⟨x.F.boost A w.val, (Q.parity even).rotation A hA w.property⟩)
    (BindingSourceMate.restrict_rotation x (Q.parity even).space (Q.parity even).mate A hA
      ((Q.parity even).rotation A hA))
    (piece_coefficients_rotate x i d Q even A hA) v

private theorem embedSource_intertwines (A : x.H.E →+ x.H.E)
    (hQ : MapsTo A (Q.space : Set x.H.E) Q.space)
    (hPart : ∀ even, MapsTo A ((Q.parity even).space : Set x.H.E) (Q.parity even).space)
    (hProj : ∀ even, Function.Commute (RowSign.parity x.θ.boundary.symmetry even) A)
    (hCopy : ∀ even (v : (Q.parity even).space),
      A (piece x i d Q even v) = piece x i d Q even ⟨A v.val, hPart even v.property⟩)
    (v : Q.space) : A (embedSource x i d Q v) = embedSource x i d Q ⟨A v.val, hQ v.property⟩ :=
  BindingParityInsert.assemble_intertwines x.θ.boundary.symmetry Q.space Q.sign
    (piece x i d Q) (piece_sign x i d Q) A
    (fun y => ⟨A y.val, hQ y.property⟩)
    (fun even y => ⟨A y.val, hPart even y.property⟩)
    (fun even y => Subtype.ext (hProj even y.val))
    hCopy v

theorem embedSource_momentum {U : Set Space3} (hU : MeasurableSet U) (v : Q.space) :
    RowMomentum.cut x U (embedSource x i d Q v) =
      embedSource x i d Q ⟨RowMomentum.cut x U v.val, Q.momentum U hU v.property⟩ :=
  embedSource_intertwines x i d Q (RowMomentum.cut x U).toLinearMap.toAddMonoidHom (Q.momentum U hU)
    (fun even => (Q.parity even).momentum U hU)
    (fun even => BindingPhysicalSource.commute_apply
      (RowSign.parity_commutes _ even (RowSign.momentum_sign x hU)).symm)
    (fun even => piece_momentum x i d Q even hU) v

theorem embedSource_rotation (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (v : Q.space) :
    x.F.boost A (embedSource x i d Q v) =
      embedSource x i d Q ⟨x.F.boost A v.val, Q.rotation A hA v.property⟩ :=
  embedSource_intertwines x i d Q (x.F.boost A).toLinearEquiv.toLinearMap.toAddMonoidHom
    (Q.rotation A hA) (fun even => (Q.parity even).rotation A hA)
    (fun even => BindingPhysicalSource.commute_apply
      (RowSign.parity_commutes _ even (RowSign.rotation_sign x A hA)).symm)
    (fun even => piece_rotation x i d Q even A hA) v

theorem embedSource_mate (v : Q.space) :
    x.θ.boundary.symmetry.mate (embedSource x i d Q v) =
      embedSource x i d Q ⟨x.θ.boundary.symmetry.mate v.val, Q.mate v.property⟩ :=
  embedSource_intertwines x i d Q (RowMate.mateOp x.θ.boundary.symmetry).toLinearMap.toAddMonoidHom
    Q.mate (fun even => (Q.parity even).mate) (fun even => (RowSign.mate_parity x even).symm)
    (fun even u => embedding_mate x i d even _ _
      (BindingSourceMate.restrict_involutive x _ (Q.parity even).mate) u) v

theorem embedSource_sign (v : Q.space) :
    x.θ.boundary.symmetry.sign (embedSource x i d Q v) =
      embedSource x i d Q ⟨x.θ.boundary.symmetry.sign v.val, Q.sign v.property⟩ := by
  refine embedSource_intertwines x i d Q x.θ.boundary.symmetry.sign.toLinearEquiv.toLinearMap.toAddMonoidHom
    Q.sign (fun even => (Q.parity even).sign)
    (fun even => BindingPhysicalSource.commute_apply
      (RowSign.parity_commutes _ even (Commute.refl (unitaryOp x.θ.boundary.symmetry.sign))).symm)
    (fun even u => ?_) v
  have he : (⟨x.θ.boundary.symmetry.sign u.val, (Q.parity even).sign u.property⟩ :
      (Q.parity even).space) = RowSign.eigenvalue even • u :=
    Subtype.ext (BindingParityInsert.piece_eigen _ _ u)
  change x.θ.boundary.symmetry.sign (piece x i d Q even u) =
    piece x i d Q even ⟨x.θ.boundary.symmetry.sign u.val, (Q.parity even).sign u.property⟩
  rw [he, map_smul, piece_sign]

end QG.Scalar.Microscopic.RadialEmissionBank
