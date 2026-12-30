import QG.Scalar.Integration.SlowRows.RegisteredShellFineTrial

/-! The registered second trial budget bounds the row graph and form errors. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral Canonical Canonical.RadialDelay Scattering
open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_operator)
open private registeredShellCoarseEdge_pos from QG.Scalar.Integration.SlowRows.RegisteredShellFineTrial
open private coarseFreeEnergy_selfAdjoint from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

set_option autoImplicit false

/-- The raw second row energy differs from the compressed physical graph
by the registered Gram budget, both as a vector and in its real form. -/
theorem newton_row_gram {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    {d : Design c M} {V : CellReserve.Data x M ϑ} {scale price : ℝ} {C : ℕ → Op x.H}
    {A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower}
    {S : TrialShellBounds x.F.energy C scale price}
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := d) (V := V) A S)
    (i : ℕ) (u : (T.rows.block (some i)).E) :
    let b := QG.Scalar.Integration.registeredShellCoarseEdge c V.blocks i
    ∃ y w, Graph ((T.rowJoint (some i)).mult fun p => (p.1 : ℂ)) u y ∧
      Graph S.operator u.val w ∧
      ‖y.val - T.rows.row i w‖ ≤ Real.exp (-b) * ‖u‖ ∧
      |(⟪u, y⟫_ℂ).re - (⟪u.val, w⟫_ℂ).re| ≤ Real.exp (-b) * ‖u‖ ^ 2 := by
  intro b
  let U := T.rows.row i
  let E := coarseFreeEnergy x b
  let K := S.compression (32 * b)
  let G := (T.secondCoefficient i : ℂ) • secondTrialGram U E K
  let edge := QG.Scalar.Integration.registeredShellCoarseEdge c V.blocks
  have edge_pos := registeredShellCoarseEdge_pos c V.blocks
  let L := shellSecondTrialRow x S T.rows edge edge_pos T.secondCoefficient (some i)
  have hL := shellSecondTrialRow_selfAdjoint x S T.rows edge edge_pos T.secondCoefficient (some i)
  let B := boundedSpectrum L hL
  let y := L u
  have hY : Graph B.operator u y := by
    rw [show B.operator = everywhere L from boundedSpectrum_operator L hL, everywhereGraph]
  have hMarginal := transportMarginal (A := T.rowJoint (some i)) (D := B)
    (U := LinearIsometryEquiv.refl ℂ (T.rows.block (some i)).E) measurable_fst
    (fun s hs v => DFunLike.congr_fun (T.secondEnergy (some i) s hs) v)
  have hy : Graph ((T.rowJoint (some i)).mult fun p => (p.1 : ℂ)) u y :=
    (marginalGraph (T.rowJoint (some i)) measurable_fst freqMeas u y).mp
      ((transportGraph hMarginal freqMeas u y).mpr hY)
  have hfix : U u.val = u.val := by
    obtain ⟨v, hv⟩ := u.property
    change U v = u.val at hv
    rw [← hv]
    exact DFunLike.congr_fun (T.rows.rowProjection i).isIdempotentElem.eq v
  have hcut : x.F.energy.P (Set.Iio (2 * b)) u.val = u.val := by
    have h := DFunLike.congr_fun (T.energySupport i) u.val
    change x.F.energy.P (Set.Iio (2 * b)) (U u.val) = U u.val at h
    simpa only [hfix] using h
  obtain ⟨hE, hK⟩ := shellSecondTrialColumns x S (edge_pos i) u.val hcut
  let w := (E + K) u.val
  have hw : Graph S.operator u.val w := by
    refine ⟨hE.choose, ?_⟩
    change x.F.energy.operator ⟨u.val, hE.choose⟩ + S.interaction ⟨u.val, hE.choose⟩ =
      E u.val + K u.val
    rw [hE.choose_spec, ← hK]
  have hyval : y.val = secondTrialBlock U E K (T.secondCoefficient i) u.val :=
    secondTrialRowOperator_apply T.rows (some i) E K
      (coarseFreeEnergy_selfAdjoint x (edge_pos i)) (S.compression_selfAdjoint (32 * b))
      (T.secondCoefficient i) u
  have hyerr : y.val - U w = G u.val := by
    rw [hyval]
    change U ((E + K) (U u.val)) + G u.val - U w = G u.val
    rw [hfix]
    exact add_sub_cancel_left _ _
  have hvec : ‖y.val - U w‖ ≤ Real.exp (-b) * ‖u‖ := by
    rw [hyerr]
    exact G.le_of_opNorm_le (T.secondBudget i).2 u.val
  refine ⟨y, w, hy, hw, hvec, ?_⟩
  have hInner : ⟪u.val, U w⟫_ℂ = ⟪u.val, w⟫_ℂ := by
    have hU : U.adjoint = U := (T.rows.rowProjection i).isSelfAdjoint.adjoint_eq
    simpa only [hU, hfix] using U.adjoint_inner_right u.val w
  change |(⟪u.val, y.val⟫_ℂ).re - (⟪u.val, w⟫_ℂ).re| ≤ _
  rw [← hInner, ← Complex.sub_re, ← inner_sub_right]
  calc
    _ ≤ ‖⟪u.val, y.val - U w⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖u‖ * ‖y.val - U w‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (Real.exp (-b) * ‖u‖) := mul_le_mul_of_nonneg_left hvec (norm_nonneg _)
    _ = _ := by ring

end QG.Scalar.Fields
