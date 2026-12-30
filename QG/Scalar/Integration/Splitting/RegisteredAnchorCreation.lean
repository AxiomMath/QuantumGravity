import QG.Scalar.Integration.Splitting.RegisteredAnchorRelabel
import QG.Scalar.Fields.Occupation.OccupiedCubicTransfer

/-! Pointwise readout of one marked creation term in the regrouped order. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Removal Fields OccupiedSandwich
open private permModes permModes_preserving from QG.Boson.Removal
open private hardModePermutation hardModePermutation_ae from
  QG.Scalar.Fields.Transfers.MovingHardSpectatorBose
open private anchorTailPerm anchorTailPerm_join anchorCastModes anchorCastModes_preserving
  anchorCastLp anchorCastLp_ae from QG.Scalar.Integration.Splitting.RegisteredAnchorRelabel
open private cubicJoin_preserving cubicProductTerm cubicProductTerm_ae from
  QG.Scalar.Fields.Occupation.OccupiedCubicTransfer

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private def anchorHeadPerm {m : ℕ} (j : Fin (1+m)) : Equiv.Perm (Fin (1+m)) :=
  Equiv.swap ((0 : Fin 1).castAdd m) j

private def anchorCreationSwap {m : ℕ} (j : Fin (1+m)) (p : CubicProduct (1+m)) :
    CubicProduct (1+m) :=
  (p.1, permModes (anchorHeadPerm j) p.2)

private theorem anchorCreationSwap_preserving {m : ℕ} (j : Fin (1+m)) :
    MeasurePreserving (anchorCreationSwap j) (cubicProductMeasure (1+m))
      (cubicProductMeasure (1+m)) :=
  (MeasurePreserving.id (dm 3)).prod (permModes_preserving (anchorHeadPerm j))

private def anchorCreationInput {m : ℕ} (j : Fin (1+m)) (a b : Component)
    (p : CubicProduct (1+m)) : Modes (1+m) :=
  permModes (anchorHeadPerm j) (cubicIncoming j a b (anchorCreationSwap j p))

private theorem anchorCreationInput_qmp {m : ℕ} (j : Fin (1+m)) (a b : Component) :
    QuasiMeasurePreserving (anchorCreationInput j a b) (cubicProductMeasure (1+m))
      (dm (1+m)) :=
  (permModes_preserving (anchorHeadPerm j)).quasiMeasurePreserving.comp
    ((Measure.quasiMeasurePreserving_snd (μ := dm 3)).comp
      ((cubicShear_preserving j a b).quasiMeasurePreserving.comp
        (anchorCreationSwap_preserving j).quasiMeasurePreserving))

private abbrev anchorCreationAssoc (m : ℕ) : 3 + (1+m) = 4+m :=
  (Nat.add_assoc 3 1 m).symm

private def anchorCreationOutput (m : ℕ) (p : CubicProduct (1+m)) : Modes (4+m) :=
  anchorCastModes (anchorCreationAssoc m) (joinEquiv 3 (1+m) p)

private theorem anchorCreationOutput_preserving (m : ℕ) :
    MeasurePreserving (anchorCreationOutput m) (cubicProductMeasure (1+m)) (dm (4+m)) :=
  (anchorCastModes_preserving (anchorCreationAssoc m)).comp (cubicJoin_preserving (1+m))

private def anchorCreationRow {m : ℕ} {K : Modes 3 → ℂ} (hK : MemLp K 2 (dm 3))
    {Λ : ℝ} (hΛ : 0 < Λ) (η : ℝ) (ξ : Fin 3) (j : Fin (1+m)) (a b : Component) :
    Lp ℂ 2 (dm (1+m)) →L[ℂ] Lp ℂ 2 (dm (4+m)) :=
  let e := joinEquiv 3 (1+m)
  let U := Lp.compMeasurePreservingₗᵢ ℂ e.symm ((cubicJoin_preserving (1+m)).symm e)
  let σ := anchorHeadPerm j
  (anchorCastLp (anchorCreationAssoc m)).toContinuousLinearMap.comp
    ((hardModePermutation (anchorTailPerm 3 σ)).toContinuousLinearMap.comp
      ((U.toContinuousLinearMap.comp (cubicProductTerm hK hΛ η ξ j a b)).comp
        (hardModePermutation σ).toContinuousLinearMap))

/-- The original multiplier is retained at the relabelled product point. -/
theorem anchor_creation_read {m : ℕ} {K : Modes 3 → ℂ} (hK : MemLp K 2 (dm 3))
    {Λ : ℝ} (hΛ : 0 < Λ) (η : ℝ) (ξ : Fin 3) (j : Fin (1+m)) (a b : Component)
    (u : Lp ℂ 2 (dm (1+m))) :
    ∀ᵐ p ∂cubicProductMeasure (1+m), anchorCreationRow hK hΛ η ξ j a b u
      (anchorCreationOutput m p) = cubicWeight Λ η ξ j a b (anchorCreationSwap j p) *
        (K p.1 * u (anchorCreationInput j a b p)) := by
  let σ := anchorHeadPerm j
  let τ := anchorTailPerm 3 σ
  let e := joinEquiv 3 (1+m)
  let he := cubicJoin_preserving (1+m)
  let v := hardModePermutation σ u
  let f := cubicProductTerm hK hΛ η ξ j a b v
  let w := Lp.compMeasurePreserving e.symm (he.symm e) f
  let y := hardModePermutation τ w
  have hJoin : ∀ᵐ p ∂cubicProductMeasure (1+m), w (e p) = f p := by
    filter_upwards [he.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f (he.symm e))]
      with p hp
    change w (e p) = f (e.symm (e p)) at hp
    simpa only [e.symm_apply_apply] using hp
  have hInput := ((Measure.quasiMeasurePreserving_snd (μ := dm 3)).comp
      ((cubicShear_preserving j a b).quasiMeasurePreserving.comp
        (anchorCreationSwap_preserving j).quasiMeasurePreserving)).ae
    (hardModePermutation_ae σ u)
  filter_upwards [he.quasiMeasurePreserving.ae (anchorCastLp_ae (anchorCreationAssoc m) y),
    he.quasiMeasurePreserving.ae (hardModePermutation_ae τ w),
    (anchorCreationSwap_preserving j).quasiMeasurePreserving.ae hJoin,
    (anchorCreationSwap_preserving j).quasiMeasurePreserving.ae
      (cubicProductTerm_ae hK hΛ η ξ j a b v), hInput] with p hCast hPerm hUnjoin hTerm hIn
  change anchorCastLp (anchorCreationAssoc m) y (anchorCastModes (anchorCreationAssoc m) (e p)) =
    cubicWeight Λ η ξ j a b (anchorCreationSwap j p) * (K p.1 * u (anchorCreationInput j a b p))
  change y (e p) = w (permModes τ (e p)) at hPerm
  have hOutput : permModes τ (e p) = e (anchorCreationSwap j p) := by
    simpa only [e, joinEquiv_apply, anchorCreationSwap, τ, σ] using
      anchorTailPerm_join (anchorHeadPerm j) p.1 p.2
  change f (anchorCreationSwap j p) = cubicWeight Λ η ξ j a b (anchorCreationSwap j p) *
    (K p.1 * v (cubicIncoming j a b (anchorCreationSwap j p))) at hTerm
  change v (cubicIncoming j a b (anchorCreationSwap j p)) =
    u (anchorCreationInput j a b p) at hIn
  rw [hCast, hPerm, hOutput, hUnjoin, hTerm, hIn]

end QG.Scalar.Integration.RegisteredSplitting
