import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeWickTranslation
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalWickTrace

/-! Translation invariance of the paired trace of the original tapered free Hessian. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (Schedule)
open private space_congr from QG.Boson.WhiteActions
open private hasSum_coordinate_sq from QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormal
open private nativeWeight nativeWeight_bound nativeWeight_measurable from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormalNative
open private physicalWickShear_native_columns_summable from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalWickTrace

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private theorem nativeTraceWeight_translate {s : Schedule} {j : ℕ} (S : Stage s j)
    (x : Space3) (u : screenSpace) :
    normalTraceNativeWeight S (physicalTraceNativeScreenTranslate x u) =
      physicalTraceNativeScreenTranslate x (normalTraceNativeWeight S u) := by
  let W := normalTraceNativeWeight S
  let Q := physicalTraceNativeScreenTranslate x
  have hWeight (v : screenSpace) :
      frameRep (W v) =ᵐ[volume] weightAmp (nativeWeight S) (frameRep v) :=
    normalTrace_weight_rep (nativeWeight_measurable S) (Real.sqrt_nonneg _) (nativeWeight_bound S) v
  apply Subtype.ext
  apply frameRep_ext
  refine (hWeight (Q u)).trans ?_
  refine EventuallyEq.trans ?_ (physicalTrace_nativeScreenTranslate_rep x (W u)).symm
  have h := space_congr x (hWeight u)
  filter_upwards [physicalTrace_nativeScreenTranslate_rep x u, h] with k hk hW
  rw [hW]
  funext a
  change (nativeWeight S k : ℂ) * frameRep (Q u) k a =
    _ * ((nativeWeight S k : ℂ) * frameRep u k a)
  rw [hk]
  simp only [spaceAmp]
  ring

private theorem squareSum_mixed_basis {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e d : HilbertBasis ι ℝ H) (T : H →L[ℝ] H)
    (h : Summable (fun i => ‖T (e i)‖ ^ 2)) :
    HasSum (fun i => ‖T.adjoint (d i)‖ ^ 2) (∑' i, ‖T (e i)‖ ^ 2) := by
  let K : ι × ι → ℝ := fun ij => ⟪d ij.2, T (e ij.1)⟫_ℝ ^ 2
  have hRow (i : ι) : HasSum (fun j => K (i, j)) (‖T (e i)‖ ^ 2) :=
    hasSum_coordinate_sq d (T (e i))
  have hCol (j : ι) : HasSum (fun i => K (i, j)) (‖T.adjoint (d j)‖ ^ 2) := by
    simpa only [K, real_inner_comm (d j), adjoint_inner_right T] using
      hasSum_coordinate_sq e (T.adjoint (d j))
  have hK : Summable K := by
    refine (summable_prod_of_nonneg (f := K) (fun _ => sq_nonneg _)).2
      ⟨fun i => (hRow i).summable, ?_⟩
    simp_rw [fun i => (hRow i).tsum_eq]
    exact h
  have hSwap : HasSum (fun ij : ι × ι => K ij.swap) (∑' ij, K ij) :=
    (Equiv.prodComm ι ι).hasSum_iff.mpr hK.hasSum
  exact (hK.hasSum.prod_fiberwise hRow).tsum_eq ▸ hSwap.prod_fiberwise hCol

private theorem squareSum_basis {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e d : HilbertBasis ι ℝ H) (T : H →L[ℝ] H)
    (h : Summable (fun i => ‖T (e i)‖ ^ 2)) :
    HasSum (fun i => ‖T (d i)‖ ^ 2) (∑' i, ‖T (e i)‖ ^ 2) := by
  have hAdj := squareSum_mixed_basis e e T h
  have hDual := squareSum_mixed_basis e d T.adjoint hAdj.summable
  rw [adjoint_adjoint, hAdj.tsum_eq] at hDual
  exact hDual

/-- The translated and untranslated paired free Wick diagonals have exactly
the same sum, even in different physical white bases. The Fourier taper
commutes with translation and the square-column sum uses Parseval twice. -/
theorem physicalTrace_nativeFreeWick_translate {c : Constants} (A : Shear c)
    {s : Schedule} {j : ℕ} (S : Stage s j) (B B' : WhiteBasis)
    {L : ℝ} (hL : 0 < L) (strength t : ℝ) {f : Amp} (hf : Amplitude f) (x : Space3) :
    let P := signedFreeNativeWickForm A hL strength f
    let P' := signedFreeNativeWickForm A hL strength (spaceAmp x f)
    let U := t • physicalWickShear P
    let U' := t • physicalWickShear P'
    let W := normalTraceNativeWeight S
    let T := (1 / 4 : ℝ) * ∑' a : ℕ × Bool, ‖W (U (normalTraceWhiteBasis B a))‖ ^ 2
    HasSum (normalTracePairDiagonal U (nativeWeight_measurable S) (Real.sqrt_nonneg _)
      (nativeWeight_bound S) B) T ∧
    HasSum (normalTracePairDiagonal U' (nativeWeight_measurable S) (Real.sqrt_nonneg _)
      (nativeWeight_bound S) B') T := by
  intro P P' U U' W T
  refine ⟨physicalWickShear_native_trace S P B t, ?_⟩
  let Q := physicalTraceNativeScreenTranslate x
  let e := normalTraceWhiteBasis B
  let d := normalTraceWhiteBasis B'
  let e' : HilbertBasis (ℕ × Bool) ℝ screenSpace := HilbertBasis.ofRepr (Q.symm.trans e.repr)
  have hBasis (a : ℕ × Bool) : e' a = Q (e a) := rfl
  have hNorm (a : ℕ × Bool) : ‖W (U' (e' a))‖ ^ 2 = ‖W (U (e a))‖ ^ 2 := by
    rw [hBasis]
    change ‖W ((t • physicalWickShear P') (physicalTraceNativeScreenTranslate x (e a)))‖ ^ 2 = _
    rw [physicalTrace_nativeWickShear_translate A hL strength t hf x, nativeTraceWeight_translate,
      (physicalTraceNativeScreenTranslate x).norm_map]
  have h := physicalWickShear_native_columns_summable S P B t
  have hSum : HasSum (fun a => ‖W (U' (e' a))‖ ^ 2) (∑' a, ‖W (U (e a))‖ ^ 2) :=
    h.hasSum.congr_fun hNorm
  have hChange := squareSum_basis e' d (W.comp U') hSum.summable
  have hEqual : (∑' a, ‖W (U' (d a))‖ ^ 2) = ∑' a, ‖W (U (e a))‖ ^ 2 :=
    hChange.tsum_eq.trans hSum.tsum_eq
  have hTrace := physicalWickShear_native_trace S P' B' t
  change HasSum (normalTracePairDiagonal U' (nativeWeight_measurable S) (Real.sqrt_nonneg _)
    (nativeWeight_bound S) B') ((1 / 4 : ℝ) * ∑' a, ‖W (U' (d a))‖ ^ 2) at hTrace
  rw [hEqual] at hTrace
  exact hTrace

end QG.Scalar.Fields
