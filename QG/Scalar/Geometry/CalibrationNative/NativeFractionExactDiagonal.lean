import QG.Scalar.Geometry.CalibrationNative.NativeFractionSurvivorIntegral
import QG.Scalar.Geometry.CalibrationNative.NativeProbeJetPrice

/-! The exact coherent diagonal in the original active-dyad translation variable. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry.NativeFractionExactDiagonal

open ScalarModel BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Fields NativePairCoherent NativeCountPair NativeTranslatedPairFit
open NativeFractionPairOperator NativeFractionSurvivorJets
open private expVec_eq from QG.Scalar.Geometry.CalibrationNative.NativeAntiWickOperator

set_option maxHeartbeats 1600000

variable {H : Hilbert} {hbar : ℝ}

/-- A coherent vector may carry its physical Weyl scalar. It passes
through both the divided removal and the surviving number cap. -/
theorem physical_leg (F : Fock H hbar) (hh : 0 < hbar) {cap r₀ : ℝ}
    {ι : Type*} {probe : ι → Amp} (hp : ∀ i, Amplitude (probe i))
    {A : RegularCutPairAnalysis H ι}
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors F) (F.number.P (Iic cap)) r₀ probe A)
    {w : Amp} (hw : Amplitude w) (i k : ι) :
    let S := NativeAntiWickOperator.sectors F
    let v := F.D w F.o
    let P := F.number.P (Iic (cap - 2))
    ∀ᵐ a : Space3 ∂volume,
      spatialTranslation S hbar a (A i k v a) =
        ((pairAmp (probe i) (DS.translate a w) * pairAmp (probe k) (DS.translate a w)) /
          ((r₀ : ℂ)^2)) • P (spatialTranslation S hbar a v) := by
  let S := NativeAntiWickOperator.sectors F
  let e := Complex.exp (-pairAmp w w / 2 - pairAmp w 0)
  have hV : F.D w F.o = e • S.expVec w := by
    rw [Fock.o, F.ordinary w 0 hw zero_amplitude, add_zero, expVec_eq F hw]
  have hCut : CountPairRealizes S (countCap S hbar cap) r₀ probe A := by
    simpa only [S, physical_countCap F] using hA
  have hLeg := countPair_translated_coherent S hbar hp hCut hh i k hw
  dsimp only
  rw [hV, map_smul (A i k)]
  filter_upwards [hLeg, Lp.coeFn_smul e (A i k (S.expVec w))] with a ha he
  rw [he, Pi.smul_apply, map_smul, ha]
  change e • _ = _ • F.number.P (Iic (cap - 2))
    (spatialTranslation S hbar a (e • S.expVec w))
  simp only [S, map_smul, spatialTranslation_exp S hbar hh a hw, ← physical_countCap F, smul_comm e]

/-- The weighted translated diagonal uses the physical smooth coherent
column with the sharp post-removal cap and the active-dyad measure. -/
theorem normalized_diagonal (F : Fock H hbar) (hh : 0 < hbar)
    {s : Schedule} {j : ℕ} (D : Stage s j) {L r₀ cap : ℝ} (hL : 0 < L) (hr : 0 < r₀)
    (M : Op H) {A : RegularCutPairAnalysis H (Fin D.count)}
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors F) (F.number.P (Iic cap)) r₀
      (fun i => dilate L (D.probe i)) A) {z : Amp} (hz : Amplitude z) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar
    let u := F.D (r₀ • dilate L z) F.o
    let P := F.number.P (Iic (cap - 2))
    (ev u ((L ^ 3)⁻¹ • fractionPairOperator M U (spatialTranslation_cont S hbar) A)).re =
      ∫ y : Space3, probePower D.probe (DS.translate y z) ^ 2 *
        (ev (P (U (L • y) u)) M).re := by
  let S := NativeAntiWickOperator.sectors F
  let U := spatialTranslation S hbar
  let T := transportSpatial U (spatialTranslation_cont S hbar)
  let w : Amp := r₀ • dilate L z
  let u := F.D w F.o
  let P := F.number.P (Iic (cap - 2))
  let G (i k : Fin D.count) (a : Space3) : ℂ := ⟪U a (A i k u a), M (U a (A i k u a))⟫_ℂ
  let c (i k : Fin D.count) (a : Space3) : ℂ :=
    (pairAmp (dilate L (D.probe i)) (DS.translate a w) *
      pairAmp (dilate L (D.probe k)) (DS.translate a w)) / ((r₀ : ℂ)^2)
  let g (i k : Fin D.count) (a : Space3) : ℝ := ‖c i k a‖ ^ 2 * (ev (P (U a u)) M).re
  have hp (i : Fin D.count) : Amplitude (dilate L (D.probe i)) := dilate_valid hL (D.probes i).1.1
  have hw : Amplitude w := amplitude_smul (r₀ : ℂ) (dilate_valid hL hz)
  have hG (i k : Fin D.count) : Integrable (G i k) := by
    let v := T (A i k u)
    refine (L2.integrable_inner (𝕜 := ℂ) v (M.compLpL 2 volume v)).congr ?_
    filter_upwards [transportSpatial_ae U (spatialTranslation_cont S hbar) (A i k u),
      M.coeFn_compLpL (p := 2) (μ := volume) v] with a ha hv
    change v a = U a (A i k u a) at ha
    change ⟪v a, M.compLpL 2 volume v a⟫_ℂ = G i k a
    rw [hv, ha]
  have hEq (i k : Fin D.count) : (fun a => (G i k a).re) =ᵐ[volume] g i k := by
    filter_upwards [physical_leg F hh hp hA hw i k] with a ha
    change U a (A i k u a) = c i k a • P (U a u) at ha
    change (⟪U a (A i k u a), M (U a (A i k u a))⟫_ℂ).re = g i k a
    rw [ha, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
      ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, Complex.re_ofReal_mul]
    rfl
  have hg (i k : Fin D.count) : Integrable (g i k) := (hG i k).re.congr (hEq i k)
  have hReal (i k : Fin D.count) : (∫ a, G i k a).re = ∫ a, g i k a := by
    exact (Complex.reCLM.integral_comp_comm (hG i k)).symm.trans
      (integral_congr_ae (hEq i k))
  have hWeight (y : Space3) : (∑ i, ∑ k, ‖c i k (L • y)‖ ^ 2) =
      probePower D.probe (DS.translate y z) ^ 2 := by
    simpa only [c, w, ← pairAmp_translate_probe] using native_pairWeight D hL hr.ne' y z
  change (ev u ((L ^ 3)⁻¹ • fractionPairOperator M U (spatialTranslation_cont S hbar) A)).re = _
  have hEntry := fractionPairOperator_entry M U (spatialTranslation_cont S hbar) A u u
  change ev u (fractionPairOperator M U (spatialTranslation_cont S hbar) A) = ∑ i, ∑ k, ∫ a, G i k a at hEntry
  unfold ev at hEntry ⊢
  rw [smul_apply]
  change (⟪u, (((L ^ 3)⁻¹ : ℝ) : ℂ) •
    (fractionPairOperator M U (spatialTranslation_cont S hbar) A) u⟫_ℂ).re = _
  rw [inner_smul_right, hEntry, Complex.re_ofReal_mul]
  change (L ^ 3)⁻¹ * Complex.reCLM (∑ i, ∑ k, ∫ a, G i k a) = _
  simp_rw [map_sum, Complex.reCLM_apply, hReal, Finset.mul_sum, ← volume_dilation _ hL]
  have hInt (i k : Fin D.count) : Integrable (fun y => g i k (L • y)) := (hg i k).comp_smul hL.ne'
  have hSum (i : Fin D.count) :
      (∑ k, ∫ y, g i k (L • y)) = ∫ y, ∑ k, g i k (L • y) :=
    (integral_finsetSum _ (fun k _ => hInt i k)).symm
  simp_rw [hSum]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun k _ => hInt i k)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    simp only [g, ← Finset.sum_mul, hWeight, ev, P, U, S, u, w]

end QG.Scalar.Geometry.NativeFractionExactDiagonal
