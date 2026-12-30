import QG.Scalar.Geometry.CalibrationNative.NativeCountPairInstalled
import QG.Scalar.Geometry.CalibrationNative.NativeTranslatedPairFit
import QG.Scalar.Geometry.CalibrationNative.NativeAntiWickOperator
import QG.Scalar.Geometry.Normalization.PriorGaussianCarrierAverage

/-! The total-count realization of both translated legs with the compact anti-Wick middle. -/

noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.NativeFractionPairOperator

open ScalarModel BH Boson Recognition QG.Scalar.Fields
open NativeCountPair NativeTranslatedPairFit
open private fock_number_bounded_wave from QG.Scalar.Geometry.Normalization.PriorGaussianCarrierAverage

set_option maxHeartbeats 1500000

variable {H : Hilbert} {ι : Type*} [Fintype ι]

/-- The exact spatial leg on a coherent input, after removing two particles. -/
def coherentLeg (S : Sectors H) (hbar cap r : ℝ) (probe : ι → Amp)
    (i k : ι) (z : Amp) (y : Space3) : H.E :=
  ((pairAmp (probe i) (DS.translate y z) * pairAmp (probe k) (DS.translate y z)) /
    ((r : ℂ) ^ 2)) • countCap S hbar (cap - 2) (S.expVec (DS.translate y z))

theorem coherent_entry (S : Sectors H) {hbar cap r : ℝ} (hh : 0 < hbar)
    {probe : ι → Amp} (hp : ∀ i, Amplitude (probe i)) (M : Op H)
    {A : RegularCutPairAnalysis H ι} (hA : CountPairRealizes S (countCap S hbar cap) r probe A)
    {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) :
    ⟪S.expVec u, fractionPairOperator M (spatialTranslation S hbar)
      (spatialTranslation_cont S hbar) A (S.expVec v)⟫_ℂ =
    ∑ i, ∑ k, ∫ y : Space3,
      ⟪coherentLeg S hbar cap r probe i k u y, M (coherentLeg S hbar cap r probe i k v y)⟫_ℂ := by
  rw [fractionPairOperator_entry]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  apply integral_congr_ae
  filter_upwards [countPair_translated_coherent S hbar hp hA hh i k hu,
    countPair_translated_coherent S hbar hp hA hh i k hv] with y hyu hyv
  rw [hyu, hyv]
  rfl

/-- The sharp auxiliary cap is inactive on the smooth total-number window
when its threshold covers the support of that window. -/
theorem countCap_absorbs_plateau (S : Sectors H) (hbar : ℝ)
    (b : Plateau) (j : ℕ) {scale cap : ℝ} (hs : 0 < scale)
    (hc : 2 * b.edge j * scale ≤ cap) (v : H.E) :
    countCap S hbar cap (b.window (S.fock hbar).number j scale v) =
      b.window (S.fock hbar).number j scale v := by
  rw [countCap, ← boundedInd _ measurableSet_Iic, Plateau.window,
    boundedMul _ (indBB measurableSet_Iic) (plateauWindow_borel b j scale)]
  congr 2
  funext x
  by_cases hx : x ≤ cap
  · simp [ind, hx]
  · have ht : b.taper j (x / scale) = 1 :=
      (b.smooth j).2.2.2.2.2 _ ((le_div_iff₀ hs).2 (hc.trans (lt_of_not_ge hx).le))
    simp [ht]

/-- Both input legs use exactly the installed smooth number window. -/
theorem smooth_cut (S : Sectors H) (hbar : ℝ) (b : Plateau) (j : ℕ)
    {scale cap r : ℝ} (hs : 0 < scale) (hc : 2 * b.edge j * scale ≤ cap)
    {probe : ι → Amp} {A : RegularCutPairAnalysis H ι}
    (hA : CountPairRealizes S (countCap S hbar cap) r probe A) (M : Op H) :
    let T := b.window (S.fock hbar).number j scale
    T * fractionPairOperator M (spatialTranslation S hbar)
      (spatialTranslation_cont S hbar) A * T =
        fractionPairOperator M (spatialTranslation S hbar) (spatialTranslation_cont S hbar)
          (fun i k => (A i k).comp T) ∧
      CountPairRealizes S T r probe (fun i k => (A i k).comp T) := by
  dsimp only
  refine ⟨fractionPairOperator_sandwich M _ _ A _
    (plateauWindow_spec b (S.fock hbar).number j scale).1, ?_⟩
  intro i k v
  simpa only [ContinuousLinearMap.comp_apply, countCap_absorbs_plateau S hbar b j hs hc v]
    using hA i k (b.window (S.fock hbar).number j scale v)

/-- Reconstructing sectors retains the installed Fock number projection. -/
theorem physical_countCap {hbar : ℝ} (F : Fock H hbar) (cap : ℝ) :
    countCap (NativeAntiWickOperator.sectors F) hbar cap = F.number.P (Iic cap) := by
  let S := NativeAntiWickOperator.sectors F
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  filter_upwards [countCap_wave S hbar cap v n, F.count (Iic cap) measurableSet_Iic n v]
    with q hq hw
  exact hq.trans hw.symm

/-- The same equality holds for the original smooth number window. -/
theorem physical_plateau {hbar : ℝ} (F : Fock H hbar) (b : Plateau) (j : ℕ) (scale : ℝ) :
    b.window ((NativeAntiWickOperator.sectors F).fock hbar).number j scale =
      b.window F.number j scale := by
  let S := NativeAntiWickOperator.sectors F
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  filter_upwards [fock_number_bounded_wave (S.fock hbar) (plateauWindow_borel b j scale) n v,
    fock_number_bounded_wave F (plateauWindow_borel b j scale) n v] with q hq hw
  exact hq.trans hw.symm

/-- At a fixed stage the compact-symbol middle and the spatial removals
supply one self-adjoint sharp-cap operator with a product norm bound. -/
theorem exists_with_norm (F : Fock H 1) (P : DS.Modes) {r cap : ℝ}
    (hr : 0 < r) (hc : 0 ≤ cap) (s : EuclideanSpace ℂ (Fin P.d) → ℝ)
    (hs : Continuous s) (hsc : HasCompactSupport s)
    {C : ℝ} (hC : 0 ≤ C) (hS : ∀ z, |s z| ≤ C)
    (probe : ι → Amp) (B : ι → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hBound : ∀ i k p, ‖probe i k p‖ ≤ B i)
    (hMeas : ∀ i p, Measurable fun k => probe i k p)
    (hProbe : ∀ i p, MemLp (fun k => probe i k p) 2 volume) :
    let S := NativeAntiWickOperator.sectors F
    ∃ (M Z : Op H) (A : RegularCutPairAnalysis H ι),
      DS.antiWick F P (fun w =>
        s (r⁻¹ • NativeAntiWickOperator.coefficients P w)) M ∧ ‖M‖ ≤ C ∧
      CountPairRealizes S (F.number.P (Iic cap)) r probe A ∧
      Z = fractionPairOperator M (spatialTranslation S 1) (spatialTranslation_cont S 1) A ∧
      IsSelfAdjoint Z ∧
      ‖Z‖ ≤ ∑ i, ∑ k, C * ((2 * Real.pi) ^ 3 *
        (B i * Real.sqrt (∑ p : Spins 2, ∫ q, ‖probe k q (p 1)‖ ^ 2)) ^ 2 *
        (cap / r ^ 2) ^ 2) := by
  let S := NativeAntiWickOperator.sectors F
  obtain ⟨M, hM, hMnorm⟩ := NativeAntiWickOperator.exists_scaled F P s hs hsc
    (inv_ne_zero hr.ne') hC hS
  obtain ⟨A, hA, hPrice⟩ := countPairAnalysis_exists S (countCap S 1 cap) cap
    (countCap_supp S 1 cap) hc r hr (countCap_norm S 1 cap) probe B hB hBound hMeas hProbe
  rw [physical_countCap F] at hA
  refine ⟨M, _, A, hM, hMnorm, hA, rfl, fractionPairOperator_selfAdjoint M hM.1 _ _ A, ?_⟩
  refine (fractionPairOperator_norm_le M _ _ A).trans (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun k _ => ?_)
  refine mul_le_mul hMnorm ?_ (sq_nonneg _) hC
  exact (pow_le_pow_left₀ (norm_nonneg (A i k)) (hPrice i k) 2).trans_eq
    (Real.sq_sqrt (by positivity))

open private expVec_eq from QG.Scalar.Geometry.CalibrationNative.NativeAntiWickOperator

/-- The auxiliary unit-parameter description has the exact original Weyl
vacuum column. Only the spectral energy parameter changes. -/
theorem unit_description_column {hbar : ℝ} (F : Fock H hbar) {z : Amp} (hz : Amplitude z) :
    let G := (NativeAntiWickOperator.sectors F).fock 1
    G.D z G.o = F.D z F.o := by
  let S := NativeAntiWickOperator.sectors F
  let G := S.fock 1
  have hExp {w : Amp} (hw : Amplitude w) : G.expVec w = F.expVec w :=
    expVec_eq F hw
  change G.D z G.o = F.D z F.o
  rw [Fock.o, G.ordinary z 0 hz zero_amplitude, Fock.o, F.ordinary z 0 hz zero_amplitude,
    hExp (amplitude_add hz zero_amplitude)]

/-- Quantize the same compact symbol on the original physical sectors and
use the installed count spectrum at its original parameter. -/
theorem exists_with_norm_physical {hbar : ℝ} (F : Fock H hbar) (P : DS.Modes) {r cap : ℝ}
    (hr : 0 < r) (hc : 0 ≤ cap) (s : EuclideanSpace ℂ (Fin P.d) → ℝ)
    (hs : Continuous s) (hsc : HasCompactSupport s)
    {C : ℝ} (hC : 0 ≤ C) (hS : ∀ z, |s z| ≤ C)
    (probe : ι → Amp) (B : ι → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hBound : ∀ i k p, ‖probe i k p‖ ≤ B i)
    (hMeas : ∀ i p, Measurable fun k => probe i k p)
    (hProbe : ∀ i p, MemLp (fun k => probe i k p) 2 volume) :
    let S := NativeAntiWickOperator.sectors F
    ∃ (M Z : Op H) (A : RegularCutPairAnalysis H ι),
      DS.antiWick (S.fock 1) P (fun w =>
        s (r⁻¹ • NativeAntiWickOperator.coefficients P w)) M ∧ ‖M‖ ≤ C ∧
      CountPairRealizes S (F.number.P (Iic cap)) r probe A ∧
      Z = fractionPairOperator M (spatialTranslation S hbar)
        (spatialTranslation_cont S hbar) A ∧ IsSelfAdjoint Z ∧
      ‖Z‖ ≤ ∑ i, ∑ k, C * ((2 * Real.pi) ^ 3 *
        (B i * Real.sqrt (∑ p : Spins 2, ∫ q, ‖probe k q (p 1)‖ ^ 2)) ^ 2 *
        (cap / r ^ 2) ^ 2) := by
  let S := NativeAntiWickOperator.sectors F
  obtain ⟨M, hM, hMnorm⟩ := NativeAntiWickOperator.exists_scaled (S.fock 1) P s hs hsc
    (inv_ne_zero hr.ne') hC hS
  obtain ⟨A, hA, hPrice⟩ := countPairAnalysis_exists S (countCap S hbar cap) cap
    (countCap_supp S hbar cap) hc r hr (countCap_norm S hbar cap) probe B hB hBound hMeas hProbe
  rw [physical_countCap F] at hA
  refine ⟨M, _, A, hM, hMnorm, hA, rfl, fractionPairOperator_selfAdjoint M hM.1 _ _ A, ?_⟩
  refine (fractionPairOperator_norm_le M _ _ A).trans (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun k _ => ?_)
  refine mul_le_mul hMnorm ?_ (sq_nonneg _) hC
  exact (pow_le_pow_left₀ (norm_nonneg (A i k)) (hPrice i k) 2).trans_eq
    (Real.sq_sqrt (by positivity))

end QG.Scalar.Geometry.NativeFractionPairOperator
