import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxAffineTrace
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

/-! The linear auxiliary insertions give exactly the geometric value
offsets and rate entries. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

def densityValueOffset (H : DensityValues) : ValueIndex → ℝ
  | .inl (i,j) => H.metric i j - kr i j
  | .inr (.inl _) => H.lapseCorrection
  | .inr (.inr i) => H.shift i

theorem perturbValues_densityValueOffset (H : DensityValues) :
    perturbValues (valueCoordinateMap (densityValueOffset H)) = H := by
  have hm : (perturbValues (valueCoordinateMap (densityValueOffset H))).metric = H.metric := by
    ext i j
    change (1 : Mat3) i j + (H.metric i j - kr i j) = _
    rw [Matrix.one_apply]
    change kr i j + (H.metric i j - kr i j) = _
    ring
  cases H
  exact congrArg (fun M => DensityValues.mk M _ _) hm

private theorem valueOffset_shift (H : DensityValues) (v : AuxiliaryJetSpace) (i : ValueIndex) :
    densityValueOffset (H.shiftBy (valuesOfJet v) 1) i =
      densityValueOffset H i + ∑ j : AuxiliarySlot, auxiliaryValueEntry i j * v (.inl j) := by
  classical
  rcases i with ⟨i,k⟩ | ⟨⟩ | i
  · simp only [densityValueOffset, DensityValues.shiftBy, valuesOfJet, Matrix.add_apply,
      one_smul, Matrix.of_apply]
    change H.metric i k + v (.inl (false, none)) * kr i k - kr i k =
      H.metric i k - kr i k + ∑ j : AuxiliarySlot, (Pi.single (.inl j : AuxiliaryJet) 1 : AuxiliaryJetSpace)
        (.inl (false, none)) * kr i k * v (.inl j)
    rw [Finset.sum_eq_single (false, none)]
    · simp only [Pi.single_eq_same, one_mul]
      ring
    · intro j _ h
      simp [Pi.single_eq_of_ne (show (Sum.inl (false, none) : AuxiliaryJet) ≠ Sum.inl j from
        fun he => h (Sum.inl.inj he).symm)]
    · simp
  · change H.lapseCorrection + 1 * v (.inl (true, none)) =
      H.lapseCorrection + ∑ j : AuxiliarySlot, (Pi.single (.inl j : AuxiliaryJet) 1 : AuxiliaryJetSpace)
        (.inl (true, none)) * v (.inl j)
    rw [Finset.sum_eq_single (true, none)]
    · rw [Pi.single_eq_same]
    · intro j _ h
      simp [Pi.single_eq_of_ne (show (Sum.inl (true, none) : AuxiliaryJet) ≠ Sum.inl j from
        fun he => h (Sum.inl.inj he).symm)]
    · simp
  · change H.shift i + 1 * v (.inl (true, some i)) =
      H.shift i + ∑ j : AuxiliarySlot, (Pi.single (.inl j : AuxiliaryJet) 1 : AuxiliaryJetSpace)
        (.inl (true, some i)) * v (.inl j)
    rw [Finset.sum_eq_single (true, some i)]
    · rw [Pi.single_eq_same]
    · intro j _ h
      simp [Pi.single_eq_of_ne (show (Sum.inl (true, some i) : AuxiliaryJet) ≠ Sum.inl j from
        fun he => h (Sum.inl.inj he).symm)]
    · simp

private def gradientJet (v : AuxiliarySlot × Axis → ℝ) : AuxiliaryJetSpace :=
  Sum.elim (fun _ => 0) v

private theorem rateEntry_gradientJet (v : AuxiliaryJetSpace) (i : RateIndex) :
    (ratesOfJet (gradientJet (fun j => v (.inr j)))).entry i = (ratesOfJet v).entry i := by
  rcases i with ⟨k,a,b⟩ | ⟨a,b⟩ | ⟨⟩ | a | a | ⟨a,b⟩ <;> rfl

private theorem rateEntry_zero (i : RateIndex) : zeroRates.entry i = 0 := by
  rcases i with ⟨k,a,b⟩ | ⟨a,b⟩ | ⟨⟩ | a | a | ⟨a,b⟩ <;> rfl

private def jetRateCoordinate (i : RateIndex) : AuxiliaryJetSpace →ₗ[ℝ] ℝ where
  toFun v := (ratesOfJet v).entry i
  map_add' a b := by
    have h := congrArg (fun D : DensityRates => D.entry i)
      (ratesOfJet_shiftBy (D := zeroRates) a b 1 1)
    simpa only [DensityRates.entry_shiftBy, rateEntry_zero, one_smul, one_mul, zero_add] using h
  map_smul' t b := by
    have h := congrArg (fun D : DensityRates => D.entry i)
      (ratesOfJet_shiftBy (D := zeroRates) 0 b 0 t)
    simpa only [DensityRates.entry_shiftBy, rateEntry_zero, zero_smul, zero_add,
      one_mul, zero_mul, RingHom.id_apply, smul_eq_mul] using h

private theorem rateEntry_shift (D : DensityRates) (v : AuxiliaryJetSpace) (i : RateIndex) :
    (D.shiftBy (ratesOfJet v) 1).entry i =
      D.entry i + ∑ j : AuxiliarySlot × Axis, auxiliaryRateEntry i j * v (.inr j) := by
  classical
  have he : gradientJet (fun j => v (.inr j)) =
      ∑ j : AuxiliarySlot × Axis, v (.inr j) • Pi.single (.inr j : AuxiliaryJet) 1 := by
    funext a
    rcases a with a | a
    · simp [gradientJet, Finset.sum_apply, Pi.single, Function.update]
    · simp only [gradientJet, Sum.elim_inr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · simp
      · intro j _ h
        simp [Pi.single_eq_of_ne (show (Sum.inr a : AuxiliaryJet) ≠ Sum.inr j from
          fun hj => h (Sum.inr.inj hj).symm)]
      · simp
  rw [DensityRates.entry_shiftBy, one_mul, ← rateEntry_gradientJet v i]
  congr 1
  change jetRateCoordinate i _ = _
  rw [he, map_sum]
  simp only [map_smul, jetRateCoordinate, LinearMap.coe_mk, AddHom.coe_mk,
    smul_eq_mul, auxiliaryRateEntry]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem evalMode_affineAuxJet {s : ℕ} (hs : 1 ≤ s) {Q : ℝ}
    {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph s Q) (t : ℝ) (x : Space3)
    (i : AuxiliaryJet) :
    let a := reconstructedAux Q (fun j => graphDensity s (z j)) t
    evalMode Q (affineAuxJetMode s z i) t x = (auxiliaryJetAt a x i : ℂ) := by
  have hreal : evalMode Q (affineAuxJetMode s z i) t x =
      ((evalMode Q (affineAuxJetMode s z i) t x).re : ℂ) := by
    symm
    apply Complex.conj_eq_iff_re.mp
    unfold evalMode
    rw [map_mul, Complex.conj_ofReal]
    exact congrArg ((auxFourierNormalization : ℂ) * ·)
      (conjugate_auxFourierSum (affineAuxJetMode_reality hz i) t x)
  rw [hreal]
  apply congrArg Complex.ofReal
  rcases i with j | ⟨j,k⟩
  · exact (reconstructedAux_slot_evalMode Q t (fun j => graphDensity s (z j)) j x).symm
  · exact (reconstructedAux_graph_slot_partialD Q t hs z j k x).symm

theorem evalMode_affineCarrierValues_physical {s : ℕ} (hs : 1 ≤ s) {Q : ℝ}
    {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph s Q) (t : ℝ) (x : Space3)
    {H : ValueIndex → ModeDensity} {V : DensityValues} (i : ValueIndex)
    (hM : ∀ l, Measurable (H i l)) (hN : modeSourceNorm s 1 (H i) < ∞)
    (hFree : evalMode Q (H i) t x = (densityValueOffset V i : ℂ)) :
    let a := reconstructedAux Q (fun j => graphDensity s (z j)) t
    evalMode Q (affineCarrierValues s H z i) t x =
      (densityValueOffset (V.shiftBy (valuesOfJet (auxiliaryJetAt a x)) 1) i : ℂ) := by
  dsimp only
  rw [evalMode_affineCarrierValues_add z i t x hM hN, hFree, valueOffset_shift]
  simp_rw [evalMode_affineAuxJet hs hz t x, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    ← Complex.ofReal_add]

theorem evalMode_affineCarrierRates_physical {s : ℕ} (hs : 1 ≤ s) {Q : ℝ}
    {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph s Q) (t : ℝ) (x : Space3)
    {W : RateIndex → ModeDensity} {D : DensityRates} (i : RateIndex)
    (hM : ∀ l, Measurable (W i l)) (hN : modeSourceNorm s 1 (W i) < ∞)
    (hFree : evalMode Q (W i) t x = (D.entry i : ℂ)) :
    let a := reconstructedAux Q (fun j => graphDensity s (z j)) t
    evalMode Q (affineCarrierRates s W z i) t x =
      ((D.shiftBy (ratesOfJet (auxiliaryJetAt a x)) 1).entry i : ℂ) := by
  dsimp only
  rw [evalMode_affineCarrierRates_add z i t x hM hN, hFree, rateEntry_shift]
  simp_rw [evalMode_affineAuxJet hs hz t x, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    ← Complex.ofReal_add]

end QG.Scalar.Geometry.AuxiliaryPrice
