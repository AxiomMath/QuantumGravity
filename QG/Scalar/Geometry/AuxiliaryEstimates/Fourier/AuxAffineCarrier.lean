import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxRealGraph

/-! Affine insertion of the eight auxiliary values and their shifted
derivatives into the finite ADM carrier inputs. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian

set_option maxRecDepth 600
set_option maxHeartbeats 1000000

theorem graphDensity_measurable {Q : ℝ} (s : ℕ) (z : ModeGraph Q) (l : ℤ) :
    Measurable (graphDensity s z l) := by
  unfold graphDensity
  exact ((Complex.continuous_ofReal.comp (continuous_auxModeWeight s l)).measurable.inv).mul
    (Lp.stronglyMeasurable _).measurable

/-- Read an undifferentiated or first derivative slot of the physical
auxiliary jet. The derivative uses the shifted frequency. -/
def affineAuxJetMode (s : ℕ) {Q : ℝ} (z : AuxiliaryModeGraph Q) : AuxiliaryJet → ModeDensity
  | .inl j => graphDensity s (z j)
  | .inr (j,i) => fun l x => auxModeMultiplier Q i l x * graphDensity s (z j) l x

private theorem multiplierMeasurable (Q : ℝ) (i : Axis) (l : ℤ) :
    Measurable (auxModeMultiplier Q i l) := by unfold auxModeMultiplier; fun_prop

theorem affineAuxJetMode_measurable (s : ℕ) {Q : ℝ} (z : AuxiliaryModeGraph Q) :
    ∀ j l, Measurable (affineAuxJetMode s z j l)
  | .inl j, l => graphDensity_measurable s (z j) l
  | .inr (j,i), l => (multiplierMeasurable Q i l).mul (graphDensity_measurable s (z j) l)

private theorem sourceNorm_value_le {Q : ℝ} (s : ℕ) (m : ModeDensity) :
    modeSourceNorm s 1 m ≤ auxModeCost s Q m := by
  apply ENNReal.tsum_le_tsum
  intro l
  exact le_add_of_nonneg_right bot_le

private theorem sourceNorm_derivative_le {Q : ℝ} (s : ℕ) (m : ModeDensity) (i : Axis) :
    ∀ p : ℝ≥0∞, p = 1 ∨ p = 2 →
      modeSourceNorm s p (fun l k => auxModeMultiplier Q i l k * m l k) ≤ auxModeCost s Q m := by
  intro p hp
  apply ENNReal.tsum_le_tsum
  intro l
  have he : weightedMode s (fun l k => auxModeMultiplier Q i l k * m l k) l = graphDerivative Q s m i l := by
    funext k
    simp only [weightedMode, graphDerivative]
    ring
  rw [he]
  let D (i : Axis) := eLpNorm (graphDerivative Q s m i l) 1 volume +
    eLpNorm (graphDerivative Q s m i l) 2 volume
  have hi : eLpNorm (graphDerivative Q s m i l) p volume ≤ D i := by
    rcases hp with rfl | rfl
    · exact le_add_of_nonneg_right bot_le
    · exact le_add_of_nonneg_left bot_le
  refine hi.trans ((Finset.single_le_sum (f := D) (fun _ _ => bot_le) (Finset.mem_univ i)).trans ?_)
  exact le_add_of_nonneg_left bot_le

theorem affineAuxJetMode_norm_le (s : ℕ) {Q : ℝ} (z : AuxiliaryModeGraph Q)
    (j : AuxiliaryJet) : modeSourceNorm s 1 (affineAuxJetMode s z j) ≤ 7 * ‖z‖ₑ := by
  have hslot (j : AuxiliarySlot) : ‖z j‖ₑ ≤ ‖z‖ₑ := by
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (norm_le_pi_norm z j)
  rcases j with j | ⟨j,i⟩
  · exact (sourceNorm_value_le (Q := Q) s _).trans
      ((auxModeCost_graphDensity_le s (z j)).trans (mul_le_mul_right (hslot j) _))
  · exact (sourceNorm_derivative_le s (graphDensity s (z j)) i 1 (Or.inl rfl)).trans
      ((auxModeCost_graphDensity_le s (z j)).trans (mul_le_mul_right (hslot j) _))

theorem affineAuxJetMode_derivative_norm_le (s : ℕ) {Q : ℝ} (z : AuxiliaryModeGraph Q)
    (j : AuxiliarySlot) (i : Axis) :
    modeSourceNorm s 2 (affineAuxJetMode s z (.inr (j,i))) ≤ 7 * ‖z‖ₑ :=
  (sourceNorm_derivative_le s (graphDensity s (z j)) i 2 (Or.inr rfl)).trans
    ((auxModeCost_graphDensity_le s (z j)).trans
      (mul_le_mul_right (by simpa only [← ofReal_norm] using
        ENNReal.ofReal_le_ofReal (norm_le_pi_norm z j)) _))

theorem affineAuxJetMode_sub (s : ℕ) {Q : ℝ} (z z' : AuxiliaryModeGraph Q)
    (j : AuxiliaryJet) (l : ℤ) :
    affineAuxJetMode s (z-z') j l =ᵐ[volume]
      (affineAuxJetMode s z j - affineAuxJetMode s z' j) l := by
  rcases j with j | ⟨j,i⟩
  · exact graphDensity_sub s (z j) (z' j) l
  · filter_upwards [graphDensity_sub s (z j) (z' j) l] with k hk
    change auxModeMultiplier Q i l k * graphDensity s (z j - z' j) l k =
      auxModeMultiplier Q i l k * graphDensity s (z j) l k -
        auxModeMultiplier Q i l k * graphDensity s (z' j) l k
    rw [hk, mul_sub]

private theorem auxModeMultiplier_reality (Q : ℝ) (i : Axis) (l : ℤ) (k : Space3) :
    auxModeMultiplier Q i (-l) (-k) = star (auxModeMultiplier Q i l k) := by
  simp only [auxModeMultiplier, Complex.star_def, map_mul, Complex.conj_I, PiLp.neg_apply, Int.cast_neg]
  rw [Complex.conj_ofReal]
  push_cast
  ring

theorem affineAuxJetMode_reality {s : ℕ} {Q : ℝ} {z : AuxiliaryModeGraph Q}
    (hz : z ∈ RealAuxiliaryModeGraph s Q) (j : AuxiliaryJet) : ModeConjugateSymmetric (affineAuxJetMode s z j) := by
  rcases j with j | ⟨j,i⟩
  · exact hz j
  · intro l
    filter_upwards [hz j l] with k hk
    change auxModeMultiplier Q i (-l) (-k) * graphDensity s (z j) (-l) (-k) =
      star (auxModeMultiplier Q i l k * graphDensity s (z j) l k)
    rw [auxModeMultiplier_reality, hk]
    exact (map_mul (starRingEnd ℂ) _ _).symm

/-- Coefficient of an auxiliary value in the finite metric, lapse or shift input. -/
def auxiliaryValueEntry (i : ValueIndex) (j : AuxiliarySlot) : ℝ :=
  let H := valuesOfJet (Pi.single (.inl j) 1)
  match i with
  | .inl (a,b) => H.metric a b
  | .inr (.inl _) => H.lapseCorrection
  | .inr (.inr a) => H.shift a

/-- Coefficient of an auxiliary derivative in the finite ADM rate input. -/
def auxiliaryRateEntry (i : RateIndex) (j : AuxiliarySlot × Axis) : ℝ :=
  (ratesOfJet (Pi.single (.inr j) 1)).entry i

private def valueCorrection (s : ℕ) {Q : ℝ} (z : AuxiliaryModeGraph Q) (i : ValueIndex) : ModeDensity :=
  ∑ j : AuxiliarySlot, fun l x => (auxiliaryValueEntry i j : ℂ) * affineAuxJetMode s z (.inl j) l x

private def rateCorrection (s : ℕ) {Q : ℝ} (z : AuxiliaryModeGraph Q) (i : RateIndex) : ModeDensity :=
  ∑ j : AuxiliarySlot × Axis, fun l x => (auxiliaryRateEntry i j : ℂ) * affineAuxJetMode s z (.inr j) l x

def affineCarrierValues (s : ℕ) {Q : ℝ} (H : ValueIndex → ModeDensity) (z : AuxiliaryModeGraph Q) :
    ValueIndex → ModeDensity := fun i => H i + valueCorrection s z i

def affineCarrierRates (s : ℕ) {Q : ℝ} (W : RateIndex → ModeDensity) (z : AuxiliaryModeGraph Q) :
    RateIndex → ModeDensity := fun i => W i + rateCorrection s z i

def affineValueConstant : ℝ≥0∞ :=
  7 * ∑ i : ValueIndex, ∑ j : AuxiliarySlot, ‖(auxiliaryValueEntry i j : ℂ)‖ₑ

def affineRateConstant : ℝ≥0∞ :=
  7 * ∑ i : RateIndex, ∑ j : AuxiliarySlot × Axis, ‖(auxiliaryRateEntry i j : ℂ)‖ₑ

theorem affineValueConstant_lt_top : affineValueConstant < ∞ :=
  ENNReal.mul_lt_top (by simp) (ENNReal.sum_lt_top.mpr fun _ _ =>
    ENNReal.sum_lt_top.mpr fun _ _ => by simp)

theorem affineRateConstant_lt_top : affineRateConstant < ∞ :=
  ENNReal.mul_lt_top (by simp) (ENNReal.sum_lt_top.mpr fun _ _ =>
    ENNReal.sum_lt_top.mpr fun _ _ => by simp)

private theorem affineSum_measurable {ι : Type*} [Fintype ι] (c : ι → ℝ) {f : ι → ModeDensity}
    (hf : ∀ i l, Measurable (f i l)) (l : ℤ) :
    Measurable ((∑ i, fun n x => (c i : ℂ) * f i n x : ModeDensity) l) := by
  have h : (∑ i, fun n x => (c i : ℂ) * f i n x : ModeDensity) l =
      fun x => ∑ i, (c i : ℂ) * f i l x := by
    funext x
    simp only [Finset.sum_apply]
  rw [h]
  exact Finset.measurable_sum (f := fun i x => (c i : ℂ) * f i l x) _ fun i _ => measurable_const.mul (hf i l)

private theorem affineSum_bound {ι : Type*} [Fintype ι] (c : ι → ℝ) {f : ι → ModeDensity}
    {s : ℕ} {p B : ℝ≥0∞} (hp : 1 ≤ p) (h : ∀ i, modeSourceNorm s p (f i) ≤ B) :
    modeSourceNorm s p (∑ i, fun n x => (c i : ℂ) * f i n x : ModeDensity) ≤
      (∑ i, ‖(c i : ℂ)‖ₑ) * B := by
  refine (modeSourceNorm_sum_le Finset.univ s hp _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [modeSourceNorm_const_mul]
  exact mul_le_mul_right (h i) _

theorem affineCarrierValues_measurable {s : ℕ} {Q : ℝ} {H : ValueIndex → ModeDensity}
    (hH : ∀ i l, Measurable (H i l)) (z : AuxiliaryModeGraph Q) (i : ValueIndex) (l : ℤ) :
    Measurable (affineCarrierValues s H z i l) :=
  (hH i l).add (affineSum_measurable _ (fun j => affineAuxJetMode_measurable s z (.inl j)) l)

theorem affineCarrierRates_measurable {s : ℕ} {Q : ℝ} {W : RateIndex → ModeDensity}
    (hW : ∀ i l, Measurable (W i l)) (z : AuxiliaryModeGraph Q) (i : RateIndex) (l : ℤ) :
    Measurable (affineCarrierRates s W z i l) :=
  (hW i l).add (affineSum_measurable _ (fun j => affineAuxJetMode_measurable s z (.inr j)) l)

theorem affineCarrierValues_reality {s : ℕ} {Q : ℝ} {H : ValueIndex → ModeDensity}
    (hH : ∀ i, ModeConjugateSymmetric (H i)) {z : AuxiliaryModeGraph Q}
    (hz : z ∈ RealAuxiliaryModeGraph s Q) (i : ValueIndex) :
    ModeConjugateSymmetric (affineCarrierValues s H z i) :=
  modeConjugateSymmetric_add (hH i) (modeConjugateSymmetric_sum _ fun j _ =>
    modeRealScale_reality (affineAuxJetMode_reality hz (.inl j)) _)

theorem affineCarrierRates_reality {s : ℕ} {Q : ℝ} {W : RateIndex → ModeDensity}
    (hW : ∀ i, ModeConjugateSymmetric (W i)) {z : AuxiliaryModeGraph Q}
    (hz : z ∈ RealAuxiliaryModeGraph s Q) (i : RateIndex) :
    ModeConjugateSymmetric (affineCarrierRates s W z i) :=
  modeConjugateSymmetric_add (hW i) (modeConjugateSymmetric_sum _ fun j _ =>
    modeRealScale_reality (affineAuxJetMode_reality hz (.inr j)) _)

private theorem valueCorrection_norm_le {s : ℕ} {Q : ℝ} (z : AuxiliaryModeGraph Q) (i : ValueIndex) :
    modeSourceNorm s 1 (valueCorrection s z i) ≤ affineValueConstant * ‖z‖ₑ := by
  refine (affineSum_bound _ le_rfl (fun j => affineAuxJetMode_norm_le s z (.inl j))).trans ?_
  have h : (∑ j : AuxiliarySlot, ‖(auxiliaryValueEntry i j : ℂ)‖ₑ) ≤
      ∑ i : ValueIndex, ∑ j : AuxiliarySlot, ‖(auxiliaryValueEntry i j : ℂ)‖ₑ :=
    Finset.single_le_sum (f := fun i => ∑ j : AuxiliarySlot, ‖(auxiliaryValueEntry i j : ℂ)‖ₑ)
      (fun _ _ => bot_le) (Finset.mem_univ i)
  exact (mul_le_mul_left h _).trans_eq (by unfold affineValueConstant; ac_rfl)

private theorem rateCorrection_norm_le {s : ℕ} {Q : ℝ} (z : AuxiliaryModeGraph Q) (i : RateIndex)
    {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) :
    modeSourceNorm s p (rateCorrection s z i) ≤ affineRateConstant * ‖z‖ₑ := by
  have h₁ : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  refine (affineSum_bound _ h₁ (B := 7 * ‖z‖ₑ) (fun j => ?_)).trans ?_
  · rcases hp with rfl | rfl
    · exact affineAuxJetMode_norm_le s z (.inr j)
    · exact affineAuxJetMode_derivative_norm_le s z j.1 j.2
  have h : (∑ j : AuxiliarySlot × Axis, ‖(auxiliaryRateEntry i j : ℂ)‖ₑ) ≤
      ∑ i : RateIndex, ∑ j : AuxiliarySlot × Axis, ‖(auxiliaryRateEntry i j : ℂ)‖ₑ :=
    Finset.single_le_sum (f := fun i => ∑ j : AuxiliarySlot × Axis, ‖(auxiliaryRateEntry i j : ℂ)‖ₑ)
      (fun _ _ => bot_le) (Finset.mem_univ i)
  refine (mul_le_mul_left h _).trans_eq ?_
  change (∑ i : RateIndex, ∑ j : AuxiliarySlot × Axis, ‖(auxiliaryRateEntry i j : ℂ)‖ₑ) *
      (7 * ‖z‖ₑ) = 7 * (∑ i : RateIndex, ∑ j : AuxiliarySlot × Axis,
        ‖(auxiliaryRateEntry i j : ℂ)‖ₑ) * ‖z‖ₑ
  ring

theorem affineCarrierValues_bound {s : ℕ} {Q : ℝ} {H : ValueIndex → ModeDensity}
    (z : AuxiliaryModeGraph Q) (i : ValueIndex) :
    modeSourceNorm s 1 (affineCarrierValues s H z i) ≤
      modeSourceNorm s 1 (H i) + affineValueConstant * ‖z‖ₑ :=
  (modeSourceNorm_add_le s le_rfl _ _).trans (add_le_add le_rfl (valueCorrection_norm_le z i))

theorem affineCarrierRates_bound {s : ℕ} {Q : ℝ} {W : RateIndex → ModeDensity}
    (z : AuxiliaryModeGraph Q) (i : RateIndex) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) :
    modeSourceNorm s p (affineCarrierRates s W z i) ≤
      modeSourceNorm s p (W i) + affineRateConstant * ‖z‖ₑ := by
  have h₁ : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  exact (modeSourceNorm_add_le s h₁ _ _).trans (add_le_add le_rfl (rateCorrection_norm_le z i hp))

private theorem affineSum_sub {ι : Type*} [Fintype ι] (c : ι → ℝ) {f f' d : ι → ModeDensity}
    (h : ∀ i l, d i l =ᵐ[volume] (f i - f' i) l) (l : ℤ) :
    ((∑ i, fun n x => (c i : ℂ) * f i n x : ModeDensity) -
      (∑ i, fun n x => (c i : ℂ) * f' i n x : ModeDensity)) l =ᵐ[volume]
        (∑ i, fun n x => (c i : ℂ) * d i n x : ModeDensity) l := by
  filter_upwards [ae_all_iff.mpr (fun i => h i l)] with x hx
  simp only [Finset.sum_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [hx i, Pi.sub_apply, mul_sub]

theorem affineCarrierValues_sub_bound {s : ℕ} {Q : ℝ} (H : ValueIndex → ModeDensity)
    (z z' : AuxiliaryModeGraph Q) (i : ValueIndex) :
    modeSourceNorm s 1 (affineCarrierValues s H z i - affineCarrierValues s H z' i) ≤
      affineValueConstant * ‖z-z'‖ₑ := by
  have he : affineCarrierValues s H z i - affineCarrierValues s H z' i =
      valueCorrection s z i - valueCorrection s z' i := by unfold affineCarrierValues; abel
  have hAE (l : ℤ) : (valueCorrection s z i - valueCorrection s z' i) l =ᵐ[volume]
      valueCorrection s (z-z') i l :=
    affineSum_sub (auxiliaryValueEntry i) (fun j => affineAuxJetMode_sub s z z' (.inl j)) l
  rw [he, modeSourceNorm_congr_ae hAE]
  exact valueCorrection_norm_le (z-z') i

theorem affineCarrierRates_sub_bound {s : ℕ} {Q : ℝ} (W : RateIndex → ModeDensity)
    (z z' : AuxiliaryModeGraph Q) (i : RateIndex) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) :
    modeSourceNorm s p (affineCarrierRates s W z i - affineCarrierRates s W z' i) ≤
      affineRateConstant * ‖z-z'‖ₑ := by
  have he : affineCarrierRates s W z i - affineCarrierRates s W z' i =
      rateCorrection s z i - rateCorrection s z' i := by unfold affineCarrierRates; abel
  have hAE (l : ℤ) : (rateCorrection s z i - rateCorrection s z' i) l =ᵐ[volume]
      rateCorrection s (z-z') i l :=
    affineSum_sub (auxiliaryRateEntry i) (fun j => affineAuxJetMode_sub s z z' (.inr j)) l
  rw [he, modeSourceNorm_congr_ae hAE]
  exact rateCorrection_norm_le (z-z') i hp

end QG.Scalar.Geometry.AuxiliaryPrice
