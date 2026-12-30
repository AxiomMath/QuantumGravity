import QG.Scalar.Measurements.Stations.Pulses.StationPortForm
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderFold

/-! Symmetry and real linearity for the covariance on the actual
chronological list, with equalities of amplitudes taken a.e. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Canonical.StationFlags
open QG.Canonical.Stations
open QG.ScalarModel.Stations (Record groupAt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {ι α κ : Type}

theorem stationReturnedCoeff_sum [Fintype α] {g : AxisIndex ι → Amp}
    (hg : ∀ i, Amplitude (g i)) {v : Amp} (f : α → Amp) (a : α → ℝ)
    (hf : ∀ i, Amplitude (f i)) (he : v =ᵐ[volume] ∑ i, a i • f i) (j : AxisIndex ι) :
    stationReturnedCoeff g v j = ∑ i, a i * stationReturnedCoeff g (f i) j := by
  rcases j with ⟨j,_|_⟩ <;>
    simp only [stationReturnedCoeff, Bool.false_eq_true, ite_false, ite_true,
      realFrame_pair_congr EventuallyEq.rfl he, stationPair_sum f hf (hg _),
      Complex.im_sum,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,
      Finset.mul_sum] <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem stationReturnedResidual_sum [Fintype ι] [Fintype α] {g : AxisIndex ι → Amp}
    (hg : ∀ i, Amplitude (g i)) {v : Amp} (f : α → Amp) (a : α → ℝ)
    (hf : ∀ i, Amplitude (f i)) (he : v =ᵐ[volume] ∑ i, a i • f i) :
    stationReturnedResidual g v =ᵐ[volume] ∑ i, a i • stationReturnedResidual g (f i) := by
  simp only [stationReturnedResidual_eq, smul_sub, Finset.sum_sub_distrib]
  apply he.sub
  apply Eventually.of_forall
  have h : stationPortProjection g v = ∑ i, a i • stationPortProjection g (f i) := by
    simp only [stationPortProjection, stationReturnedCoeff_sum hg f a hf he,
      Finset.sum_smul,Finset.smul_sum,mul_smul]
    exact Finset.sum_comm
  exact fun t => congrFun h t

variable {B : Amp → Amp → ℝ}

theorem StationCovariance.step (h : StationCovariance B)
    {I : Finset ι} (d : ℝ) (g : AxisIndex ↥I → Amp)
    (hg : Shift (fun i => g (i,false)) (fun i => g (i,true))) :
    StationCovariance (stationPrefixCovariance d g B) := by
  constructor
  · intro f w
    unfold stationPrefixCovariance
    rw [h.symm]
    congr 2
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro α _ u v f a hu hf he
    have hr {f : Amp} (h : Amplitude f) := (stationReturnedResidual_orthogonal g hg h).1
    have hv := stationReturnedResidual_sum (stationAxis_valid hg) f a hf he
    unfold stationPrefixCovariance
    rw [h.sum _ _ (hr hu) (fun i => hr (hf i)) hv]
    simp only [mul_add, Finset.sum_add_distrib,add_right_inj,
      stationReturnedCoeff_sum (stationAxis_valid hg) f a hf he, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring

theorem StationCovariance.fold (h : StationCovariance B)
    {ports : κ → Finset ι} (d : ℝ) (g : ∀ i, AxisIndex ↥(ports i) → Amp)
    (hg : ∀ i, Shift (fun j => g i (j,false)) (fun j => g i (j,true))) (l : List κ) :
    StationCovariance (l.foldl (fun C i => stationPrefixCovariance d (g i) C) B) := by
  induction l generalizing B with
  | nil => exact h
  | cons i _ ih => exact ih (h.step d (g i) (hg i))

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : QG.Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {C₅ : Encoder} {L C : ℝ}
  {A : Slots P k} {E : Code k C₅} {θ : P.box} {T : PilotPlan w P N L C}

theorem stationPredictionWriter_form (W : Writer w S P A E θ L C) (hL : 0 < L) :
    StationCovariance (stationPredictionWriterCovariance W) :=
  stationVacuum_covariance.fold _ _
    (fun j => stationReturnedGroup_shift S (P.z θ.val) hL (2*W.σ) W.T (groupAt k j none)) _

theorem stationPredictionReader_form (D : Reader w S A T) (W : Writer w S P A E θ L C)
    (hL : 0 < L) (r : Record) (l : List (QG.Canonical.StationRows.Group k A.layout.rows)) :
    StationCovariance (stationPredictionReaderCovariance D W r l) :=
  (stationPredictionWriter_form W hL).fold 1 (stationPredictionReaderAxes D r)
    (fun i => stationReturnedGroup_shift S (P.z (T.estimate r).val) hL (D.date r i)
      (D.frame r i) (A.layout.group i)) l

end QG.Scalar.Measurements.Stations
