import QG.Scalar.Measurements.Stations.Readout.StationSharpRows
import QG.Scalar.Measurements.Stations.Recovery.StationBandSize
import QG.Scalar.Measurements.Stations.Optics.StationInversePrior
import QG.Scalar.Measurements.Stations.Variation.StationVaryArray
import QG.Scalar.Measurements.Stations.Pulses.StationPrefixPerturb

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson
open QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H} {S : History → Tangent}
    {N : ℕ} {k : Scale N} {A : Slots P k} {L C : ℝ} {T : PilotPlan w P N L C}

open Set
open scoped Classical
open QG.Scalar.Fields (line_valid)
open private boundedReal_amp from QG.Scalar.Geometry.Flow.Composition
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private prefixNorm_add prefixNorm_sum from QG.Scalar.Measurements.Stations.Pulses.StationPrefixPerturb

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem readerSynthesis_add {ι : Type} [Fintype ι]
    {p q : AxisIndex ι → Amp} {R E : ℝ}
    (hp : ∀ j, Amplitude (p j)) (hq : ∀ j, Amplitude (q j))
    (hR : stationSynthesisBound p R) (hE : stationSynthesisBound q E) :
    stationSynthesisBound (p+q) (R+E) := by
  intro z
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  exact (prefixNorm_add (stationAxis_sum p hp z).1 (stationAxis_sum q hq z).1).trans
    ((add_le_add (hR z) (hE z)).trans_eq (by ring))

private theorem readerSynthesis_of_axisBounds {ι : Type} [Fintype ι]
    {p : AxisIndex ι → Amp} {E : ℝ} (hp : ∀ j, Amplitude (p j))
    (hE : ∀ j, normAmp (p j) ≤ E) :
    stationSynthesisBound p ((Fintype.card (AxisIndex ι) : ℝ)*E) := by
  intro z
  let Q := Real.sqrt (∑ j, (z j)^2)
  calc
    normAmp (∑ j, z j • p j) ≤ ∑ j, normAmp (z j • p j) :=
      prefixNorm_sum Finset.univ _ (fun j _ => line_valid (hp j) _)
    _ ≤ ∑ _j : AxisIndex ι, E*Q := by
      apply Finset.sum_le_sum
      intro j hj
      have hz : |z j| ≤ Q := Real.abs_le_sqrt
        (Finset.single_le_sum (fun i _ => sq_nonneg (z i)) hj)
      rw [normAmp_real_smul _ (hp j), mul_comm E Q]
      exact mul_le_mul hz (hE j) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc, Q]

/-- Compare the complete installed reader array at its central dates
with the ideal array on the actual member. -/
theorem stationReaderAlignment {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S) :
    ∃ K ≥ (1 : ℝ), ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H}
    {w : Field x} {N : ℕ} {k : Scale N} {A : Slots P k} {L C : ℝ}
    {T : PilotPlan w P N L C} (D : Reader w S A T), 0 < L →
    let a := fun (θ : P.box) i s => (P.right θ.val θ.property).f (A.rowSample θ i s)
    ∀ {M R : ℝ}, (∀ θ, stationBoundedAxesOn N b M (a θ)) → StationVaryArray S P N R a →
    ∀ (r : Record), r ∈ T.records → ∀ β : P.box,
    let f := fun j : AxisIndex A.layout.Ports => a β j.1 j.2
    let g := stationRowReaderAxes D β r
    let δ := (Fintype.card (AxisIndex A.layout.Ports) : ℝ)*(K*D.approximationError) +
      R*N*‖(T.estimate r).val-β.val‖
    Shift (fun i => f (i,false)) (fun i => f (i,true)) ∧ (∀ j, Amplitude (g j)) ∧
      stationSynthesisBound f M ∧ stationSynthesisBound (g-f) δ ∧ stationSynthesisBound g (M+δ) := by
  classical
  obtain ⟨K, hK, hTransport⟩ := stationPrior_transport hF
  refine ⟨K, hK, ?_⟩
  intro χ b H P w N k A L C T D hL a M R hIdeal hVary r hr β f g δ
  let row (p : A.layout.Ports) : QG.Canonical.StationRows.Group k A.layout.rows :=
    (p.2.1,p.2.2,p.1.1)
  let date (p : A.layout.Ports) (_ : Bool) := D.date r (row p)
  have hDate (p : A.layout.Ports) (s : Bool) : date p s ∈ Icc 0 P.time :=
    Ioo_subset_Icc_self (stationReader_inside D r hr (row p))
  let transported (j : AxisIndex A.layout.Ports) :=
    stationVaryReturn S (P.z (T.estimate r).val) (P.z β.val) (date j.1 j.2)
      (a (T.estimate r) j.1 j.2)
  have hfShift : Shift (fun i => f (i,false)) (fun i => f (i,true)) := (hIdeal β).1
  have hf := stationAxis_valid hfShift
  have hPred : ∀ j : AxisIndex A.layout.Ports, Amplitude (a (T.estimate r) j.1 j.2) :=
    stationAxis_valid (f := fun j : AxisIndex A.layout.Ports => a (T.estimate r) j.1 j.2)
      (hIdeal (T.estimate r)).1
  have hTransported (j : AxisIndex A.layout.Ports) : Amplitude (transported j) :=
    boundedReal_amp (stationVaryReturn.bounded S _ _ _) (hPred j)
  have hg (j : AxisIndex A.layout.Ports) : Amplitude (g j) := by
    change Amplitude ((S [(P.z β.val,D.date r (row j.1)+0)]).inverse
      (dilate L⁻¹ (axis (D.frame r (row j.1)) j)))
    exact boundedReal_amp (S [(P.z β.val,D.date r (row j.1)+0)]).continuous.2
      (dilate_valid (inv_pos.mpr hL) (stationAxis_valid (D.frame r (row j.1)).skew j))
  have hAxis (j : AxisIndex A.layout.Ports) :
      normAmp (g j - transported j) ≤ K*D.approximationError := by
    let p : AxisIndex ↥(A.layout.group (row j.1)) :=
      (⟨j.1, (A.layout.mem_group _ _).2 ⟨rfl,rfl,rfl⟩⟩, j.2)
    have hInv (u : Amp) (hu : Amplitude u) :
        normAmp ((S [(P.z β.val,D.date r (row j.1)+0)]).inverse u) ≤ K * normAmp u := by
      simpa only [add_zero] using
        ((((hTransport (P := P) β).1 _ (hDate j.1 j.2)).1.2 u hu).2)
    have h := stationReaderGroup_change D hL r hr (row j.1) β 0 (zero_le_one.trans hK) hInv p
    rw [← stationRowReaderAxes_group D β r (row j.1) p] at h
    simpa only [p, g, transported, stationVaryReturn, date, add_zero,
      Function.comp_apply, stationEquatorialReaderAxis, a] using h
  have hApprox := readerSynthesis_of_axisBounds (p := g-transported)
    (fun j => amplitude_sub (hg j) (hTransported j)) hAxis
  have hChange :
      stationSynthesisBound (transported-f) (R*N*‖(T.estimate r).val-β.val‖) := by
    intro z
    simpa only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, Fintype.sum_prod_type,
      transported, f] using hVary (T.estimate r) β date hDate (fun i s => z (i,s))
  have hGap : stationSynthesisBound (g-f) δ := by
    rw [show g-f = (g-transported)+(transported-f) by abel]
    exact readerSynthesis_add (fun j => amplitude_sub (hg j) (hTransported j))
      (fun j => amplitude_sub (hTransported j) (hf j)) hApprox hChange
  have hSize : stationSynthesisBound f M := (hIdeal β).synthesisBound
  refine ⟨hfShift, hg, hSize, hGap, ?_⟩
  rw [show g = f+(g-f) by abel]
  exact readerSynthesis_add hf (fun j => amplitude_sub (hg j) (hf j)) hSize hGap

end QG.Scalar.Measurements.Stations
