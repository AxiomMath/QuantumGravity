import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainPhysicalWeyl
import QG.Oscillator.Displace

/-! Pointwise approximation of the bare right-factor comparison on a
finite prefix which also contains the actual travelling amplitude. -/

noncomputable section

open MeasureTheory
open scoped Classical
open QG.ScalarModel QG.Boson QG.Oscillator QG.Witness QG.Recognition
open QG.Approximation QG.Scalar.Laboratory

namespace QG.Scalar.Records

open private coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private cylinderVacuumEmbedding from QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding
open private vacuumSchwartz vacuumSchwartz_toLp from QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin

private theorem ordinaryReceiptSchwartzChart_coherent {H : Hilbert} {n : ℕ}
    (S : Sectors H) (b : WhiteBasis) (z : PhaseSpace n) :
    ordinaryReceiptSchwartzChart S b
      (((weightG 1 z : ℂ)⁻¹) • schwartzDisp 1 z.fst z.snd (vacuumSchwartz n)) =
        S.expVec (resetPlaneAmplitude b z) := by
  rw [← releaseCylinderEmbedding_coherent]
  apply congrArg (cylinderVacuumEmbedding S b n)
  change (((weightG 1 z : ℂ)⁻¹) • schwartzDisp 1 z.fst z.snd (vacuumSchwartz n)).toLp
      2 volume = _
  have hSmul : (((weightG 1 z : ℂ)⁻¹) • schwartzDisp 1 z.fst z.snd (vacuumSchwartz n)).toLp
      2 volume = ((weightG 1 z : ℂ)⁻¹) • (schwartzDisp 1 z.fst z.snd (vacuumSchwartz n)).toLp
      2 volume := (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_smul _ _
  rw [hSmul, schwartzDisp_toLp]
  change _ • weylCoord 1 z.fst z.snd (coordL2 (vacuumSchwartz n)) = _
  rw [vacuumSchwartz_toLp]
  rfl

/-- For each bare Hilbert vector, each valid travelling amplitude and every
positive accuracy, one finite right white prefix represents the travelling
Weyl exactly and supports a finite Schwartz approximation of that vector.
The left factors are arbitrary residual vectors. The prefix and rows are
pointwise choices. -/
theorem releasedTrain_exists_bare_schwartz_comparison {A H K : Hilbert}
    (P : Split A H K) (S : Sectors H) (a : Amp) (ha : Amplitude a)
    (bare : K.E) {η : ℝ} (hη : 0 < η) :
    ∃ (bTravel : WhiteBasis) (n : ℕ) (z : PhaseSpace n) (k : ℕ)
      (w : Fin k → A.E) (g : Fin k → SchwartzMap (Coord n) ℂ),
      resetPlaneAmplitude bTravel z =ᵐ[volume] a ∧
        ‖bare - ∑ j, P.pair (w j) (ordinaryReceiptSchwartzChart S bTravel (g j))‖ < η := by
  let v : ValidAmp → H.E := fun f => S.expVec f.val
  have hv : Total v := S.total
  let row : A.E × ValidAmp → K.E := fun p => P.pair p.1 (v p.2)
  have hRow : Total row := pair_total_of_total P (u := id) (v := v)
    ((totalSpan _).mpr (by simp)) hv
  have hB := (totalSpan _).mp hRow bare
  obtain ⟨out, hOut, hDist⟩ := Metric.mem_closure_iff.mp hB η hη
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hOut
  let k := d.support.card
  let e : Fin k ≃ ↥d.support := d.support.equivFin.symm
  let packets : Fin (k + 1) → Amp := Fin.cons a (fun j => (e j).val.2.val)
  have hPackets : ∀ j, Amplitude (packets j) := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa [packets] using ha
    · simpa [packets] using (e j).val.2.property
  obtain ⟨bTravel, n, z, _, hz⟩ := releasedTrain_exists_packet_white_prefix packets hPackets
  let g (j : Fin k) := ((weightG 1 (z j.succ) : ℂ)⁻¹) •
    schwartzDisp 1 (z j.succ).fst (z j.succ).snd (vacuumSchwartz n)
  let w (j : Fin k) := d (e j).val • (e j).val.1
  refine ⟨bTravel, n, z 0, k, w, g, ?_, ?_⟩
  · simpa [packets] using hz 0
  have hModel : (∑ j, P.pair (w j) (ordinaryReceiptSchwartzChart S bTravel (g j))) = out := by
    calc
      _ = ∑ j, d (e j).val • row (e j).val := by
        apply Finset.sum_congr rfl
        intro j _
        have hp : resetPlaneAmplitude bTravel (z j.succ) =ᵐ[volume] (e j).val.2.val := by
          simpa [packets] using hz j.succ
        rw [show g j = _ from rfl, ordinaryReceiptSchwartzChart_coherent,
          S.expVec_congr (resetPlaneAmplitude_valid bTravel (z j.succ)) (e j).val.2.property hp]
        unfold w row v
        exact (pairWith P (S.expVec (e j).val.2.val)).map_smul _ _
      _ = ∑ j : ↥d.support, d j.val • row j.val :=
        e.sum_comp (fun j => d j.val • row j.val)
      _ = out := (Finset.sum_coe_sort d.support (fun j => d j • row j)).trans hd
  rw [hModel, ← dist_eq_norm]
  exact hDist

end QG.Scalar.Records
