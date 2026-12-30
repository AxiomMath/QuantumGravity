import QG.Scalar.Measurements.Stations.Writing.StationWriterBand
import QG.Scalar.Measurements.Stations.Writing.StationAppliedCut

/-! Interval integrability of the common and isolated writer insertions. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Canonical
open QG.Canonical.Stations QG.Canonical.StationFlags QG.Boson
open scoped Classical InnerProductSpace Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 2600000

open Filter Set
open QG.ScalarModel.Stations (groupAt)
open scoped Topology
open private StationSharpRows.cut_local from QG.Scalar.Measurements.Stations.Writing.StationWriterBand
open private tendsto_unitary_symm_apply from QG.Scalar.Fields.Operators.StrongUnitaryComparison

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)
variable (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)
/-- Both conjugated moving cuts are strongly continuous on the pulse interval. -/
theorem writerIntegral {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (U : Fin k.s → ℝ → Unitary Y Y)
    (hu : ∀ i, StationSolution (B.writeDrive sh sectors basis hx i) 0 (U i))
    (V : ℝ → Unitary Y Y)
    (hv : StationSolution (fun t => ∑ i, B.writeDrive sh sectors basis hx i t) 0 V) (z : Y.E) :
    let σ := (W β).σ
    let h := (W β).h
    let H := B.movingCut sh sectors basis hx
    IntervalIntegrable (fun s => deriv h s • pullOp (V (2*σ+s)) (∑ i, H i s) z) volume (-σ) σ ∧
      ∀ i, IntervalIntegrable (fun s => deriv h s • pullOp (U i (2*σ+s)) (H i s) z) volume (-σ) σ := by
  intro σ h H
  have hp := (W β).length.2.2.1
  have hOrder : -σ ≤ σ := by linarith only [hp.1]
  have hDeriv : Continuous (deriv h) := ((hp.2.1 2).deriv' (n := 1)).continuous
  have hDate : MapsTo (fun s : ℝ => 2*σ+s) (Icc (-σ) σ) (Icc 0 P.time) := by
    intro s hs
    exact ⟨by linarith only [hs.1, hp.1], by linarith only [hs.2, (W β).length.2.2.2]⟩
  have hCut (i : Fin k.s) :
      (∀ s, ‖H i s‖ ≤ 1) ∧ ∀ v, ContinuousOn (fun s => H i s v) (Icc (-σ) σ) := by
    let p := groupAt k i none
    let g := returnedGroup w S (P.z β.val) L (2*σ) (W β).T p
    let R := B.writeReturn sh sectors basis hx i
    have hShift (s : ℝ) : 2*σ+s-2*(W β).σ = s := by
      change 2*σ+s-2*σ = s
      ring
    let R' (s : ℝ) : Return B.writeLab (W β).T p (fun _ => g s) :=
      { identify := (R (2*σ+s)).identify
        equipment := (R (2*σ+s)).equipment
        axes := by simpa only [g, R, hShift] using (R (2*σ+s)).axes }
    have hReturn := stationReturnContinuous hΦ β B.scale (2*σ) (W β).T p
      (B.writeExchange i).cut R (fun s => StationSharpRows.cut_local B i (R s))
    have hOn (v : B.writeLab.H.E) :
        ContinuousOn (fun s => pullOp (R' s).identify (B.writeExchange i).cut v) (Icc (-σ) σ) :=
      (hReturn v).comp (continuous_const.add continuous_id).continuousOn hDate
    have hWaited := stationAppliedCut B.J₀ R' (B.writeExchange i).cut L 0 (2*σ) σ
      (B.writeExchange i).cutSelf (B.writeExchange i).cutBound hOn
    exact ⟨fun s => (hWaited.1 s).2, hWaited.2⟩
  have hSumNorm (s : ℝ) : ‖∑ i, H i s‖ ≤ (k.s : ℝ) := by
    calc
      _ ≤ ∑ i, ‖H i s‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin k.s, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hCut i).1 s
      _ = _ := by simp
  have hSumCont (v : Y.E) : ContinuousOn (fun s => (∑ i, H i s) v) (Icc (-σ) σ) := by
    simp only [sum_apply]
    exact continuousOn_finsetSum _ (fun i _ => (hCut i).2 v)
  have hIntegral (K : ℝ → Op Y) {M : ℝ} (hK : ∀ s, ‖K s‖ ≤ M)
      (hKCont : ∀ v, ContinuousOn (fun s => K s v) (Icc (-σ) σ))
      (U' : ℝ → Unitary Y Y) (hU' : ∀ v, Continuous (fun s => U' s v)) :
      IntervalIntegrable (fun s => deriv h s • pullOp (U' (2*σ+s)) (K s) z) volume (-σ) σ := by
    have hPulled : ContinuousOn (fun s => pullOp (U' (2*σ+s)) (K s) z) (Icc (-σ) σ) := by
      intro s hs
      have hForward (v : Y.E) :
          Tendsto (fun r => U' (2*σ+r) v) (𝓝[Icc (-σ) σ] s) (𝓝 (U' (2*σ+s) v)) :=
        ((hU' v).comp (continuous_const.add continuous_id)).continuousAt.continuousWithinAt.tendsto
      have hReached : Tendsto (fun r => K r (U' (2*σ+r) z)) (𝓝[Icc (-σ) σ] s)
          (𝓝 (K s (U' (2*σ+s) z))) :=
        Scattering.tendsto_apply_of_uniform_bound hK (hForward z)
          ((hKCont (U' (2*σ+s) z)) s hs).tendsto
      exact unitary_tendsto_apply (tendsto_unitary_symm_apply hForward) hReached
    exact (hDeriv.continuousOn.smul hPulled).intervalIntegrable_of_Icc hOrder
  refine ⟨hIntegral _ hSumNorm hSumCont V ?_, fun i => hIntegral _ (hCut i).1 (hCut i).2 (U i) ?_⟩
  · exact fun v => continuous_iff_continuousAt.mpr (fun s => (hv.2 s v).continuousAt)
  · exact fun v => continuous_iff_continuousAt.mpr (fun s => ((hu i).2 s v).continuousAt)

end StationSharpRows

end QG.Scalar.Measurements.Stations
