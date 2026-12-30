import QG.Scalar.Measurements.Stations.Readout.StationReaderAlignment
import QG.Scalar.Measurements.Stations.Variation.StationVaryInitial
import QG.Scalar.Measurements.Stations.Readout.StationReturnFrame

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson
open QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H} {S : History → Tangent}
    {N : ℕ} {k : Scale N} {A : Slots P k} {L C : ℝ} {T : PilotPlan w P N L C}

open Set Filter MeasureTheory
open scoped Classical
open QG.Scalar.Geometry.DifferenceProof (normCongr)
open private boundedReal_amp from QG.Scalar.Geometry.Flow.Composition
open private readerSynthesis_add readerSynthesis_of_axisBounds from
  QG.Scalar.Measurements.Stations.Readout.StationReaderAlignment

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Bound the difference of the ideal arrays at zero time. -/
theorem stationIdealAlignment (hS : Canonical.Linearizes e S)
    (hs : ∀ θ : P.box, xNorm 6 (energyData c (P.z θ.val)) < e.small)
    {ι : Type} [Fintype ι] {M R : ℝ} {a : P.box → ι → Bool → Amp}
    (h : ∀ θ, stationBoundedAxesOn N b M (a θ)) (hv : StationVaryArray S P N R a) (θ φ : P.box) :
    let f := fun (u : P.box) (j : AxisIndex ι) => a u j.1 j.2
    stationSynthesisBound (f θ - f φ) (R*N*‖θ.val-φ.val‖) := by
  classical
  intro f z
  let transport := stationVaryReturn S (P.z θ.val) (P.z φ.val) 0
  have hf : ∀ j, Amplitude (f θ j) := stationAxis_valid (h θ).1
  have hInitial (j : AxisIndex ι) : transport (f θ j) =ᵐ[volume] f θ j := by
    let U := S [(P.z θ.val,0)]
    have hDirect := (stationVary_initial hS (hs θ) (hf j)).1
    have hInv := (stationVary_initial hS (hs φ) (boundedReal_amp U.continuous.1 (hf j))).2
    exact hInv.trans hDirect
  have hSum : (∑ j, z j • (transport (f θ j) - f φ j)) =ᵐ[volume]
      ∑ j, z j • ((f θ-f φ) j) := by
    filter_upwards [eventually_all.2 hInitial] with y hy
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, hy]
  have hTime : (0:ℝ) ∈ Icc 0 P.time := ⟨le_rfl, P.future.1.le⟩
  rw [← normCongr hSum]
  simpa only [smul_sub, Finset.sum_sub_distrib, Fintype.sum_prod_type, transport, f] using
    hv θ φ (fun _ _ => 0) (fun _ _ => hTime) (fun i s => z (i,s))

/-- Compare the full installed writers on two members of the prior. -/
theorem stationWriterAlignment {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S)
    (hS : Canonical.Linearizes e S) :
    ∃ K ≥ (1 : ℝ), ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H}
    {w : Field x} {N : ℕ} {k : Scale N} {A : Slots P k} {L C : ℝ}
    {C₅ : Encoder} {E : Code k C₅} (W : ∀ θ, Writer w S P A E θ L C), 0 < L →
    (∀ θ : P.box, xNorm 6 (energyData c (P.z θ.val)) < e.small) →
    let a := fun (θ : P.box) i s => (P.right θ.val θ.property).f (A.sample θ i s)
    ∀ {M R : ℝ}, (∀ θ, stationBoundedAxesOn N b M (a θ)) → StationVaryArray S P N R a →
    ∀ θ φ : P.box,
    let f := fun u => stationRowWriterAxes (W u)
    let δ := fun u => (Fintype.card (AxisIndex k.Ports) : ℝ)*(K*(W u).approximationError)
    Shift (fun i => f θ (i,false)) (fun i => f θ (i,true)) ∧
      stationSynthesisBound (f θ) (M + δ θ) ∧
      stationSynthesisBound (f θ - f φ) (δ θ + R*N*‖θ.val-φ.val‖ + δ φ) := by
  classical
  obtain ⟨K, hK, hTransport⟩ := stationPrior_transport hF
  refine ⟨K, hK, ?_⟩
  intro χ b H P w N k A L C C₅ E W hL hs a M R hIdeal hVary θ φ f δ
  let ideal (u : P.box) (j : AxisIndex k.Ports) := a u j.1 j.2
  have hIdealValid (u : P.box) : ∀ j, Amplitude (ideal u j) :=
    stationAxis_valid (hIdeal u).1
  have hShift (u : P.box) : Shift (fun i => f u (i,false)) (fun i => f u (i,true)) := by
    have h := stationReturnedGroup_shift S (P.z u.val) hL (2*(W u).σ) (W u).T Finset.univ
    refine ⟨fun i => h.1 ⟨i, Finset.mem_univ i⟩, fun i j => ?_⟩
    by_cases he : i = j <;>
      simpa only [f, stationRowWriterAxes, returnedGroup, Subtype.ext_iff, he, ite_true, ite_false] using
        h.2 ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩
  have hf (u : P.box) : ∀ j, Amplitude (f u j) := stationAxis_valid (hShift u)
  have hAxis (u : P.box) (j : AxisIndex k.Ports) :
      normAmp (f u j - ideal u j) ≤ K*(W u).approximationError := by
    let U := S [(P.z u.val,2*(W u).σ)]
    have hInv (p : Amp) (hp : Amplitude p) : normAmp (U.inverse p) ≤ K*normAmp p :=
      ((((hTransport (P := P) u).1 _ (Ioo_subset_Icc_self (stationWriter_inside (W u)))).1.2 p hp).2)
    have he := ((W u).installed.2.1 j).2.2.2
    rw [(W u).central j.1 j.2] at he
    simpa only [f, ideal, stationRowWriterAxes, add_zero, U] using
      stationReturnedAxis_error U hL (zero_le_one.trans hK) hInv
        (stationAxis_valid (W u).T.skew j) (hIdealValid u j) he
  have hErr (u : P.box) : stationSynthesisBound (f u-ideal u) (δ u) :=
    readerSynthesis_of_axisBounds
      (fun j => amplitude_sub (hf u j) (hIdealValid u j)) (hAxis u)
  have hReverse : stationSynthesisBound (ideal φ-f φ) (δ φ) := by
    apply readerSynthesis_of_axisBounds (fun j => amplitude_sub (hIdealValid φ j) (hf φ j))
    intro j
    rw [← ampLp_norm (amplitude_sub (hIdealValid φ j) (hf φ j)),
      ampLp_sub (hIdealValid φ j) (hf φ j), norm_sub_rev,
      ← ampLp_sub (hf φ j) (hIdealValid φ j), ampLp_norm (amplitude_sub (hf φ j) (hIdealValid φ j))]
    exact hAxis φ j
  refine ⟨hShift θ, ?_, ?_⟩
  · rw [show f θ = ideal θ+(f θ-ideal θ) by abel]
    exact readerSynthesis_add (hIdealValid θ)
      (fun j => amplitude_sub (hf θ j) (hIdealValid θ j)) (hIdeal θ).synthesisBound (hErr θ)
  · have hBetween : stationSynthesisBound (ideal θ-ideal φ) (R*N*‖θ.val-φ.val‖) :=
      stationIdealAlignment hS hs hIdeal hVary θ φ
    have hFirst := readerSynthesis_add (p := f θ-ideal θ) (q := ideal θ-ideal φ)
      (fun j => amplitude_sub (hf θ j) (hIdealValid θ j))
      (fun j => amplitude_sub (hIdealValid θ j) (hIdealValid φ j)) (hErr θ) hBetween
    have hFirstValid (j : AxisIndex k.Ports) :
        Amplitude (((f θ-ideal θ)+(ideal θ-ideal φ)) j) :=
      amplitude_add (amplitude_sub (hf θ j) (hIdealValid θ j))
        (amplitude_sub (hIdealValid θ j) (hIdealValid φ j))
    rw [show f θ-f φ = ((f θ-ideal θ)+(ideal θ-ideal φ))+(ideal φ-f φ) by abel]
    exact readerSynthesis_add hFirstValid
      (fun j => amplitude_sub (hIdealValid φ j) (hf φ j)) hFirst hReverse

end QG.Scalar.Measurements.Stations
