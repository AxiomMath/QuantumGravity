import QG.Scalar.Measurements.Stations.Readout.StationSharpChart
import QG.Scalar.Measurements.Stations.Readout.StationReaderAlignment
import QG.Scalar.Measurements.Stations.Pulses.StationPhysicalSynthesis

/-! A common chart for the literal returns and their ideal station arrays. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson QG.Canonical QG.Canonical.Stations
open QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record)
open MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

open private readerSynthesis_add readerSynthesis_of_axisBounds
  from QG.Scalar.Measurements.Stations.Readout.StationReaderAlignment

/-- The writer and fitted reader lists share a normalized chart at the stated error. -/
theorem stationSharpLists {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S) :
    ∃ K ≥ (1:ℝ), ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H}
      {w : Field x} {N : ℕ} {k : Scale N} {A : Slots P k} {L C : ℝ}
      {T : PilotPlan w P N L C} {C₅ : Encoder} {E : Code k C₅}
      (D : Reader w S A T) (W : ∀ θ, Writer w S P A E θ L C), 0 < L →
    let h := fun (θ : P.box) i s => (P.right θ.val θ.property).f (A.rowSample θ i s)
    ∀ {G R : ℝ}, 0 ≤ G → (∀ θ, stationBoundedAxesOn N b G (h θ)) → StationVaryArray S P N R h →
    ∀ r ∈ T.records, ∀ β : P.box, ∀ {δ : ℝ}, 0 ≤ δ →
    (Fintype.card (AxisIndex k.Ports):ℝ)*(K*(W β).approximationError) ≤ δ →
    (Fintype.card (AxisIndex A.layout.Ports):ℝ)*(K*D.approximationError) +
      R*N*‖(T.estimate r).val-β.val‖ ≤ δ →
    ∃ (n : ℕ) (f : AxisIndex (Fin n) → Amp)
      (U H₀ : Matrix (AxisIndex (Fin n)) (AxisIndex k.Ports) ℝ)
      (V G₀ : Matrix (AxisIndex (Fin n)) (AxisIndex A.layout.Ports) ℝ),
      let M := Real.sqrt 2*(G+δ)
      Shift (fun j => f (j,false)) (fun j => f (j,true)) ∧
      (∀ j, f (j,true) = Complex.I • f (j,false)) ∧
      (∀ j, stationRowWriterAxes (W β) j =ᵐ[volume] ∑ p, U p j • f p) ∧
      (∀ j, stationRowReaderAxes D β r j =ᵐ[volume] ∑ p, V p j • f p) ∧
      symplecticAdjoint U * U = 1 ∧ symplecticAdjoint H₀ * H₀ = 1 ∧
      symplecticAdjoint G₀ * G₀ = 1 ∧
      (∀ g, let E := stationRowRestrict V (fun j : ↥(A.layout.group g) => j.val)
        symplecticAdjoint E * E = 1) ∧
      (∀ i s, A.layout.selected (fun j => G₀.col (j,s)) i = H₀.col (i,s)) ∧
      ‖U‖ ≤ M ∧ ‖H₀‖ ≤ M ∧ ‖V‖ ≤ M ∧ ‖G₀‖ ≤ M ∧
      ‖U-H₀‖ ≤ Real.sqrt 2*δ ∧ ‖V-G₀‖ ≤ Real.sqrt 2*δ := by
  obtain ⟨Kᵣ,hKᵣ,hReader⟩ := stationReaderAlignment hF
  obtain ⟨K𝓌,hK𝓌,hTransport⟩ := stationPrior_transport hF
  let K := max Kᵣ K𝓌
  have hK : 1 ≤ K := hKᵣ.trans (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro χ b H P w N k A L C T C₅ E D W hL h G R hG hIdeal hVary r hr β δ hδ hδW hδR
  let u := stationRowWriterAxes (W β)
  let a (j : AxisIndex k.Ports) := (P.right β.val β.property).f (A.sample β j.1 j.2)
  let v := stationRowReaderAxes D β r
  let b₀ (j : AxisIndex A.layout.Ports) := h β j.1 j.2
  have hIdealWriter : stationBoundedAxesOn N b G (fun i s => a (i,s)) :=
    stationArray_boundedAxes A β (hIdeal β)
  obtain ⟨hb,hv,hbSize,hvDiff,hvSize⟩ := hReader D hL hIdeal hVary r hr β
  have hu : Shift (fun i => u (i,false)) (fun i => u (i,true)) := by
    have h := stationReturnedGroup_shift S (P.z β.val) hL (2*(W β).σ) (W β).T Finset.univ
    refine ⟨fun i => h.1 ⟨i, Finset.mem_univ i⟩, fun i j => ?_⟩
    by_cases he : i = j <;>
      simpa only [u, stationRowWriterAxes, returnedGroup, Subtype.ext_iff, he, ite_true, ite_false] using
        h.2 ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩
  have haValid : ∀ j, Amplitude (a j) := stationAxis_valid hIdealWriter.1
  have huValid : ∀ j, Amplitude (u j) := stationAxis_valid hu
  have hAxis (j : AxisIndex k.Ports) :
      normAmp (u j - a j) ≤ K*(W β).approximationError := by
    let U := S [(P.z β.val,2*(W β).σ)]
    have hInv (p : Amp) (hp : Amplitude p) : normAmp (U.inverse p) ≤ K*normAmp p := by
      refine ((((hTransport (P := P) β).1 _
        (Set.Ioo_subset_Icc_self (stationWriter_inside (W β)))).1.2 p hp).2).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
    have he := ((W β).installed.2.1 j).2.2.2
    rw [(W β).central j.1 j.2] at he
    simpa only [u, a, stationRowWriterAxes, add_zero, U] using
      stationReturnedAxis_error U hL (zero_le_one.trans hK) hInv
        (stationAxis_valid (W β).T.skew j) (haValid j) he
  have huGap : stationSynthesisBound (u-a) δ :=
    (readerSynthesis_of_axisBounds (fun j => amplitude_sub (huValid j) (haValid j)) hAxis).enlarge hδW
  have haSize : stationSynthesisBound a G := hIdealWriter.synthesisBound
  have huSize : stationSynthesisBound u (G+δ) := by
    rw [show u = a+(u-a) by abel]
    exact readerSynthesis_add haValid (fun j => amplitude_sub (huValid j) (haValid j)) haSize huGap
  let g₀ : StationRows.Group k A.layout.rows :=
    (⟨0,k.usable.1⟩,0,⟨0,lt_of_le_of_lt (Nat.zero_le _) A.layout.larger⟩)
  have hApprox : 0 ≤ D.approximationError := ((D.setup r hr g₀).2.2.1).1.le
  have hLoss : (Fintype.card (AxisIndex A.layout.Ports):ℝ)*(Kᵣ*D.approximationError) ≤
      (Fintype.card (AxisIndex A.layout.Ports):ℝ)*(K*D.approximationError) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hApprox)
      (Nat.cast_nonneg _)
  have hReaderGap : (Fintype.card (AxisIndex A.layout.Ports):ℝ)*(Kᵣ*D.approximationError) +
      R*N*‖(T.estimate r).val-β.val‖ ≤ δ :=
    (add_le_add hLoss le_rfl).trans hδR
  have hRows (g : StationRows.Group k A.layout.rows) :
      Shift (fun i : ↥(A.layout.group g) => v (i.val,false))
        (fun i : ↥(A.layout.group g) => v (i.val,true)) := by
    have hEq (s : Bool) : (fun i : ↥(A.layout.group g) => v (i.val,s)) =
        fun i => returnedGroup w S (P.z β.val) L (D.date r g) (D.frame r g) (A.layout.group g) 0 (i,s) :=
      funext fun i => stationRowReaderAxes_group D β r g (i,s)
    rw [hEq false, hEq true]
    exact stationReturnedGroup_shift S (P.z β.val) hL (D.date r g) (D.frame r g) (A.layout.group g)
  exact stationSharpChart A.layout u a v b₀ hu hb hv hRows (stationEquatorialSelected_ae A β)
    (add_nonneg hG hδ) hδ huSize (haSize.enlarge (le_add_of_nonneg_right hδ))
    (hvSize.enlarge (add_le_add le_rfl hReaderGap)) (hbSize.enlarge (le_add_of_nonneg_right hδ))
    huGap (hvDiff.enlarge hReaderGap)

end QG.Scalar.Measurements.Stations
