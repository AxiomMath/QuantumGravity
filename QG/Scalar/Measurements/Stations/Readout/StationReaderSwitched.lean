import QG.Scalar.Measurements.Stations.Readout.StationReaderTelescope
import QG.Scalar.Measurements.Stations.Pulses.StationPulseReader
import QG.Scalar.Measurements.Stations.Pulses.StationPulseUniform
import QG.Scalar.Measurements.Stations.Readout.StationReaderGap

/-! Completed error for the full ordinary reader on the actual sharp written space. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record groupAt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

/-- Constants precede the physical trial, mask and record. The sharp reference
uses every enabled predecessor in the same field as the writer. -/
theorem stationReaderSwitched {n : ℕ} (hn : 14 ≤ n) {m : ℝ} (hm : 0 ≤ m)
    (hM : 1 ≤ Real.sqrt 2*m) (hN : 2*(n:ℝ)+1 ≤ Real.sqrt 2*m) :
    let M := Real.sqrt 2*m
    ∃ U ≥ M, ∃ L₀ ≥ M, ∃ K ≥ (1:ℝ),
    ∀ {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
      {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H} {S : History → Tangent}
      {N : ℕ} {k : Scale N} {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
      {T : PilotPlan w P N L C} {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
      {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y),
    k.level = n → ∀ (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
      (hx : x.θ.boundary = sh.boundary sectors basis) (mask : Mask) (r : Record) (hr : r ∈ T.records)
      (V : ℝ → Unitary Y Y), StationSolution (B.readerDrive sh sectors basis hx mask r) T.finish V →
    let d := (k.cols:ℝ)
    L₀+1 ≤ C → ∀ {ω ε δ ν : ℝ}, 0 ≤ ω → 0 ≤ ε → ε ≤ 1 → 1 ≤ d*ε^2 →
      D.σ*ω*d ≤ M → L₀*(ω*D.σ) ≤ 1 → 8*L₀^3*(L₀*(ω*D.σ)) ≤ 1/2 →
      0 ≤ δ → Real.sqrt 2*δ ≤ ν → 0 ≤ ν → ν ≤ 1/2 → ν ≤ ε →
    ∀ j : ℕ, Fintype.card (StationRows.Group k A.layout.rows) + 1 ≤ 2^j →
      (j:ℝ)*(2*U*(Real.sqrt 2*δ)) ≤ ν →
    ∀ (a a' : AxisIndex A.layout.Ports → Amp),
    (∀ i, rowEnabled T D.date D.allow mask r i →
      let g := returnedGroup w S (P.z β.val) L (D.date r i) (D.frame r i) (A.layout.group i)
      StationPulseTaylor g D.σ ω m ∧
      StationRowSynthesis (stationRowWriterAxes (W β)) (stationRowWriterAxes (W (T.estimate r)))
        a (stationRowReaderAxes D β r) a' (stationRowReaderAxes D (T.estimate r) r)
        g (stationPredictionReaderAxes D r i) (stationVelocity (D.quadratic r i)) m ω δ ν) →
    ∃ q : ℂ, ‖q‖ = 1 ∧ ∀ v ∈ B.inputs,
      ‖V P.time (B.written v) - q • B.received mask r hr v‖ ≤
        ((stationEnabledRows D mask r hr).length:ℝ)*(K*ε^3) := by
  intro M
  obtain ⟨U,hU,L₀,hL₀,K,hK,hPulse⟩ := stationPulseReader hn hm hM hN
  refine ⟨U,hU,L₀,hL₀,80000*K+7200*K^2,?_,?_⟩
  · linarith only [hK,sq_nonneg K]
  intro c x w e b χ H P S N k C₅ L C A E T D W β Y B hLevel sh sectors basis hx
    mask r hr V hV d hC ω ε δ ν hω hε hSmall hSize hScale hρ hClose hδ hδν hν hHalf
    hνε j hCount hLog a a' hRows
  have hd : 1 ≤ d := Nat.one_le_cast.mpr k.usable.2.2.2
  have hd₀ := zero_le_one.trans hd
  have hCap : L₀*d ≤ (⌊C*k.cols⌋₊:ℝ) := by
    have hf : C*d < (⌊C*k.cols⌋₊:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hf,mul_le_mul_of_nonneg_right hC hd₀,hd]
  apply B.readerTelescope sh sectors basis hx mask r hr V hV
  intro i hi
  have hCard : ((A.layout.group i).card:ℝ) ≤ M*d := by
    rw [← Fintype.card_coe, stationReaderGroup_card]
    exact le_mul_of_one_le_left hd₀ hM
  have hLength : (stationEarlier D mask r hr i).length + 1 ≤ 2^j := by
    have hnd : (stationEarlier D mask r hr i).Nodup :=
      (stationEarlier_pairwise D mask r hr i).imp fun h he => h.ne (congrArg (D.date r) he)
    rw [← List.toFinset_card_of_nodup hnd]
    exact (Nat.add_le_add_right (Finset.card_le_univ _) 1).trans hCount
  obtain ⟨S',hStart,hDeriv⟩ := B.readerLocal_derivative sh sectors basis hx mask r V hV hr i hi
  obtain ⟨hTaylor,hSyn⟩ := hRows i hi
  obtain ⟨hF,hVariation⟩ := hPulse B hLevel sh sectors basis hx mask r hr i S'
    hd hω hε hSmall hSize hScale hρ hClose hCard hCap hδ hδν hν hHalf hνε j hLength hLog a a'
    hTaylor hSyn
  have hNorm : ∀ u ∈ B.before mask r hr i '' B.inputs, ‖u‖ ≤ 1 := by
    rintro _ ⟨v,hv,rfl⟩
    rw [LinearIsometryEquiv.norm_map]
    exact hv.1
  obtain ⟨_,q,hq,_,hStep⟩ := stationPulseUniform D.pulseLaw hF _
    (StationSharpRows.readerLocal D V r i) hStart hDeriv _ ∅ hNorm (zero_le_one.trans hK)
    hε hSmall hVariation
  exact ⟨q,hq,fun v hv => (hStep v hv).1⟩

end QG.Scalar.Measurements.Stations
