import QG.Scalar.Measurements.Stations.Readout.StationRowProgram
import QG.Scalar.Measurements.Stations.Readout.StationRowReaderGap
import QG.Scalar.Measurements.Stations.Pulses.StationOccupationPrefix
import QG.Scalar.Measurements.Stations.Pulses.StationQuadratic
import QG.Scalar.Measurements.Stations.Pulses.StationPortSign
import QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Canonical.StationFlags MeasureTheory
open QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record groupAt)
open scoped Classical Matrix Matrix.Norms.L2Operator
open private stationWriterGroups_disjoint stationReaderGroups_disjoint
  from QG.Scalar.Measurements.Stations.Pulses.StationOccupationPrefix
open private L2Limit_target_congr from QG.Scalar.Geometry.Flow.Composition
open private pulseSharpSharp from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem stationRowReaderProgram {M : ℝ} (hM : 1 ≤ M) :
    ∃ U ≥ M, ∃ F ≥ M, ∀ {c : Constants} {x : Realized c} {w : Field x} {N : ℕ} {k : Scale N}
      {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
      {P : Prior e χ b H} {S : History → Tangent} {C₅ : Encoder} {L C : ℝ}
      {A : Slots P k} {E : Code k C₅} {T : PilotPlan w P N L C},
    2*(k.level:ℝ)+1 ≤ M → ∀ (D : Reader w S A T) (W : ∀ θ, Writer w S P A E θ L C),
    0 < L → ∀ (mask : Mask) (r : Record) (hr : r ∈ T.records)
      (i : StationRows.Group k A.layout.rows) {lab : Apparatus x}
      {g : ℝ → AxisIndex ↥(A.layout.group i) → Amp} (Z : Central (w := w) lab g),
    (∀ j, Z.ambient (j,true) = Complex.I • Z.ambient (j,false)) →
    ∀ (u v : Matrix (AxisIndex (Fin Z.modes)) (AxisIndex k.Ports) ℝ)
      (a b₁ a' b' : Matrix (AxisIndex (Fin Z.modes)) (AxisIndex A.layout.Ports) ℝ)
      (Y Y' : Matrix (AxisIndex (Fin Z.modes)) (AxisIndex ↥(A.layout.group i)) ℝ),
    (∀ j p, let V := W (T.estimate r)
      returnedGroup w S (P.z (T.estimate r).val) L (2*V.σ) V.T (groupAt k j none) 0 p
        =ᵐ[volume] ∑ l, v l (p.1.val,p.2) • Z.ambient l) →
    (∀ j p, stationPredictionReaderAxes D r j p =ᵐ[volume] ∑ l, b' l (p.1.val,p.2) • Z.ambient l) →
    (∀ p, stationPredictionReaderAxes D r i p =ᵐ[volume] ∑ l, Y l p • Z.ambient l) →
    (∀ p, stationVelocity (D.quadratic r i) p =ᵐ[volume] ∑ l, Y' l p • Z.ambient l) →
    ∀ (j : ℕ), (stationEarlier D mask r hr i).length + 1 ≤ 2^j →
    symplecticAdjoint u * u = 1 → symplecticAdjoint v * v = 1 →
    symplecticAdjoint a * a = 1 → symplecticAdjoint a' * a' = 1 →
    ‖u‖ ≤ M → ‖v‖ ≤ M → ‖a‖ ≤ M → ‖b₁‖ ≤ M → ‖a'‖ ≤ M → ‖b'‖ ≤ M →
    ∀ {δ ν ω : ℝ}, ‖u-v‖ ≤ M*ν → ‖b₁-a‖ ≤ δ → ‖b'-a'‖ ≤ δ → ‖a-a'‖ ≤ M*ν →
    δ ≤ ν → (j:ℝ)*(2*U*δ) ≤ ν → ν ≤ 1/2 → 0 ≤ ω →
    ‖Z.position‖ ≤ M → ‖Y‖ ≤ M → ‖Z.position-Y‖ ≤ M*ν →
    ‖Z.velocity‖ ≤ M*ω → ‖Y'‖ ≤ M*ω → ‖Z.velocity-Y'‖ ≤ M*ω*ν →
    ∀ (b₀ : k.Ports → Bit),
    let α := k.Ports ⊕ (Fin Z.modes ⊕ A.layout.Ports)
    let q : α → Option Bit := Sum.elim (fun j => some (b₀ j)) (fun _ => none)
    let B := stationMomentWeight k.level q
    let X := stationStockAxes (fun j : Fin Z.modes => (Sum.inr (.inl j) : α))
    let Z₀ := fun j => stationStockAxes (fun p : ↥(groupAt k j none) => (Sum.inl p.val : α))
    let Z₁ := fun j => stationStockAxes (fun p : ↥(A.layout.group j) => (Sum.inr (.inr p.val) : α))
    let written := (List.ofFn (fun j : Fin k.s => j)).foldl
      (fun R j => let G := stationRowRestrict u (fun p : ↥(groupAt k j none) => p.val)
                  R + (Z₀ j-R*G)*symplecticAdjoint G) X
    let P₀ := (stationEarlier D mask r hr i).foldl
      (fun R j => let G := stationRowRestrict b₁ (fun p : ↥(A.layout.group j) => p.val)
                  R + (Z₁ j-R*G)*symplecticAdjoint G) written
    let P₁ := P₀ + (Z₁ i-P₀*Z.position)*symplecticAdjoint Z.position
    let gap := (P₀*Z.coefficient*P₀ᵀ*B).trace - (P₁*Z.coefficient*P₁ᵀ*B).trace
    let d := (Fintype.card ↥(A.layout.group i):ℝ)
    ‖P₀‖ ≤ F ∧ |gap| ≤ F*d*ω ∧ |stationReferenceReaderGap D W mask r i| ≤ F*d*ω ∧
      |gap - stationReferenceReaderGap D W mask r i| ≤ F*d*ω*ν := by
  obtain ⟨U, hU, F, hF, hProgram⟩ := stationRowProgram hM
  refine ⟨U, hU, F, hF, ?_⟩
  intro c x w N k e b χ H P S C₅ L C A E T hLevel D W hL mask r hr i lab g Z hZ
    u v a b₁ a' b' Y Y' hWriter hReader hY hY' j hLength huu hvv haa haa'
    hu hv ha hb₁ ha' hb' δ ν ω huv hb₁a hb'a' haaDiff hδ hj hν hω
    hPosition hYnorm hPositionDiff hVelocity hY'norm hVelocityDiff b₀ α q B X Z₀ Z₁
    written P₀ P₁ gap d
  let fieldPort (p : Fin Z.modes) : α := Sum.inr (.inl p)
  let writerPort (p : k.Ports) : α := Sum.inl p
  let readerPort (p : A.layout.Ports) : α := Sum.inr (.inr p)
  have hFieldPort : Function.Injective fieldPort :=
    fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
  have hWriterPort : Function.Injective writerPort := fun _ _ h => Sum.inl.inj h
  have hReaderPort : Function.Injective readerPort :=
    fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
  have hWeight {κ : Type} [Fintype κ] (bits : κ → Option Bit) :
      ‖stationMomentWeight k.level bits‖ ≤ M := by
    rw [stationMomentWeight, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (zero_le_one.trans hM)).2 fun p => ?_
    by_cases hp : (bits p.1).isSome
    · rw [ite_eq_left hp, Real.norm_of_nonneg (by positivity)]
      exact hLevel
    · rw [ite_eq_right hp, norm_one]
      exact hM
  have hB : ‖B‖ ≤ M := hWeight q
  have hWriterDisjoint : (List.ofFn (fun m : Fin k.s => m)).Pairwise
      (fun m n => Disjoint (groupAt k m none) (groupAt k n none)) :=
    List.pairwise_ofFn.mpr (fun _ _ h => stationWriterGroups_disjoint k h.ne)
  have hReaderDisjoint : (stationEarlier D mask r hr i).Pairwise
      (fun m n => Disjoint (A.layout.group m) (A.layout.group n)) :=
    (stationEarlier_pairwise D mask r hr i).imp
      (fun h => stationReaderGroups_disjoint A (fun he => h.ne (congrArg (D.date r) he)))
  have hStock : ‖Z₁ i‖ ≤ M :=
    (stationStockAxes_norm (fun p : ↥(A.layout.group i) => readerPort p.val)
      (fun _ _ h => Subtype.ext (hReaderPort h))).trans hM
  have hOne {κ : Type} {R : Matrix κ κ ℝ} {d₁ d₂ : DecidableEq κ}
      (h : R = @One.one _ (@Matrix.one κ ℝ d₁ _ _)) :
      R = @One.one _ (@Matrix.one κ ℝ d₂ _ _) :=
    h.trans (congrArg (fun dec => @One.one _ (@Matrix.one κ ℝ dec _ _))
      (Subsingleton.elim d₁ d₂))
  have hRows := hProgram (ι := ↥(A.layout.group i)) B fieldPort writerPort readerPort
    hFieldPort hWriterPort hReaderPort hB u v a b₁ a' b'
    (fun m : Fin k.s => groupAt k m none) (List.ofFn (fun m : Fin k.s => m))
    A.layout.group (stationEarlier D mask r hr i) j hWriterDisjoint hReaderDisjoint hLength
    (hOne huu) (hOne hvv) (hOne haa) (hOne haa') hu hv ha hb₁ ha' hb'
    huv hb₁a hb'a' haaDiff hδ hj hν
  let referenceGroup :=
    returnedGroup w S (P.z (T.estimate r).val) L (D.date r i) (D.frame r i) (A.layout.group i)
  let reference : Central (w := w) lab referenceGroup :=
    stationCentral w lab referenceGroup Z.ambient Z.symplectic Y Y' hY
      (fun p => L2Limit_target_congr ((D.quadratic r i).derivative p) (hY' p))
  let writer (m : Fin k.s) :
      Matrix (AxisIndex (Fin Z.modes)) (AxisIndex ↥(groupAt k m none)) ℝ :=
    stationRowRestrict v (fun p : ↥(groupAt k m none) => p.val)
  let reader (m : StationRows.Group k A.layout.rows) :
      Matrix (AxisIndex (Fin Z.modes)) (AxisIndex ↥(A.layout.group m)) ℝ :=
    stationRowRestrict b' (fun p : ↥(A.layout.group m) => p.val)
  have hShift : Shift (fun p => referenceGroup 0 (p,false)) (fun p => referenceGroup 0 (p,true)) :=
    stationReturnedGroup_shift S (P.z (T.estimate r).val) hL (D.date r i)
      (D.frame r i) (A.layout.group i)
  have hPresent : reader i = Y := by
    have hSharp : symplecticAdjoint (reader i) = symplecticAdjoint Y := by
      ext p m
      exact (stationReturnedCoeff_matrix Z.symplectic hShift (reader i) (hReader i) m p).symm.trans
        (stationReturnedCoeff_matrix Z.symplectic hShift Y hY m p)
    simpa only [pulseSharpSharp] using congrArg symplecticAdjoint hSharp
  let written' : Matrix (AxisIndex α) (AxisIndex (Fin Z.modes)) ℝ :=
    (List.ofFn (fun m : Fin k.s => m)).foldl
      (fun R m => R + (Z₀ m-R*writer m)*symplecticAdjoint (writer m)) X
  let Q₀ : Matrix (AxisIndex α) (AxisIndex (Fin Z.modes)) ℝ :=
    (stationEarlier D mask r hr i).foldl
      (fun R m => R + (Z₁ m-R*reader m)*symplecticAdjoint (reader m)) written'
  let K := stationPulseCoefficient (stationPulseJet Y Y')
  have hGap := stationRowReaderGap D W hL mask r hr i reference hZ writer reader hWriter hReader b₀
  change stationReferenceReaderGap D W mask r i =
    (Q₀*K*Q₀ᵀ*B).trace -
      ((Q₀ + (Z₁ i-Q₀*reader i)*symplecticAdjoint (reader i))*K*
        (Q₀ + (Z₁ i-Q₀*reader i)*symplecticAdjoint (reader i))ᵀ*B).trace at hGap
  rw [hPresent] at hGap
  rw [hGap]
  exact ⟨hRows.1, hRows.2.2.2 (Z₁ i) Z.position Y Z.velocity Y' hω hStock hPosition hYnorm
    hPositionDiff hVelocity hY'norm hVelocityDiff⟩

end QG.Scalar.Measurements.Stations
