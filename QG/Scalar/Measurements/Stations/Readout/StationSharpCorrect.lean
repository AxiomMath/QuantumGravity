import QG.Scalar.Measurements.Stations.Readout.StationSharpOutput
import QG.Scalar.Measurements.Stations.Writing.StationCountCorrect

/-! Compare the full sharp word with a corrected unitary and keep all
writer number labels for the decoder. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory Set
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record groupAt)

open private stationHilbertSchmidt_nonneg from QG.Scalar.Measurements.Stations.Readout.StationRowIdeal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

/-- The Hilbert–Schmidt bound transfers to the whole bare unit ball. The
same unitary implements the desired reader axes even on every unbounded
writer number column used to identify decoder matrix units. -/
theorem stationSharpCorrect {a : ℕ} (ha : 14 ≤ a) :
    ∃ H₀ ≥ (1:ℝ), ∀ {c : Constants} {x : Realized c} {w : Field x}
      {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
      {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
      {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
      {T : PilotPlan w P N L C} {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
      {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y),
    k.level = a →
    ∀ (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis),
    x.θ.boundary = sh.boundary sectors basis →
    ∀ (M : Mask) (r : Record) (hr : r ∈ T.records)
      {κ : Type} [Fintype κ] (f : AxisIndex κ → Amp),
    Shift (fun j => f (j,false)) (fun j => f (j,true)) →
    (∀ j, f (j,true) = Complex.I • f (j,false)) →
    ∀ (u : Matrix (AxisIndex κ) (AxisIndex k.Ports) ℝ)
      (v : Matrix (AxisIndex κ) (AxisIndex A.layout.Ports) ℝ),
    (∀ j, stationRowWriterAxes (W β) j =ᵐ[volume] ∑ p, u p j • f p) →
    (∀ j, stationRowReaderAxes D β r j =ᵐ[volume] ∑ p, v p j • f p) →
    let α := k.Ports ⊕ (κ ⊕ A.layout.Ports)
    let X := stationStockAxes (fun j : κ => (Sum.inr (.inl j) : α))
    let Z₀ := stationStockAxes (fun j : k.Ports => (Sum.inl j : α))
    let Z₁ := stationStockAxes (fun j : A.layout.Ports => (Sum.inr (.inr j) : α))
    let groups := List.ofFn (fun j : Fin k.s => j)
    let l := stationEnabledRows D M r hr
    let product := stationRowExchangeWord X Z₀ u (fun j => groupAt k j none) groups *
      stationRowExchangeWord X Z₁ v A.layout.group l
    let T₁ := stationEquipmentColumns A.layout.Ports A.layout.Keys
      (StationRows.Group k A.layout.rows) (StationReaderSlot T.records)
    letI : DecidableEq α := Classical.decEq α
    ∀ (Q K G : Matrix (AxisIndex α) (AxisIndex α) ℝ),
      Gᵀ = G → (-4:ℝ) • (G * symplecticMatrix α) = -K → NormedSpace.exp K * Q = product →
    ∃ (V : Unitary Y Y) (H₁ : Hilbert) (J : Split B.readLab.equipment H₁ Y)
      (T₀ : (α → ℕ) → Iso B.idle Y) (R : AxisIndex α → Module.End ℂ Y.E),
      (∀ z ∈ B.inputs, ‖V z - B.received M r hr z‖ ≤ H₀ * stationHilbertSchmidt G) ∧
      (∀ z, J.left.pull z = B.J₁.left.pull (B.readLab.split.right.pull z)) ∧
      (∀ n z, T₀ (Sum.elim n (fun _ => 0)) z = B.number n z) ∧
      (∀ m n, m ≠ n → ∀ x y, ⟪T₀ m x,T₀ n y⟫_ℂ = 0) ∧
      (∀ n z, B.terminalProjection M r hr (V (B.number n z)) = V (B.number n z)) ∧
      StationMomentLadder (fun n => T₀ n) R ∧
      ∀ j ∈ l, StationCountAxes T₁ J (A.layout.group j) (stationMomentCore (fun n => T₀ n))
        R V (Q * stationRowRestrict Z₁ (fun p : ↥(A.layout.group j) => p.val)) := by
  obtain ⟨H₀,hH,hCorrect⟩ := stationMomentStockCorrection ha
  refine ⟨H₀,hH,?_⟩
  intro c x w e b χ H P S N k C₅ L C A E T D W β Y B hLevel sh sectors basis hx M r hr
    κ _ f hf hI u v hu hv α X Z₀ Z₁ groups l product T₁ Q K G hG hGen hExp
  let _ : DecidableEq α := Classical.decEq α
  let b' (z : k.Codewords) := (Sum.elim (fun j => some (z j)) (fun _ => none) : α → Option Bit)
  obtain ⟨hb,T₀,H₁,J,hJ,ho,hFlag,hAxes,hNum,hInput⟩ :=
    B.outputAxes sh sectors basis hx M r hr f hf hI u v hu hv
  let q := (Sum.elim (fun _ => some (default : Bit)) (fun _ => none) : α → Option Bit)
  have hq (z : k.Codewords) (i : α) : (q i).isSome = (b' z i).isSome := by cases i <;> rfl
  obtain ⟨R,U,hR,hBound,hFix,hTest⟩ := hCorrect T₀ ho K G hG hGen q
  let V := U.trans (B.received M r hr)
  refine ⟨V,H₁,J,T₀,R,?_,hJ,hNum,ho,?_,hR,?_⟩
  · intro z hz
    obtain ⟨hz,v,hz'⟩ := (hInput z).mp hz
    have hEq : z = stationMomentBare (fun n => T₀ n) a b' v := by rw [← hLevel]; exact hz'
    have h := hBound b' hb hq v
    change ‖B.received M r hr (U z) - B.received M r hr z‖ ≤ _
    rw [← map_sub,LinearIsometryEquiv.norm_map,hEq]
    refine h.trans ?_
    rw [← hEq]
    exact mul_le_of_le_one_right
      (mul_nonneg (zero_le_one.trans hH) (stationHilbertSchmidt_nonneg G)) hz
  · intro n z
    rw [← hNum]
    exact hFix _ (B.received M r hr) hFlag _ _
  · intro j hj
    apply ((hAxes R hR).2 j hj).correct U (NormedSpace.exp K) hTest
    rw [← Matrix.mul_assoc,hExp]

end QG.Scalar.Measurements.Stations
