import QG.Scalar.Measurements.Stations.Readout.StationSharpCorrect
import QG.Scalar.Measurements.Stations.Writing.StationCountSelected
import QG.Scalar.Measurements.Stations.Readout.StationRowIdealSelected
import QG.Scalar.Measurements.Stations.Readout.StationRowAlignment

/-! A common exact alignment of all selected count algebras. -/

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
set_option maxHeartbeats 5000000

open private stockAxes_gram stockAxes_cross from QG.Scalar.Measurements.Stations.Readout.StationSharpOutput
open private stationWriterGroups_disjoint stationReaderGroups_disjoint
  from QG.Scalar.Measurements.Stations.Pulses.StationOccupationPrefix
open private rowWord_restrict_gram from QG.Scalar.Measurements.Stations.Readout.StationRowWord
open private idealSelected_one from QG.Scalar.Measurements.Stations.Readout.StationRowIdealSelected

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

local notation "Row" => StationRows.Group k A.layout.rows


namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

/-- Exact action on every writer number column. One unitary works for
all passive decoders and every written port with all its radii enabled. -/
def Transfers (mask : Mask) (r : Record) (hr : r ∈ T.records) (V : Unitary Y Y) : Prop :=
  let C₁ := stationEquipmentColumns A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)
  ∀ (Q : Mask) (U : Unitary B.readLab.equipment B.readLab.equipment),
    StationRows.PassiveUndo A.layout C₁ Q U →
  ∀ i : k.Ports, i.2.2 ∈ Q →
    (∀ j, (i.2.1,i.2.2,j) ∈ stationEnabledRows D mask r hr) →
  ∀ n m p z,
    B.R.right.pull (B.U.left.pull (B.X.right.pull
      (pullOp U (stationNumberMove C₁ (A.layout.writtenPort i) n m)))) (V (B.number p z)) =
      if p i = n then V (B.number (changeNumber p i m) z) else 0

/-- The two ideal arrays are fixed before the mask. Keep the full stock
chart, including the final flags, for comparisons between mask choices. -/
def AlignedAxes (mask : Mask) (r : Record) (hr : r ∈ T.records) (V : Unitary Y Y)
    {d : ℕ} (u₀ : Matrix (AxisIndex (Fin d)) (AxisIndex k.Ports) ℝ)
    (v₀ : Matrix (AxisIndex (Fin d)) (AxisIndex A.layout.Ports) ℝ) : Prop :=
  let α := k.Ports ⊕ (Fin d ⊕ A.layout.Ports)
  let X := stationStockAxes (fun j : Fin d => (Sum.inr (.inl j) : α))
  let Z₀ := stationStockAxes (fun j : k.Ports => (Sum.inl j : α))
  let Z₁ := stationStockAxes (fun j : A.layout.Ports => (Sum.inr (.inr j) : α))
  let groups := List.ofFn (fun j : Fin k.s => j)
  let l := stationEnabledRows D mask r hr
  let Q := stationRowExchangeWord X Z₀ u₀ (fun j => groupAt k j none) groups *
    stationRowExchangeWord X Z₁ v₀ A.layout.group l
  let C₁ := stationEquipmentColumns A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)
  ∃ (H₁ : Hilbert) (J : Split B.readLab.equipment H₁ Y)
    (T₀ : (α → ℕ) → Iso B.idle Y) (R : AxisIndex α → Module.End ℂ Y.E),
    (∀ a, J.left.pull a = B.J₁.left.pull (B.readLab.split.right.pull a)) ∧
    (∀ n z, T₀ (Sum.elim n (fun _ => 0)) z = B.number n z) ∧
    (∀ m n, m ≠ n → ∀ x y, ⟪T₀ m x,T₀ n y⟫_ℂ = 0) ∧
    (∀ n z, B.terminalProjection mask r hr (V (B.number n z)) = V (B.number n z)) ∧
    StationMomentLadder (fun n => T₀ n) R ∧
    ∀ j ∈ l, StationCountAxes C₁ J (A.layout.group j) (stationMomentCore (fun n => T₀ n))
      R V (Q * stationRowRestrict Z₁ (fun p : ↥(A.layout.group j) => p.val))

end StationSharpRows

/-- A full writer and its chronological receiver transfer the selected number
units at the square-root-of-width price. The actual reader has a canonical
Gram only within each row. -/
theorem stationSharpAlignment {a : ℕ} (ha : 14 ≤ a) {M : ℝ} (hM : 1 ≤ M) :
    ∃ H₀ ≥ (1:ℝ), ∀ {c : Constants} {x : Realized c} {w : Field x}
      {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
      {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
      {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
      {T : PilotPlan w P N L C} {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
      {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y),
    k.level = a →
    ∀ (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis),
    x.θ.boundary = sh.boundary sectors basis →
    ∀ (mask : Mask) (r : Record) (hr : r ∈ T.records)
      {d : ℕ} (f : AxisIndex (Fin d) → Amp),
    Shift (fun j => f (j,false)) (fun j => f (j,true)) →
    (∀ j, f (j,true) = Complex.I • f (j,false)) →
    ∀ (u u₀ : Matrix (AxisIndex (Fin d)) (AxisIndex k.Ports) ℝ)
      (v v₀ : Matrix (AxisIndex (Fin d)) (AxisIndex A.layout.Ports) ℝ),
    (∀ j, stationRowWriterAxes (W β) j =ᵐ[volume] ∑ p, u p j • f p) →
    (∀ j, stationRowReaderAxes D β r j =ᵐ[volume] ∑ p, v p j • f p) →
    symplecticAdjoint u * u = 1 → symplecticAdjoint u₀ * u₀ = 1 →
    symplecticAdjoint v₀ * v₀ = 1 →
    (∀ g, let E := stationRowRestrict v (fun j : ↥(A.layout.group g) => j.val)
      symplecticAdjoint E * E = 1) →
    (∀ i s, A.layout.selected (fun j => v₀.col (j,s)) i = u₀.col (i,s)) →
    ‖u‖ ≤ M → ‖u₀‖ ≤ M → ‖v‖ ≤ M → ‖v₀‖ ≤ M →
    ∀ {δ : ℝ}, ‖u-u₀‖ ≤ δ → ‖v-v₀‖ ≤ δ →
    ∀ j : ℕ, k.s+1 ≤ 2^j → Fintype.card (StationRows.Group k A.layout.rows)+1 ≤ 2^j →
    δ ≤ 1/2 → (j:ℝ)*(2*M*δ) ≤ 1/2 →
    let z := Real.sqrt (Fintype.card (AxisIndex k.Ports):ℝ)*δ +
      Real.sqrt (Fintype.card (AxisIndex A.layout.Ports):ℝ)*δ
    H₀*z ≤ 1/8 →
    ∃ V : Unitary Y Y, B.Transfers mask r hr V ∧
      (∀ y ∈ B.inputs, ‖V y - B.received mask r hr y‖ ≤ H₀*z) ∧
      B.AlignedAxes mask r hr V u₀ v₀ := by
  obtain ⟨K,hK,hWord⟩ := stationRowAlignment hM
  obtain ⟨C₀,hC₀,hCorrect⟩ := stationSharpCorrect ha
  refine ⟨C₀*K,one_le_mul_of_one_le_of_one_le hC₀ hK,?_⟩
  intro c x w e b χ H P S N k C₅ L C A E T D W β Y B ha' sh sectors basis hx mask r hr d f
    hf hI u u₀ v v₀ hu hv hU hU₀ hV₀ hRow hMix h₁ h₂ h₃ h₄ δ hδ hδ' j hCount hCount' hSmall hTri z hz
  let α := k.Ports ⊕ (Fin d ⊕ A.layout.Ports)
  let fieldPort := fun i : Fin d => (Sum.inr (.inl i) : α)
  let writerPort := fun i : k.Ports => (Sum.inl i : α)
  let readerPort := fun i : A.layout.Ports => (Sum.inr (.inr i) : α)
  let X := stationStockAxes fieldPort
  let Z₀ := stationStockAxes writerPort
  let Z₁ := stationStockAxes readerPort
  let groups := List.ofFn (fun j : Fin k.s => j)
  let ports := fun j => groupAt k j none
  let l := stationEnabledRows D mask r hr
  have hx' : Function.Injective fieldPort := fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
  have hz₀ : Function.Injective writerPort := fun _ _ h => Sum.inl.inj h
  have hz₁ : Function.Injective readerPort := fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
  have hX := stockAxes_gram fieldPort hx'
  have hZ₀ := stockAxes_gram writerPort hz₀
  have hZ₁ := stockAxes_gram readerPort hz₁
  have hXZ₀ := stockAxes_cross fieldPort writerPort (by intro i j h; cases h)
  have hXZ₁ := stockAxes_cross fieldPort readerPort (by intro i j h; cases Sum.inr.inj h)
  have hd : groups.Pairwise (fun i j => Disjoint (ports i) (ports j)) :=
    List.pairwise_ofFn.mpr fun _ _ h => stationWriterGroups_disjoint k h.ne
  have hd' : l.Pairwise (fun i j => Disjoint (A.layout.group i) (A.layout.group j)) :=
    (stationEnabledRows_spec D mask r hr).1.imp fun h =>
      stationReaderGroups_disjoint A (fun he => h.ne (congrArg (D.date r) he))
  have hl : groups.length + 1 ≤ 2^j := by simpa [groups] using hCount
  have hl' : l.length + 1 ≤ 2^j :=
    (Nat.add_le_add_right (stationEnabledRows_spec D mask r hr).2.2 1).trans hCount'
  have hδ₀ := (norm_nonneg _).trans hδ
  have hK₀ := zero_le_one.trans hK
  have hCost : K*z ≤ 1/8 := by
    rw [mul_assoc] at hz
    exact (le_mul_of_one_le_left (by dsimp only [z]; positivity) hC₀).trans hz
  let Q := stationRowExchangeWord X Z₀ u₀ ports groups *
    stationRowExchangeWord X Z₁ v₀ A.layout.group l
  obtain ⟨J,_,hExp,hSym,hGen,hBound⟩ :=
    hWord X Z₀ Z₁ u₀ u v₀ v hX hZ₀ hZ₁ hXZ₀ hXZ₁
      (hU₀.trans (idealSelected_one _ _)) (hV₀.trans (idealSelected_one _ _))
      ((stationStockAxes_norm _ hx').trans hM) ((stationStockAxes_norm _ hz₀).trans hM)
      ((stationStockAxes_norm _ hz₁).trans hM) h₂ h₁ h₄ h₃ ports groups A.layout.group l j hd hl hd' hl'
      (fun i _ => (rowWord_restrict_gram u _ Subtype.val_injective
        (hU.trans (idealSelected_one _ _))).trans (idealSelected_one _ _))
      (fun g _ => (hRow g).trans (idealSelected_one _ _)) hδ hδ' hSmall hSmall hTri hTri hCost
  obtain ⟨V,H₁,F,T₀,R,hClose,hF,hN,ho,hFlag,hR,hAxes⟩ :=
    hCorrect B ha' sh sectors basis hx mask r hr f hf hI u v hu hv Q J _ hSym hGen hExp
  refine ⟨V,?_,fun y hy => (hClose y hy).trans ?_,
    H₁,F,T₀,R,hF,hN,ho,hFlag,hR,hAxes⟩
  · unfold StationSharpRows.Transfers
    intro C₁ Q' U hUndo i hi hRows n m p y
    have hp := stationRowIdealSelected A.layout Q' X Z₀ Z₁ u₀ v₀
      (hX.trans (idealSelected_one _ _)) (hZ₀.trans (idealSelected_one _ _))
      (hZ₁.trans (idealSelected_one _ _)) hXZ₀ hXZ₁ hU₀ hV₀ hMix l hd' i hi hRows
    have h := stationCountSelected C₁ F U hUndo V T₀ R hR (Q * Z₁) l
      (fun g hg => hAxes g hg) i hi hRows hp n m p y
    dsimp only at h
    rw [hF,hN,hN] at h
    rw [B.equip₁]
    exact h
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hBound (zero_le_one.trans hC₀)

end QG.Scalar.Measurements.Stations
