import QG.Scalar.Measurements.Stations.Readout.StationReaderTelescope
import QG.Scalar.Measurements.Stations.Readout.StationSharpRowsStock
import QG.Scalar.Measurements.Stations.Readout.StationWaitedWord
import QG.Scalar.Measurements.Stations.Recovery.StationTerminalFlags

/-! Terminal field and count axes on the joint stock. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory Set
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record groupAt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5000000

open private stationWriterGroups_disjoint stationReaderGroups_disjoint
  from QG.Scalar.Measurements.Stations.Pulses.StationOccupationPrefix
open private writeRow from QG.Scalar.Measurements.Stations.Readout.StationSharpRowsStock
open private pulseSharpMul pulseSharpSub
  from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint
open private stationRowRestrict_eq_mul stationRowRestriction_stockSharp
  from QG.Scalar.Measurements.Stations.Readout.StationRowRestriction
open private waitedWord_swap waitedWord_fold_mul
  from QG.Scalar.Measurements.Stations.Readout.StationWaitedWord

private theorem stockAxes_gram {α β : Type} [Fintype α] [Fintype β]
    (e : β → α) (he : Function.Injective e) :
    symplecticAdjoint (stationStockAxes e) * stationStockAxes e = 1 := by
  let embed (j : AxisIndex β) : AxisIndex α := (e j.1, j.2)
  have hEmbed : Function.Injective embed := by
    intro i j hij
    exact Prod.ext (he (congrArg (fun p : AxisIndex α => p.1) hij))
      (congrArg (fun p : AxisIndex α => p.2) hij)
  rw [stationRowRestriction_stockSharp]
  ext i j
  rw [Matrix.mul_apply]
  change (∑ a : AxisIndex α, (if a = embed i then (1 : ℝ) else 0) *
    (if a = embed j then 1 else 0)) = _
  simp [Matrix.one_apply, hEmbed.eq_iff, (eq_comm : j = i ↔ i = j)]

private theorem stockAxes_cross {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (e : β → α) (f : γ → α) (apart : ∀ i j, e i ≠ f j) :
    symplecticAdjoint (stationStockAxes e) * stationStockAxes f = 0 := by
  rw [stationRowRestriction_stockSharp]
  ext i j
  rw [Matrix.mul_apply]
  change (∑ a : AxisIndex α, (if a = (e i.1, i.2) then (1 : ℝ) else 0) *
    (if a = (f j.1, j.2) then 1 else 0)) = 0
  have hne : (f j.1, j.2) ≠ (e i.1, i.2) :=
    fun hij => apart i.1 j.1 (congrArg Prod.fst hij).symm
  simp [hne]

private theorem stockAxes_restrict {α β γ : Type} (e : β → α) (p : γ → β) :
    stationRowRestrict (stationStockAxes e) p = stationStockAxes (e ∘ p) := rfl

private theorem rowWord_fixes_stock {α β γ δ Row : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (X : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (Z : Matrix (AxisIndex α) (AxisIndex γ) ℝ)
    (U : Matrix (AxisIndex α) (AxisIndex δ) ℝ)
    (G : Matrix (AxisIndex β) (AxisIndex γ) ℝ)
    (hX : symplecticAdjoint X * U = 0) (hZ : symplecticAdjoint Z * U = 0)
    (ports : Row → Finset γ) (l : List Row) :
    stationRowExchangeWord X Z G ports l * U = U := by
  have hSwap (i : Row) : waitedWord_swap X Z G (ports i) * U = U := by
    let e := fun j : ↥(ports i) => j.val
    let D := X * stationRowRestrict G e - stationRowRestrict Z e
    have hD : symplecticAdjoint D * U = 0 := by
      dsimp only [D]
      rw [pulseSharpSub, pulseSharpMul, stationRowRestrict_eq_mul Z, pulseSharpMul,
        Matrix.sub_mul, Matrix.mul_assoc, hX, Matrix.mul_zero,
        Matrix.mul_assoc, hZ, Matrix.mul_zero, sub_zero]
    change (1 - D * symplecticAdjoint D) * U = U
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hD, Matrix.mul_zero, sub_zero]
  induction l with
  | nil => simp [stationRowExchangeWord]
  | cons i l ih =>
    let V := waitedWord_swap X Z G (ports i)
    change l.foldl (fun P j => P * waitedWord_swap X Z G (ports j)) (1 * V) * U = U
    rw [one_mul, waitedWord_fold_mul, Matrix.mul_assoc, ih]
    exact hSwap i

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

local notation "Row" => StationRows.Group k A.layout.rows

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

local notation "WriterColumns" => stationEquipmentColumns k.Ports (Key k) (Fin k.s) Unit
local notation "ReaderColumns" =>
  stationEquipmentColumns A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)

/-- Input in the physical number column before choosing the writer encoding. -/
def number (n : k.Ports → ℕ) (v : B.idle.E) : Y.E :=
  B.R.pair x.o (B.U.pair (B.X.pair
    (stationEquipmentBasis k.Ports (Key k) (Fin k.s) Unit ((n,fun _ => true),B.writer.nominal))
    (stationEquipmentBasis A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)
      ((0,fun _ => true),B.reader.nominal))) v)

/-- The final flag and battery slice of the chronological receiver. -/
def terminalProjection (M : Mask) (r : Record) (hr : r ∈ T.records) : Op Y :=
  letI : DecidableEq Row := Classical.decEq _
  let key := stationReaderFlagKey A.layout
  let out := fun _ : Row => stationReaderExit T.records M r
  let l := stationEnabledRows D M r hr
  let y := stationFlagPattern key l.get l.length
  B.J₁.left.pull (B.readLab.split.right.pull
    (stationFlagSlice ReaderColumns y (ket (stationSlotPattern B.reader key out y))))

/-- The physical writer and enabled reader folds have the predicted joint output coordinates. -/
theorem outputAxes (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)
    (M : Mask) (r : Record) (hr : r ∈ T.records)
    {κ : Type} [Fintype κ] (f : AxisIndex κ → Amp)
    (hf : Shift (fun j => f (j,false)) (fun j => f (j,true)))
    (hI : ∀ j, f (j,true) = Complex.I • f (j,false))
    (u : Matrix (AxisIndex κ) (AxisIndex k.Ports) ℝ)
    (v : Matrix (AxisIndex κ) (AxisIndex A.layout.Ports) ℝ)
    (hu : ∀ j, stationRowWriterAxes (W β) j =ᵐ[volume] ∑ p, u p j • f p)
    (hv : ∀ j, stationRowReaderAxes D β r j =ᵐ[volume] ∑ p, v p j • f p) :
    let α := k.Ports ⊕ (κ ⊕ A.layout.Ports)
    let b := fun z : k.Codewords => (Sum.elim (fun j => some (z j)) (fun _ => none) : α → Option Bit)
    let X := stationStockAxes (fun j : κ => (Sum.inr (.inl j) : α))
    let Z₀ := stationStockAxes (fun j : k.Ports => (Sum.inl j : α))
    let Z₁ := stationStockAxes (fun j : A.layout.Ports => (Sum.inr (.inr j) : α))
    let groups := List.ofFn (fun j : Fin k.s => j)
    let l := stationEnabledRows D M r hr
    let P := stationRowExchangeWord X Z₀ u (fun j => groupAt k j none) groups *
      stationRowExchangeWord X Z₁ v A.layout.group l
    Function.Injective b ∧
    ∃ (T₀ : (α → ℕ) → Iso B.idle Y) (H₁ : Hilbert) (J : Split B.readLab.equipment H₁ Y),
      let E₀ := stationMomentCore (fun n => T₀ n)
      (∀ a, J.left.pull a = B.J₁.left.pull (B.readLab.split.right.pull a)) ∧
      (∀ m n, m ≠ n → ∀ x y, ⟪T₀ m x,T₀ n y⟫_ℂ = 0) ∧
      (∀ z ∈ E₀, B.terminalProjection M r hr (B.received M r hr z) = B.received M r hr z) ∧
      (∀ a : AxisIndex α → Module.End ℂ Y.E, StationMomentLadder (fun n => T₀ n) a →
        StationFieldAxes (x := x) B.R f E₀ a (B.received M r hr) (P*X) ∧
        ∀ j ∈ l, StationCountAxes ReaderColumns J (A.layout.group j) E₀ a (B.received M r hr)
          (P * stationRowRestrict Z₁ (fun p : ↥(A.layout.group j) => p.val))) ∧
      (∀ n v, T₀ (Sum.elim n (fun _ => 0)) v = B.number n v) ∧
      ∀ y, y ∈ B.inputs ↔ ‖y‖ ≤ 1 ∧ ∃ z, y = stationMomentBare (fun n => T₀ n) k.level b z := by
  intro α b X Z₀ Z₁ groups l product
  have hs : x.F = sectors.fock c.hbar := by unfold Realized.F; rw [hx]; rfl
  obtain ⟨hb,T₀,H₀,H₁,J₀,J₁,hJ₀,hJ₁,ho,_,hFlag,hAxes,hNumber,hInput⟩ :=
    stationPulseStockNumbers w sh sectors basis hx B.X B.U B.R B.writer B.reader f hf hI
  have h₀ (a) : J₀.left.pull a = B.J₀.left.pull (B.writeLab.split.right.pull a) :=
    (hJ₀ a).trans (B.equip₀ a)
  have h₁ (a) : J₁.left.pull a = B.J₁.left.pull (B.readLab.split.right.pull a) :=
    (hJ₁ a).trans (B.equip₁ a)
  let core := stationMomentCore (fun n => T₀ n)
  have hOutside := (stationWaitedOutside (lab := B.writeLab) B.X B.U B.R B.J₀ B.field₀ B.equip₀
    groups B.write (fun j _ => ⟨_, stationWaitedExchange_op ..⟩)).2 J₁ hJ₁ core
  refine ⟨hb,T₀,H₁,J₁,h₁,ho,?_,?_,hNumber,?_⟩
  · apply B.terminal_flags M r hr core
    dsimp only
    rw [← h₁]
    exact hOutside.1 _ (hFlag (stationReaderFlagKey A.layout)
      (fun _ : Row => stationReaderExit T.records M r))
  · intro a hLadder
    obtain ⟨hField,hWriter,hReader⟩ := hAxes a hLadder
    let writePorts := fun j : Fin k.s => groupAt k j none
    let writerWord := stationRowExchangeWord X Z₀ u writePorts groups
    have hX : symplecticAdjoint X * X = 1 :=
      stockAxes_gram (fun j : κ => (Sum.inr (.inl j) : α))
        (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
    have hZ₀ :=
      stockAxes_gram (fun j : k.Ports => (Sum.inl j : α)) Sum.inl_injective
    have hZ₁ :=
      stockAxes_gram (fun j : A.layout.Ports => (Sum.inr (.inr j) : α))
        (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))
    have hXZ₀ : symplecticAdjoint X * Z₀ = 0 :=
      stockAxes_cross (fun j : κ => (Sum.inr (.inl j) : α))
        (fun j : k.Ports => Sum.inl j) (by intro i j h; cases h)
    have hXZ₁ : symplecticAdjoint X * Z₁ = 0 :=
      stockAxes_cross (fun j : κ => (Sum.inr (.inl j) : α))
        (fun j : A.layout.Ports => Sum.inr (.inr j))
        (by intro i j h; cases Sum.inr.inj h)
    have hZ₀Z₁ : symplecticAdjoint Z₀ * Z₁ = 0 :=
      stockAxes_cross (fun j : k.Ports => (Sum.inl j : α))
        (fun j : A.layout.Ports => Sum.inr (.inr j)) (by intro i j h; cases h)
    have hFix : writerWord * Z₁ = Z₁ :=
      rowWord_fixes_stock X Z₀ Z₁ u hXZ₁ hZ₀Z₁ writePorts groups
    have hWrite : groups.Pairwise (fun i j => Disjoint (writePorts i) (writePorts j)) :=
      List.pairwise_ofFn.mpr (fun _ _ h => stationWriterGroups_disjoint k h.ne)
    have hRead : l.Pairwise (fun i j => Disjoint (A.layout.group i) (A.layout.group j)) :=
      (stationEnabledRows_spec D M r hr).1.imp
        (fun h => stationReaderGroups_disjoint A (fun he => h.ne (congrArg (D.date r) he)))
    have hWritten := stationWaitedWord (w := w) (α := α) (lab := B.writeLab) (L := L)
      (R := WriterColumns)
      B.J₀ B.R J₀ B.field₀ h₀ sectors hs f hf
      (stationPulseWait (ι := k.Ports) x B.writer (stationWriterFlagKey k) B.scale)
      writePorts X Z₀ u hX hZ₀ hXZ₀ B.write groups hWrite (by
        intro j _
        exact ⟨(W β).T,_,B.writerReturn j,_,(B.writeExchange j).sharp,(B.writeExchange j).cut,
          ⌊C*k.m/k.s⌋₊,0,2*(W β).σ,writeRow B j,
          stationReturnedGroup_shift S (P.z β.val) B.scale _ _ _,fun p => hu (p.1.val,p.2),rfl⟩)
      (E := core) (S := a) (LinearIsometryEquiv.refl ℂ Y.E) 1
      (by simpa only [Matrix.one_mul] using hField) (by
        intro j _
        rw [Matrix.one_mul]
        change StationPortAxes WriterColumns J₀ (writePorts j) core a
          (LinearIsometryEquiv.refl ℂ Y.E)
          (stationRowRestrict (stationStockAxes (fun p : k.Ports => (Sum.inl p : α)))
            (fun p : ↥(writePorts j) => p.val))
        rw [stockAxes_restrict]
        exact hWriter (writePorts j))
    have hWrittenField : StationFieldAxes (x := x) B.R f core a B.written (writerWord * X) := by
      have h := hWritten.1
      simp only [Matrix.one_mul] at h
      exact h
    have hReady (j : Row) :
        StationPortAxes ReaderColumns J₁ (A.layout.group j) core a B.written
          (writerWord * stationRowRestrict Z₁ (fun p : ↥(A.layout.group j) => p.val)) := by
      rw [stationRowRestrict_eq_mul, ← Matrix.mul_assoc, hFix, ← stationRowRestrict_eq_mul]
      change StationPortAxes ReaderColumns J₁ (A.layout.group j) core a B.written
        (stationRowRestrict (stationStockAxes (fun p : A.layout.Ports => (Sum.inr (.inr p) : α)))
          (fun p : ↥(A.layout.group j) => p.val))
      rw [stockAxes_restrict]
      exact hOutside.2 ReaderColumns (A.layout.group j) a _ (hReader _)
    have hReceived := stationWaitedWord (w := w) (α := α) (lab := B.readLab) (L := L)
      (R := ReaderColumns)
      B.J₁ B.R J₁ B.field₁ h₁ sectors hs f hf
      (stationPulseWait (ι := A.layout.Ports) x B.reader (stationReaderFlagKey A.layout) B.scale)
      A.layout.group X Z₁ v hX hZ₁ hXZ₁ (B.read M r) l hRead (by
        intro j _
        refine ⟨D.frame r j,_,B.readerReturn r j,_,B.readSharp M r j,B.readCut M r j,
          ⌊C*k.cols⌋₊,T.finish,D.date r j,B.readRow M r j,
          stationReturnedGroup_shift S (P.z β.val) B.scale _ _ _,?_,rfl⟩
        intro p
        rw [← stationRowReaderAxes_group]
        exact hv (p.1.val,p.2))
      (E := core) (S := a) B.written writerWord hWrittenField (fun j _ => hReady j)
    exact hReceived
  · intro y
    refine (hInput k.level y).trans ?_
    apply and_congr_right
    intro _
    apply exists_congr
    intro z
    apply iff_of_eq
    apply congrArg (fun v : Y.E => y = v)
    exact Finset.sum_congr (congrArg (@Finset.univ k.Codewords) (Subsingleton.elim _ _))
      (fun _ _ => rfl)

end StationSharpRows

end QG.Scalar.Measurements.Stations
