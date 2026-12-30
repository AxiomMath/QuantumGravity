import QG.Scalar.Measurements.Stations.Readout.StationSharpRows
import QG.Scalar.Measurements.Stations.Readout.StationWaitedOutside
import QG.Scalar.Measurements.Stations.Readout.StationWaitedFold
import QG.Scalar.Measurements.Stations.Writing.StationFlagFold

/-! The true stock coordinates, two energy levels and slot phases at the next programmed row. -/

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

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

local notation "Row" => StationRows.Group k A.layout.rows

open private stationWriterGroups_disjoint stationReaderGroups_disjoint
  from QG.Scalar.Measurements.Stations.Pulses.StationOccupationPrefix

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

local notation "WriterColumns" => stationEquipmentColumns k.Ports (Key k) (Fin k.s) Unit
local notation "ReaderColumns" =>
  stationEquipmentColumns A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)

private theorem writeRow (j : Fin k.s) :
    StationPulseRow (lab := B.writeLab) (W β).T WriterColumns (groupAt k j none)
      (stationWriterFlagKey k j) (B.writeExchange j).sharp (B.writeExchange j).cut ⌊C*k.m/k.s⌋₊ := by
  let e := stationEquipmentBasis k.Ports (Key k) (Fin k.s) Unit ((0,fun _ => true),B.writer.nominal)
  have he : ‖e‖ = 1 := (stationEquipmentBasis _ _ _ _).orthonormal.1 _
  exact stationPulseRow (B.writeExchange j).sharpSpec (B.writeExchange j).cutSpec e he

theorem readRow (M : Mask) (r : Record) (i : Row) :
    StationPulseRow (lab := B.readLab) (D.frame r i) ReaderColumns (A.layout.group i)
      (stationReaderFlagKey A.layout i) (B.readSharp M r i) (B.readCut M r i) ⌊C*k.cols⌋₊ := by
  let e := stationEquipmentBasis A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)
    ((0,fun _ => true),B.reader.nominal)
  have he : ‖e‖ = 1 := (stationEquipmentBasis _ _ _ _).orthonormal.1 _
  let X := B.readExchange r i
  exact stationPulseRow_program X.sharpSpec X.cutSpec e he
    (stationBatteryProgram X (stationReaderFlagKey_injective A.layout) (stationReaderExit T.records M r))

/-- The uncut physical path through every band uses the same list and the
same two stock embeddings as the predicted covariance calculation. -/
theorem coordinates (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)
    (M : Mask) (r : Record) (hr : r ∈ T.records) (i : Row)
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
    let Z₀ := fun j => stationStockAxes (fun p : ↥(groupAt k j none) => (Sum.inl p.val : α))
    let Z₁ := fun j => stationStockAxes (fun p : ↥(A.layout.group j) => (Sum.inr (.inr p.val) : α))
    let written := (List.ofFn (fun j : Fin k.s => j)).foldl
      (fun R j => let G := stationRowRestrict u (fun p : ↥(groupAt k j none) => p.val)
                  R + (Z₀ j-R*G)*symplecticAdjoint G) X
    let P₀ := (stationEarlier D M r hr i).foldl
      (fun R j => let G := stationRowRestrict v (fun p : ↥(A.layout.group j) => p.val)
                  R + (Z₁ j-R*G)*symplecticAdjoint G) written
    let V := B.before M r hr i
    let V' := V.trans (B.read M r i)
    let wait := fun s => B.J₁.left.pull (unitaryOp (stationCopyBattery B.readLab L 0 s))
    Function.Injective b ∧
    ∃ (T₀ : (α → ℕ) → Iso B.idle Y) (H₁ : Hilbert) (J : Split B.readLab.equipment H₁ Y)
      (e₀ e₁ : ℝ),
      let E₀ := stationMomentCore (fun n => T₀ n)
      (∀ a, J.left.pull a = B.J₁.left.pull (B.readLab.split.right.pull a)) ∧
      (∀ m n, m ≠ n → ∀ x y, ⟪T₀ m x,T₀ n y⟫_ℂ = 0) ∧
      (∀ a : AxisIndex α → Module.End ℂ Y.E, StationMomentLadder (fun n => T₀ n) a →
        StationFieldAxes (x := x) B.R f E₀ a V P₀ ∧
        StationPortAxes ReaderColumns J (A.layout.group i) E₀ a V (Z₁ i)) ∧
      e₀-e₁ = stationReferenceReaderGap D W M r i ∧
      (∀ v ∈ E₀, (∀ s, wait s (V v) = cis (-s*e₀) • V v) ∧
        (∀ s, wait s (V' v) = cis (-s*e₁) • V' v) ∧ ∀ z ∈ E₀, ⟪V' v,V z⟫_ℂ = 0) ∧
      ∀ v ∈ V '' B.inputs, ‖v‖ ≤ 1 ∧
        ∃ z, v = V (stationMomentBare (fun n => T₀ n) k.level b z) := by
  intro α b X Z₀ Z₁ written P₀ V V' wait
  have hs : x.F = sectors.fock c.hbar := by unfold Realized.F; rw [hx]; rfl
  obtain ⟨hb,T₀,H₀,H₁,J₀,J₁,hJ₀,hJ₁,ho,_,hFlag,hAxes,hInput⟩ :=
    stationPulseStock w sh sectors basis hx B.X B.U B.R B.writer B.reader f hf hI
  have h₀ (a) : J₀.left.pull a = B.J₀.left.pull (B.writeLab.split.right.pull a) :=
    (hJ₀ a).trans (B.equip₀ a)
  have h₁ (a) : J₁.left.pull a = B.J₁.left.pull (B.readLab.split.right.pull a) :=
    (hJ₁ a).trans (B.equip₁ a)
  let core := stationMomentCore (fun n => T₀ n)
  let groups := List.ofFn (fun j : Fin k.s => j)
  let earlier := stationEarlier D M r hr i
  let key := stationReaderFlagKey A.layout
  let out := fun _ : Row => stationReaderExit T.records M r
  have hkey := stationReaderFlagKey_injective A.layout
  have hOutside := (stationWaitedOutside (lab := B.writeLab) B.X B.U B.R B.J₀ B.field₀ B.equip₀
    groups B.write (fun j _ => ⟨_, stationWaitedExchange_op ..⟩)).2 J₁ hJ₁ core
  have hn : earlier.Nodup :=
    (stationEarlier_pairwise D M r hr i).imp fun h he => h.ne (congrArg (D.date r) he)
  have hi (j) (hj : j ∈ earlier) : j ≠ i :=
    fun he => ((stationEarlier_mem D M r hr i j).mp hj).2.ne (congrArg (D.date r) he)
  have ha : (earlier ++ [i]).Nodup := by
    refine List.pairwise_append.mpr ⟨hn, by simp, ?_⟩
    intro j hj p hp
    exact (List.mem_singleton.mp hp).symm ▸ hi j hj
  obtain ⟨e₀,e₁,he,hLevels⟩ :=
    stationFlagFold (ι := A.layout.Ports) x w B.reader key B.scale hkey out earlier i ha
      B.J₁ core B.written (B.read M r) (by
        rw [← h₁]
        exact hOutside.1 _ (hFlag key out)) (by
        intro j _
        exact ⟨D.frame r j,A.layout.group j,_,B.readerReturn r j,B.readSharp M r j,
          B.readCut M r j,⌊C*k.cols⌋₊,T.finish,D.date r j,
          stationBatteryBank_exchange (B.readExchange r j) hkey out,rfl⟩)
  refine ⟨hb,T₀,H₁,J₁,e₀,e₁,h₁,ho,?_,he.trans
    (readerBatteryData_gap T.records B.energy B.nonneg _ B.bound M r hr i),hLevels,?_⟩
  · intro a hLadder
    obtain ⟨hField,hWriter,hReader⟩ := hAxes a hLadder
    let G₀ := fun j => stationRowRestrict u (fun p : ↥(groupAt k j none) => p.val)
    let G₁ := fun j => stationRowRestrict v (fun p : ↥(A.layout.group j) => p.val)
    have hWrite : groups.Pairwise (fun j l => Disjoint (groupAt k j none) (groupAt k l none)) :=
      List.pairwise_ofFn.mpr (fun _ _ h => stationWriterGroups_disjoint k h.ne)
    have hRead : earlier.Pairwise (fun j l => Disjoint (A.layout.group j) (A.layout.group l)) :=
      hn.imp (fun h => stationReaderGroups_disjoint A h)
    have hBefore := stationWaitedFold (w := w) B.J₀ B.R J₀ B.field₀ h₀ sectors hs f hf
      (stationPulseWait (ι := k.Ports) x B.writer (stationWriterFlagKey k) B.scale)
      (fun j => groupAt k j none) G₀ Z₀ B.write groups hWrite (by
        intro j _
        exact ⟨(W β).T,_,B.writerReturn j,_,(B.writeExchange j).sharp,(B.writeExchange j).cut,
          ⌊C*k.m/k.s⌋₊,0,2*(W β).σ,B.writeRow j,
          stationReturnedGroup_shift S (P.z β.val) B.scale _ _ _,fun p => hu (p.1.val,p.2),rfl⟩)
      (LinearIsometryEquiv.refl ℂ Y.E) X hField (fun _ _ => hWriter _)
    have hReady (j : Row) :
        StationPortAxes ReaderColumns J₁ (A.layout.group j) core a B.written (Z₁ j) :=
      hOutside.2 ReaderColumns (A.layout.group j) a (Z₁ j) (hReader _)
    have hCurrent := stationWaitedFold (w := w) B.J₁ B.R J₁ B.field₁ h₁ sectors hs f hf
      (stationPulseWait (ι := A.layout.Ports) x B.reader key B.scale)
      A.layout.group G₁ Z₁ (B.read M r) earlier hRead (by
        intro j _
        refine ⟨D.frame r j,_,B.readerReturn r j,_,B.readSharp M r j,B.readCut M r j,
          ⌊C*k.cols⌋₊,T.finish,D.date r j,B.readRow M r j,
          stationReturnedGroup_shift S (P.z β.val) B.scale _ _ _,?_,rfl⟩
        intro p
        rw [← stationRowReaderAxes_group]
        exact hv (p.1.val,p.2))
      B.written written hBefore.1 (fun j _ => hReady j)
    exact ⟨hCurrent.1,hCurrent.2 _ _ (fun j hj => stationReaderGroups_disjoint A (hi j hj))
      (hReady i)⟩
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨hnorm,z,hz⟩ := (hInput k.level v).mp hv
    refine ⟨(V.norm_map _).trans_le hnorm,z,congrArg V (hz.trans ?_)⟩
    exact Finset.sum_congr (congrArg (@Finset.univ k.Codewords) (Subsingleton.elim _ _))
      (fun _ _ => rfl)

end StationSharpRows

end QG.Scalar.Measurements.Stations
