import QG.Scalar.Measurements.Stations.Readout.StationMarkAxes
import QG.Scalar.Measurements.Stations.Pulses.StationMomentClosed
import QG.Scalar.Measurements.Stations.Readout.StationRowAlignment
import QG.Scalar.Measurements.Stations.Readout.StationRowIdealSelected

/-! The writer word aligns with one ideal marked number frame. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory Set
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (groupAt)

open private stationHilbertSchmidt_nonneg from QG.Scalar.Measurements.Stations.Readout.StationRowIdeal
open private stockAxes_gram stockAxes_cross stockAxes_restrict
  from QG.Scalar.Measurements.Stations.Readout.StationSharpOutput
open private stationWriterGroups_disjoint from QG.Scalar.Measurements.Stations.Pulses.StationOccupationPrefix
open private rowWord_restrict_gram from QG.Scalar.Measurements.Stations.Readout.StationRowWord
open private idealSelected_one from QG.Scalar.Measurements.Stations.Readout.StationRowIdealSelected
open private writeRow from QG.Scalar.Measurements.Stations.Readout.StationSharpRowsStock
open private stationFieldStock_axis from QG.Scalar.Measurements.Stations.Readout.StationFieldStock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5000000

/-- A single correction aligns the writer with the ideal marked number
frame on every number column at a square-root-of-width cost on the bare ball. -/
theorem stationMarkAlignment {a : ℕ} (ha : 14 ≤ a) {M : ℝ} (hM : 1 ≤ M) :
  ∃ K ≥ (1:ℝ), ∀ {c : Constants} {x : Realized c} {w : Field x}
      {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
      {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
      {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
      {T : PilotPlan w P N L C} {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
      {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y),
    k.level = a →
    ∀ (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis),
    x.θ.boundary = sh.boundary sectors basis →
    ∀ {d : ℕ} (f : AxisIndex (Fin d) → Amp),
    Shift (fun j => f (j,false)) (fun j => f (j,true)) →
    (∀ j, f (j,true) = Complex.I • f (j,false)) →
    ∀ (g : AxisIndex k.Ports → Amp), (∀ i, Amplitude (g i)) →
    ∀ (Z : Columns x.H (k.Ports → ℕ)),
    (∀ i s n (v : Z.rem.E), Graph (w.freeΦ (Real.sqrt 2 • g (i,s))).operator (Z.V n v)
      (stationMomentStep s (n i) true • Z.V (changeNumber n i (n i+1)) v +
       stationMomentStep s (n i) false • Z.V (changeNumber n i (n i-1)) v)) →
    ∀ (u u₀ : Matrix (AxisIndex (Fin d)) (AxisIndex k.Ports) ℝ),
    (∀ j, stationRowWriterAxes (W β) j =ᵐ[volume] ∑ p, u p j • f p) →
    (∀ j, g j =ᵐ[volume] ∑ p, u₀ p j • f p) →
    symplecticAdjoint u * u = 1 → symplecticAdjoint u₀ * u₀ = 1 →
    ‖u‖ ≤ M → ‖u₀‖ ≤ M →
    ∀ {δ : ℝ}, ‖u-u₀‖ ≤ δ → ∀ j : ℕ, k.s+1 ≤ 2^j →
    δ ≤ 1/2 → (j:ℝ)*(2*M*δ) ≤ 1/2 →
    let z := Real.sqrt (Fintype.card (AxisIndex k.Ports):ℝ)*δ
    K*z ≤ 1/8 →
    ∃ V : Unitary Y Y, (∀ y ∈ B.inputs, ‖V y - B.written y‖ ≤ K*z) ∧
      ∀ (i : k.Ports) n m p y, B.R.left.pull (stationMarkMove Z i n m) (V (B.number p y)) =
        if p i = n then V (B.number (changeNumber p i m) y) else 0 := by
  obtain ⟨K,hK,hWord⟩ := stationRowAlignment hM
  obtain ⟨C₀,hC₀,hCorrect⟩ := stationMomentStockCorrection ha
  refine ⟨C₀*K,one_le_mul_of_one_le_of_one_le hC₀ hK,?_⟩
  intro c x w e b χ H P S N k C₅ L C A E T D W β Y B hLevel sh sectors basis hx d f hf hI
    g hg Z hZ u u₀ hu hgEq hU hU₀ hNorm hNorm₀ δ hδ j hCount hSmall hTri z hz
  let α := k.Ports ⊕ (Fin d ⊕ A.layout.Ports)
  let _ : DecidableEq α := Classical.decEq α
  let _ : DecidableEq k.Ports := Classical.decEq k.Ports
  let fieldPort := fun i : Fin d => (Sum.inr (.inl i) : α)
  let writerPort := fun i : k.Ports => (Sum.inl i : α)
  let X := stationStockAxes fieldPort
  let Z₀ := stationStockAxes writerPort
  let groups := List.ofFn (fun j : Fin k.s => j)
  let ports := fun j => groupAt k j none
  let actual := stationRowExchangeWord X Z₀ u ports groups
  let ideal := stationRowExchangeWord X Z₀ u₀ ports groups
  have hfx : Function.Injective fieldPort := fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
  have hwx : Function.Injective writerPort := fun _ _ h => Sum.inl.inj h
  have hX := stockAxes_gram fieldPort hfx
  have hZ₀ := stockAxes_gram writerPort hwx
  have hXZ := stockAxes_cross fieldPort writerPort (by intro i j h; cases h)
  have hGroups : groups.Pairwise (fun i j => Disjoint (ports i) (ports j)) :=
    List.pairwise_ofFn.mpr fun _ _ h => stationWriterGroups_disjoint k h.ne
  have hLen : groups.length + 1 ≤ 2^j := by simpa [groups] using hCount
  have hCost : K*z ≤ 1/8 := by
    rw [mul_assoc] at hz
    exact (le_mul_of_one_le_left
      (mul_nonneg (zero_le_one.trans hK) (mul_nonneg (Real.sqrt_nonneg _) ((norm_nonneg _).trans hδ)))
      hC₀).trans hz
  obtain ⟨J,_,hExp,hSym,hGen,hBound⟩ :=
    hWord X Z₀ Z₀ u₀ u u₀ u₀ hX hZ₀ hZ₀ hXZ hXZ
      (hU₀.trans (idealSelected_one _ _)) (hU₀.trans (idealSelected_one _ _))
      ((stationStockAxes_norm _ hfx).trans hM) ((stationStockAxes_norm _ hwx).trans hM)
      ((stationStockAxes_norm _ hwx).trans hM) hNorm₀ hNorm hNorm₀ hNorm₀
      ports groups ports [] j hGroups hLen (by simp)
      (by simpa using (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) j)))
      (fun i _ => (rowWord_restrict_gram u _ Subtype.val_injective
        (hU.trans (idealSelected_one _ _))).trans (idealSelected_one _ _))
      (by simp) (δ := δ) (δ' := 0) hδ (by simp) hSmall (by norm_num) hTri (by norm_num)
      (by simpa only [mul_zero, add_zero] using hCost)
  have hExp' : NormedSpace.exp J * ideal = actual := by
    have hEmpty : stationRowExchangeWord X Z₀ u₀ ports [] = 1 := rfl
    simpa only [hEmpty,Matrix.mul_one,actual,ideal] using hExp
  let G := stationPulseCoefficient J
  have hBound' : stationHilbertSchmidt G ≤ K*z := by
    simpa only [mul_zero, add_zero] using hBound
  have hIdeal (i : AxisIndex k.Ports) : ideal *ᵥ (X *ᵥ u₀.col i) = Z₀.col i := by
    obtain ⟨r,hr⟩ := stationWriterGroups_cover k i.1
    exact ((stationRowIdealPorts X Z₀ u₀
      (hX.trans (idealSelected_one _ _)) (hZ₀.trans (idealSelected_one _ _))
      hXZ (hU₀.trans (idealSelected_one _ _)) ports groups hGroups).1 i ⟨r,by simp [groups,List.mem_ofFn],hr⟩).2
  have hAxis (i : AxisIndex k.Ports) :
      NormedSpace.exp J *ᵥ Z₀.col i = ((actual * X) * u₀).col i := by
    calc
      _ = NormedSpace.exp J *ᵥ (ideal *ᵥ (X *ᵥ u₀.col i)) := by rw [hIdeal]
      _ = _ := by rw [Matrix.mulVec_mulVec, hExp', Matrix.mulVec_mulVec, Matrix.col_mul_eq_mulVec_col]
  obtain ⟨hBits,T₀,I₀,I₁,F₀,F₁,hF₀,hF₁,ho,_,_,hAxes,hNum,hInput⟩ :=
    stationPulseStockNumbers w sh sectors basis hx B.X B.U B.R B.writer B.reader f hf hI
  let core := stationMomentCore (fun n => T₀ n)
  let q := (Sum.elim (fun _ => some (default : Bit)) (fun _ => none) : α → Option Bit)
  let b₀ (z : k.Ports → Bit) := (Sum.elim (fun j => some (z j)) (fun _ => none) : α → Option Bit)
  have hq (z : k.Ports → Bit) (i : α) : (q i).isSome = (b₀ z i).isSome := by cases i <;> rfl
  obtain ⟨R,U,hR,hPrice,_,hTest⟩ := hCorrect T₀ ho J G hSym hGen q
  let V := U.trans B.written
  have hS : x.F = sectors.fock c.hbar := by unfold Realized.F; rw [hx]; rfl
  have h₀ (a) : F₀.left.pull a = B.J₀.left.pull (B.writeLab.split.right.pull a) :=
    (hF₀ a).trans (B.equip₀ a)
  obtain ⟨hField,hWriter,_⟩ := hAxes R hR
  let WriterColumns := stationEquipmentColumns k.Ports (Key k) (Fin k.s) Unit
  have hWritten := stationWaitedWord (w := w) (α := α) (lab := B.writeLab) (L := L)
    (R := WriterColumns)
    B.J₀ B.R F₀ B.field₀ h₀ sectors hS f hf
    (stationPulseWait (ι := k.Ports) x B.writer (stationWriterFlagKey k) B.scale)
    ports X Z₀ u hX hZ₀ hXZ B.write groups hGroups (by
      intro j _
      exact ⟨(W β).T,_,B.writerReturn j,_,(B.writeExchange j).sharp,(B.writeExchange j).cut,
        ⌊C*k.m/k.s⌋₊,0,2*(W β).σ,writeRow B j,
        stationReturnedGroup_shift S (P.z β.val) B.scale _ _ _,fun p => hu (p.1.val,p.2),rfl⟩)
    (E := core) (S := R) (LinearIsometryEquiv.refl ℂ Y.E) 1
    (by simpa only [Matrix.one_mul] using hField) (by
      intro j _
      rw [Matrix.one_mul]
      change StationPortAxes WriterColumns F₀ (ports j) core R
        (LinearIsometryEquiv.refl ℂ Y.E)
        (stationRowRestrict (stationStockAxes writerPort) (fun p : ↥(ports j) => p.val))
      rw [stockAxes_restrict]
      exact hWriter (ports j))
  have hActual : StationFieldAxes (x := x) B.R f core R B.written (actual * X) := by
    have h := hWritten.1
    simp only [Matrix.one_mul] at h
    exact h
  have hMarked : StationFieldAxes (x := x) B.R g core R B.written ((actual * X) * u₀) := by
    intro v hv i
    have h := hActual.synthesis w sectors hS (stationAxis_valid hf) (hg i) (u₀.col i) (hgEq i) v hv
    rwa [Matrix.col_mul_eq_mulVec_col]
  refine ⟨V,?_,?_⟩
  · intro y hy
    obtain ⟨hNorm,v,hBare⟩ := (hInput k.level y).mp hy
    have hBare' : y = stationMomentBare (fun n => T₀ n) a b₀ v := by
      rw [← hLevel]
      refine hBare.trans ?_
      unfold stationMomentBare
      exact Finset.sum_congr (congrArg (@Finset.univ (k.Ports → Bit)) (Subsingleton.elim _ _))
        (fun _ _ => rfl)
    have h := hPrice b₀ hBits hq v
    change ‖B.written (U y) - B.written y‖ ≤ _
    rw [← map_sub,LinearIsometryEquiv.norm_map,hBare']
    refine h.trans ?_
    rw [← hBare']
    calc
      _ ≤ C₀ * stationHilbertSchmidt G := mul_le_of_le_one_right
         (mul_nonneg (zero_le_one.trans hC₀) (stationHilbertSchmidt_nonneg G)) hNorm
      _ ≤ (C₀*K)*z := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hBound' (zero_le_one.trans hC₀)
  · apply B.markAxes_weak Z (κ := Fin d) V T₀ R hNum hR
    obtain ⟨Rz,hRz,hGraph⟩ :=
      stationMomentCore_actions (fun n => Z.V n) (fun j => w.freeΦ (Real.sqrt 2 • g j)) hZ
    intro i s ψ hψ p η τ
    let f (n : k.Ports → ℕ) := B.R.pair (Z.V n η) τ
    let v := stationMomentStep s (p i) true • f (changeNumber p i (p i+1)) +
      stationMomentStep s (p i) false • f (changeNumber p i (p i-1))
    have hInner (x y : Y.E) : ⟪B.written.symm x,y⟫_ℂ = ⟪x,B.written y⟫_ℂ := by
      rw [← B.written.inner_map_map, B.written.apply_symm_apply]
    change ⟪v,B.written (U ψ)⟫_ℂ = ⟪f p,B.written (U (R (.inl i,s) ψ))⟫_ℂ
    rw [← stationFieldStock_axis R writerPort (i,s) ψ, ← hInner v, ← hInner (f p)]
    apply hTest (Z₀.col (i,s)) (B.written.symm v) (B.written.symm (f p)) _ ψ hψ
    intro u hu
    rw [hInner,hInner,hAxis]
    have h := hMarked.weak w hg (stationMomentCore (fun n => Z.V n)) Rz
      (fun j v hv => (hGraph j v hv).2.1) (i,s) u hu
      (Z.V p η) (Submodule.subset_span ⟨(p,η),rfl⟩) τ
    rw [hRz i s p η] at h
    change ⟪pairWith B.R τ (_ + _),_⟫_ℂ = _ at h
    rw [map_add,map_smul,map_smul] at h
    exact h

end QG.Scalar.Measurements.Stations
