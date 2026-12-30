import QG.Scalar.Measurements.Stations.Writing.StationWriterCentral
import QG.Scalar.Measurements.Stations.Writing.StationAppliedWriterRows

/-! The common-field and isolated comparisons meet at the central number cut. -/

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

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

open private stationWriterGroups_disjoint from QG.Scalar.Measurements.Stations.Pulses.StationOccupationPrefix

def writeCut (i : Fin k.s) : Op Y :=
  stationWaitedCut B.J₀ (B.writerReturn i) (B.writeExchange i).cut L 0 (2*(W β).σ)

theorem writeCut_commute (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) {i j : Fin k.s} (hij : i ≠ j) :
    Commute (unitaryOp (B.write i)) (unitaryOp (B.write j)) ∧
    Commute (unitaryOp (B.write i)) (B.writeCut j) := by
  let e := stationEquipmentBasis k.Ports (Key k) (Fin k.s) Unit ((0,fun _ => true),B.writer.nominal)
  have he : ‖e‖ = 1 := (stationEquipmentBasis _ _ _ _).orthonormal.1 _
  exact stationWriterCentral S (P.z β.val) B.scale (2*(W β).σ) sh sectors basis hx e he
    (B.writerReturn i) (B.writerReturn j) (B.writeExchange i).sharpSpec
    (B.writeExchange j).sharpSpec (stationWriterGroups_disjoint k hij)
    (fun h => hij (stationWriterFlagKey_injective k h)) _
    (B.writeExchange j).cut (B.writeExchange j).cutSpec B.J₀ 0

end StationSharpRows

open private stationWriterScale_bounds from QG.Scalar.Measurements.Stations.Writing.StationAppliedWriterRows

/-- At the central date all nonconstant terms vanish. The error from
both total-number cuts is cubic already on the original bare input. -/
theorem stationWriterCentralCut {n : ℕ} (hn : 14 ≤ n) {m : ℝ} (hm : 0 ≤ m)
    (hM : 1 ≤ Real.sqrt 2*m) :
    let M := Real.sqrt 2*m
    ∃ L₀ ≥ M, ∃ K ≥ (1:ℝ),
    ∀ {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
      {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H} {S : History → Tangent}
      {N : ℕ} {k : Scale N} {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
      {T : PilotPlan w P N L C} {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
      {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y),
    k.level = n → ∀ (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
      (_hx : x.θ.boundary = sh.boundary sectors basis),
    let σ := (W β).σ
    let d := (5*k.rows*k.cols:ℝ)
    let Δ := fun i => B.writer.level i true (B.writer.nominal i) -
      B.writer.level i false (B.writer.nominal i)
    (∀ i, Δ i = stationBeforeMean ((W β).quadratic i) - stationAfterMean ((W β).quadratic i)) →
    L₀+1 ≤ C → ∀ {ω ε : ℝ}, 0 ≤ ω → 0 ≤ ε → ε ≤ 1 → 1 ≤ d*ε^2 →
    σ*ω*d ≤ M → L₀*(ω*σ) ≤ 1 → 8*L₀^3*(L₀*(ω*σ)) ≤ 1/2 →
    (∀ i, StationPulseTaylor
      (returnedGroup w S (P.z β.val) L (2*σ) (W β).T (groupAt k i none)) σ ω m) →
    ∀ i, ∀ v ∈ B.inputs, ‖B.writeCut i v - B.write i v‖ ≤ K*ε^3 := by
  intro M
  obtain ⟨L₀,hL₀,K,hK,hWriter⟩ := stationPulseWriter hn hm hM
  refine ⟨L₀,hL₀,K,hK,?_⟩
  intro c x w e b χ H P S N k C₅ L C A E T D W β Y B hLevel sh sectors basis hx
    σ d Δ hGap hC ω ε hω hε hSmall hSize hScale hρ hClose hTaylor i v hv
  have hσ : 0 < σ := (W β).length.2.2.1.1
  obtain ⟨hd,hCard,hCap⟩ := stationWriterScale_bounds k hM hC
  let p := groupAt k i none
  let g := returnedGroup w S (P.z β.val) L (2*σ) (W β).T p
  let R (s : ℝ) : Return B.writeLab (W β).T p (fun _ => g s) :=
    if h : s = 0 then
      ⟨(B.writerReturn i).identify,(B.writerReturn i).equipment,by
        subst s
        exact (B.writerReturn i).axes⟩
    else Classical.choice (stationSwitchReturn sh sectors basis hx B.writeLab S
      (P.z β.val) B.scale (2*σ) s (W β).T p)
  have hR : (R 0).identify = (B.writerReturn i).identify := by simp only [R, ↓reduceDIte]
  have hStep := hWriter hLevel B.scale sh sectors basis hx B.writer B.reader
    B.X B.U B.R B.J₀ B.field₀ B.equip₀ (B.writeExchange i) 0 (2*σ) (B.writerReturn i)
    R ((W β).quadratic i) (hGap i) hd hσ hω hε hSmall hSize hScale hρ hClose
    (hCard i) hCap (hTaylor i)
  have hDates : (↑({0} : Finset ℝ) : Set ℝ) ⊆ Icc (-σ) σ := by
    simpa using (show (0:ℝ) ∈ Icc (-σ) σ from ⟨neg_nonpos.mpr hσ.le,hσ.le⟩)
  obtain ⟨_,_,h⟩ := hStep.2 {0} hDates
  rw [← hLevel] at h
  obtain ⟨u,y,z,_,_,_,_,_,hu⟩ := h v hv
  have h₀ := (hu 0 (Finset.mem_singleton_self _)).1
  change ‖(-Complex.I) • (stationWaitedCut B.J₀ (R 0) (B.writeExchange i).cut L 0
    (2*σ+0) v - B.write i v) - _‖ ≤ K*ε^3 at h₀
  simpa only [StationSharpRows.writeCut,stationWaitedCut,σ,hR,Complex.ofReal_zero,
    zero_pow two_ne_zero,mul_zero,zero_smul,zero_add,add_zero,sub_zero,norm_smul,
    norm_neg,Complex.norm_I,one_mul] using h₀

end QG.Scalar.Measurements.Stations
