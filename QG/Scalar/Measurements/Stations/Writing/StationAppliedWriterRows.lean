import QG.Scalar.Measurements.Stations.Writing.StationAppliedWriterCommand
import QG.Scalar.Measurements.Stations.Writing.StationAppliedSumRows
import QG.Scalar.Measurements.Stations.Writing.StationWriterGap

/-! Uniform isolated endpoint and installed deviation bounds for the actual writer rows. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Canonical
open QG.Canonical.Stations QG.Canonical.StationFlags QG.Boson
open QG.ScalarModel.Stations (groupAt)
open scoped Classical InnerProductSpace Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 2600000

private theorem stationWriterScale_bounds {N : ℕ} (k : Scale N)
    {M L₀ C : ℝ} (hM : 1 ≤ M) (hC : L₀+1 ≤ C) :
    let d := (5*k.rows*k.cols:ℝ)
    1 ≤ d ∧ (∀ i, ((groupAt k i none).card:ℝ) ≤ M*d) ∧ L₀*d ≤ (⌊C*k.m/k.s⌋₊:ℝ) := by
  intro d
  have hd : 1 ≤ d := by
    have hPos : 0 < 5*k.rows*k.cols :=
      Nat.mul_pos (Nat.mul_pos (by decide) k.usable.2.2.1) k.usable.2.2.2
    simpa only [d, Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.one_le_cast.mpr hPos : (1 : ℝ) ≤ ((5*k.rows*k.cols : ℕ) : ℝ))
  have hd₀ := zero_le_one.trans hd
  have hCard (i : Fin k.s) : ((groupAt k i none).card:ℝ) ≤ M*d := by
    rw [← Fintype.card_coe, stationWriterGroup_card]
    simpa only [d, Nat.cast_mul, Nat.cast_ofNat] using le_mul_of_one_le_left hd₀ hM
  have hs : (k.s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.usable.1.ne'
  have hCapArg : C*k.m/k.s = C*d := by
    simp only [d, Scale.m, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hs]
  have hCap : L₀*d ≤ (⌊C*k.m/k.s⌋₊:ℝ) := by
    have hf : C*d < (⌊C*k.m/k.s⌋₊:ℝ) + 1 := by
      rw [← hCapArg]
      exact Nat.lt_floor_add_one _
    linarith only [hf, mul_le_mul_of_nonneg_right hC hd₀, hd]
  exact ⟨hd,hCard,hCap⟩

theorem stationAppliedWriterRows {n : ℕ} (hn : 14 ≤ n) {m : ℝ} (hm : 0 ≤ m)
    {M₀ : ℝ} (hM₀ : 1 ≤ M₀) (hM : 1 ≤ Real.sqrt 2*m) :
    let M := Real.sqrt 2*m
    ∃ L₀ ≥ M, ∃ K ≥ (1:ℝ),
    ∀ {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
      {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H} {S : History → Tangent}
      {N : ℕ} {k : Scale N} {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
      {T : PilotPlan w P N L C} {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
      {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y),
    k.level = n → ∀ (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
      (hx : x.θ.boundary = sh.boundary sectors basis), ∀ {Φ : Geometry.EinsteinFlow c},
    QG.Scalar.Integration.PilotBounds Φ e S →
    let σ := (W β).σ
    let h := (W β).h
    let d := (5*k.rows*k.cols:ℝ)
    let Δ := fun i => B.writer.level i true (B.writer.nominal i) -
      B.writer.level i false (B.writer.nominal i)
    (∀ i, Δ i = stationBeforeMean ((W β).quadratic i) - stationAfterMean ((W β).quadratic i)) →
    L₀+1 ≤ C → ∀ {ω ε : ℝ}, 0 ≤ ω → 0 ≤ ε → ε ≤ 1 → 1 ≤ d*ε^2 →
    σ*ω*d ≤ M → L₀*(ω*σ) ≤ 1 → 8*L₀^3*(L₀*(ω*σ)) ≤ 1/2 →
    (∀ i, StationPulseTaylor
      (returnedGroup w S (P.z β.val) L (2*σ) (W β).T (groupAt k i none)) σ ω m) →
    StationPulseBounds h σ M₀ → (∀ i, σ*|Δ i| ≤ M₀) →
    let V := fun i => stationDateReturn sh sectors basis hx B.writeLab S (P.z β.val) B.scale
      (2*σ) (W β).T (groupAt k i none)
    let G := fun i => stationOrdinaryCommand B.writeLab L 0 (2*σ) h (B.writeExchange i).cut
      (fun t => (V i t).identify) True
    let H := fun i s => stationWaitedCut B.J₀ (V i (2*σ+s)) (B.writeExchange i).cut L 0 (2*σ+s)
    let Q := fun i => B.J₀.left.pull (stationLevelIndicator (ι := k.Ports) x B.writer
      (stationWriterFlagKey k) B.scale i (true,()))
    ∀ U : Fin k.s → ℝ → Unitary Y Y, (∀ i, StationSolution (fun s => B.J₀.left.pull (G i s)) 0 (U i)) →
    let U₁ := fun i s => U i (2*σ+s)
    let J := fun i v => ∫ s in -σ..σ, deriv h s • (U₁ i s).symm (H i s (U₁ i s v))
    (∀ i, ∃ q : ℂ, ‖q‖ = 1 ∧ ∀ v ∈ B.inputs, ‖U i (3*σ) v - q • B.write i v‖ ≤ K*ε^3) ∧
    ∀ {ι : Type} {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)]
      (copies : StationCopies x Z) (row : Fin k.s → ι), Function.Injective row →
    ∀ v ∈ B.inputs,
    let X := fun i => J i v - Δ i • (U i (3*σ)).symm (Q i (U i (3*σ) v))
    σ*‖∑ i, ((copies.own (row i)).install B.R).pair (X i) (copies.own (row i)).z‖ ≤
      Real.sqrt k.s * (K*ε) + (k.s:ℝ) * (K*ε^2) := by
  intro M
  obtain ⟨L₀, hL₀, K, hK, hWriter⟩ := stationAppliedWriterCommand hn hm hM₀ hM
  refine ⟨L₀, hL₀, K, hK, ?_⟩
  intro c x w e b χ H₀ P S N k C₅ L C A E T D W β Y B hLevel sh sectors basis hx Φ hΦ
    σ h d Δ hGap hC ω ε hω hε hSmall hSize hScale hρ hClose hTaylor hBounds hPrice
    V G H Q U hSolution U₁ J
  have hp : pulse h σ := (W β).length.2.2.1
  have hTime : 3*σ < P.time := (W β).length.2.2.2
  obtain ⟨hd,hCard,hCap⟩ := stationWriterScale_bounds k hM (L₀ := L₀) (C := C) hC
  let deviation (i : Fin k.s) (v : Y.E) :=
    J i v - Δ i • (U i (3*σ)).symm (Q i (U i (3*σ) v))
  have hRow (i : Fin k.s) : ∃ q : ℂ, ‖q‖ = 1 ∧
      ∀ v ∈ B.inputs, ‖U i (3*σ) v - q • B.write i v‖ ≤ K*ε^3 ∧
        σ*‖deviation i v‖ ≤ K*ε ∧ ∀ u ∈ B.inputs, σ*‖⟪u, deviation i v⟫_ℂ‖ ≤ K*ε^2 := by
    have hStep := hWriter hΦ β hLevel B.scale sh sectors basis hx B.writer B.reader
      B.X B.U B.R B.J₀ B.field₀ B.equip₀ (B.writeExchange i) hp hTime
      (B.writerReturn i) ((W β).quadratic i) (hGap i) hd hω hε hSmall hSize hScale hρ hClose
      (hCard i) hCap (hTaylor i) hBounds (hPrice i) (U i) (hSolution i)
    rw [← hLevel] at hStep
    exact hStep
  refine ⟨?_, ?_⟩
  · intro i
    obtain ⟨q, hq, hStep⟩ := hRow i
    exact ⟨q, hq, fun v hv => (hStep v hv).1⟩
  intro ι Z _ copies row hr v hv X
  have hK₀ := zero_le_one.trans hK
  refine StationSharpRows.stationAppliedSum B sh sectors basis hx copies row hr U hSolution Δ v hv
    (mul_nonneg hK₀ hε) (mul_nonneg hK₀ (sq_nonneg ε)) ?_
  intro i
  obtain ⟨_, _, hStep⟩ := hRow i
  exact (hStep v hv).2

end QG.Scalar.Measurements.Stations
