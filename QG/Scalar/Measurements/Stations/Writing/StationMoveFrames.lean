import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateMetaplecticPhysical
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateMetaplecticTransport
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticCompactTransport

/-! Transport of finite physical frames with a bound on the initial row norms. -/

noncomputable section

open scoped Classical InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel hiding Phase
open Boson Recognition QG.Scalar.Laboratory
open Canonical.CompactModes (numberGraph)
open QG.Scalar.Evaporation.TerminalSymplecticPath (frameForm)
open QG.Scalar.Evaporation.TerminalQuadraticGraph (Phase)
open QG.Scalar.Evaporation.TerminalQuadraticFrameCoordinates
open QG.Scalar.Evaporation.TerminalQuadraticCompactTransport (transportMajorant)
open QG.Scalar.Evaporation.TerminalQuadraticBlockRates (blockRate)

local instance : InnerProductSpace ℝ RealFrameAmbient := InnerProductSpace.complexToReal

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem stationMove_phaseRows_opNorm_le {ι : Type*} [Fintype ι] {q p : ι → Amp}
    {M : ℝ} (hM : 0 ≤ M) (hq : ∀ i, Amplitude (q i)) (hp : ∀ i, Amplitude (p i))
    (hNorm : ∀ i, normAmp (q i) ≤ M ∧ normAmp (p i) ≤ M) :
    ‖amplitudeOperator (faceOneDate_phaseRows q p)‖ ≤ 4 * (Fintype.card ι : ℝ) * M := by
  have hRow (j : ι ⊕ ι) : ‖ampLp (faceOneDate_phaseRows q p j)‖ ≤ 2 * M := by
    cases j with
    | inl i =>
      change ‖ampLp ((2 : ℂ) • q i)‖ ≤ _
      rw [ampLp_smul _ (hq i), norm_smul, Complex.norm_two, ampLp_norm (hq i)]
      exact mul_le_mul_of_nonneg_left (hNorm i).1 zero_le_two
    | inr i =>
      change ‖ampLp (p i)‖ ≤ _
      rw [ampLp_norm (hp i)]
      linarith only [hM, (hNorm i).2]
  calc
    _ ≤ (Fintype.card (ι ⊕ ι) : ℝ) * (2 * M) :=
      faceOneDate_phaseRows_omission _ (mul_nonneg zero_le_two hM) hRow
    _ = _ := by rw [Fintype.card_sum, Nat.cast_add]; ring

private theorem stationMove_majorant_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (J₀ : (E →L[ℝ] E)ˣ) (A Δ : E →L[ℝ] Phase n)
    (hInv : ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ ≤ 1) {T d : ℝ}
    (hT : 1 ≤ T) (hA : ‖A‖ ≤ T) (hd : ‖Δ‖ ≤ d) (hdT : d ≤ T) (hSmall : 3 * T * d ≤ 1/2) :
    (transportMajorant (positionMomentumUnit n) J₀ A Δ : ℝ) ≤
      faceOneDate_metaplecticFactor * T^5 * d := by
  let J := positionMomentumUnit n
  have hJ : ‖(↑J : Phase n →L[ℝ] Phase n)‖ ≤ 1 := (faceOneDate_phaseUnit_bounds (Fin n)).1
  have hJi : ‖(↑J⁻¹ : Phase n →L[ℝ] Phase n)‖ ≤ 1 := (faceOneDate_phaseUnit_bounds (Fin n)).2
  let k := ‖(↑J : Phase n →L[ℝ] Phase n)‖
  let N := ‖A‖ + ‖Δ‖
  let s := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (2 * k * N * ‖Δ‖)
  let l := N * Real.exp s
  let v := (‖Δ‖ + N * s) * Real.exp s
  let q := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (l * k)
  have hd₀ := (norm_nonneg Δ).trans hd
  have hT₀ := zero_le_one.trans hT
  have hT₂ : 1 ≤ T^2 := one_le_pow₀ hT
  have hN : N ≤ 2 * T := by dsimp only [N]; linarith only [hA, hd.trans hdT]
  have hs : s ≤ 4 * T * d := by
    calc
      _ ≤ (1 : ℝ) * (2 * 1 * (2 * T) * d) := by dsimp only [s]; gcongr
      _ = _ := by ring
  have hexp : Real.exp s ≤ Real.exp 4 :=
    Real.exp_le_exp.mpr (hs.trans (by nlinarith only [hSmall]))
  have hl : l ≤ 2 * T * Real.exp 4 := by dsimp only [l]; gcongr
  have hv : v ≤ 9 * T^2 * d * Real.exp 4 := by
    have hNs : N * s ≤ (2 * T) * (4 * T * d) :=
      mul_le_mul hN hs (by dsimp only [s]; positivity) (by positivity)
    have hd₂ : d ≤ T^2 * d := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hT₂ hd₀
    have hx : ‖Δ‖ + N * s ≤ 9 * T^2 * d := by nlinarith only [hd, hd₂, hNs]
    dsimp only [v]
    gcongr
  have hq : q ≤ 2 * T * Real.exp 4 := by
    calc
      _ ≤ (1 : ℝ) * ((2 * T * Real.exp 4) * 1) := by dsimp only [q]; gcongr
      _ = _ := by ring
  have hT₃ : T ≤ T^3 := by
    simpa only [one_mul, pow_succ] using mul_le_mul_of_nonneg_right hT₂ hT₀
  have hGenerator : 2 * q + q^2 * l ≤ T^3 * (4 * Real.exp 4 + (2 * Real.exp 4)^3) := by
    calc
      _ ≤ 2 * (2 * T * Real.exp 4) + (2 * T * Real.exp 4)^2 * (2 * T * Real.exp 4) := by
        gcongr
      _ = 4 * Real.exp 4 * T + (2 * T * Real.exp 4)^2 * (2 * T * Real.exp 4) := by ring
      _ ≤ 4 * Real.exp 4 * T^3 + (2 * T * Real.exp 4)^2 * (2 * T * Real.exp 4) :=
        add_le_add (mul_le_mul_of_nonneg_left hT₃
          (show 0 ≤ 4 * Real.exp 4 by positivity)) le_rfl
      _ = _ := by ring
  change ‖(↑J⁻¹ : Phase n →L[ℝ] Phase n)‖ * (k * v * (2 * q + q^2 * l)) ≤ _
  calc
    _ ≤ (1 : ℝ) * (1 * (9 * T^2 * d * Real.exp 4) *
        (T^3 * (4 * Real.exp 4 + (2 * Real.exp 4)^3))) := by gcongr
    _ = _ := by unfold faceOneDate_metaplecticFactor; ring

/-- The literal Weyl amplitudes of both frames use a common finite chart.
The discrepancy bounds hold on the original physical number graph. -/
theorem stationMoveFrames {ι : Type} [Fintype ι] {c : Constants} (x : Realized c)
    (q p q' p' : ι → Amp) (hStart : Shift q p) (hEnd : Shift q' p')
    {M η : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hNorm : ∀ i, normAmp (q i) ≤ M ∧ normAmp (p i) ≤ M)
    (hDiff : ∀ i, normAmp (q' i - q i) ≤ η ∧ normAmp (p' i - p i) ≤ η) :
    let n := (Fintype.card ι : ℝ)
    let T := 1 + 4*n*M
    let d := 4*n*η
    let b := faceOneDate_metaplecticFactor*T^5*d
    3*T*d ≤ 1/2 → b ≤ Real.log (3/2) →
    ∃ U : Unitary x.H x.H,
      (∀ a v, U (x.F.D (amplitudeCombination (faceOneDate_phaseRows q p) a) v) =
        x.F.D (amplitudeCombination (faceOneDate_phaseRows q' p') a) (U v)) ∧
      ∀ v G, numberGraph x v G →
        ‖U v - v‖ ≤ ((56*n+2112*n^2)*b)*G ∧ ‖U.symm v - v‖ ≤ ((56*n+2112*n^2)*b)*G := by
  intro n T d b hSmall hLog
  let r := faceOneDate_phaseRows q p
  let r' := faceOneDate_phaseRows q' p'
  let rows := Sum.elim r r'
  have hr := faceOneDate_phaseRows_valid hStart
  have hr' := faceOneDate_phaseRows_valid hEnd
  have hRows (j : (ι ⊕ ι) ⊕ (ι ⊕ ι)) : Amplitude (rows j) := by
    cases j with
    | inl i => exact hr i
    | inr i => exact hr' i
  let C := chooseChart rows hRows
  let A₀ := amplitudeOperator r
  let A₁ := amplitudeOperator r'
  have hMem₀ := amplitudeOperator_mem r rows
    (fun j => Submodule.subset_span (Set.mem_range_self (Sum.inl j)))
  have hMem₁ := amplitudeOperator_mem r' rows
    (fun j => Submodule.subset_span (Set.mem_range_self (Sum.inr j)))
  have hMemΔ (a : EuclideanSpace ℝ (ι ⊕ ι)) : (A₁ - A₀) a ∈ commonSpan rows :=
    Submodule.sub_mem _ (hMem₁ a) (hMem₀ a)
  let A := C.coordinateMap A₀ hMem₀
  let A' := C.coordinateMap A₁ hMem₁
  let Δ := C.coordinateMap (A₁ - A₀) hMemΔ
  have hAdd : A + Δ = A' := by
    ext1 a
    change C.coordinates ⟨A₀ a, hMem₀ a⟩ +
      C.coordinates ⟨A₁ a - A₀ a, hMemΔ a⟩ = C.coordinates ⟨A₁ a, hMem₁ a⟩
    rw [← map_add]
    congr 1
    apply Subtype.ext
    change A₀ a + (A₁ a - A₀ a) = A₁ a
    abel
  let J₀ := faceOneDate_phaseUnit ι
  have hForm₀ : frameForm (↑(positionMomentumUnit C.n)) A = J₀ :=
    C.frameForm_coordinateMap A₀ hMem₀ ↑J₀ (faceOneDate_phaseRows_form hStart)
  have hForm₁ : frameForm (↑(positionMomentumUnit C.n)) (A + Δ) = J₀ := by
    rw [hAdd]
    exact C.frameForm_coordinateMap A₁ hMem₁ ↑J₀ (faceOneDate_phaseRows_form hEnd)
  have hT : 1 ≤ T := le_add_of_nonneg_right (by dsimp only [n]; positivity)
  have hAn : ‖A‖ ≤ T := by
    rw [C.coordinateMap_norm]
    exact (stationMove_phaseRows_opNorm_le hM (fun i => (hStart.1 i).1)
      (fun i => (hStart.1 i).2) hNorm).trans (le_add_of_nonneg_left zero_le_one)
  have hΔ : ‖Δ‖ ≤ d := by
    rw [C.coordinateMap_norm]
    change ‖amplitudeOperator r' - amplitudeOperator r‖ ≤ d
    rw [← amplitudeOperator_sub r r' hr hr']
    have hRowsSub : (fun j => r' j - r j) =
        faceOneDate_phaseRows (fun j => q' j - q j) (fun j => p' j - p j) := by
      funext j
      cases j <;> simp only [r, r', faceOneDate_phaseRows, Sum.elim_inl, Sum.elim_inr, smul_sub]
    rw [hRowsSub]
    exact stationMove_phaseRows_opNorm_le hη
      (fun i => amplitude_sub (hEnd.1 i).1 (hStart.1 i).1)
      (fun i => amplitude_sub (hEnd.1 i).2 (hStart.1 i).2) hDiff
  have hd₀ := (norm_nonneg Δ).trans hΔ
  have hdT : d ≤ T := by
    have h := mul_le_mul_of_nonneg_right hT hd₀
    have hd₁ : d ≤ 1 := by nlinarith only [h, hSmall]
    exact hd₁.trans hT
  have hInv := (faceOneDate_phaseUnit_bounds ι).2
  have hJn : ‖(↑(positionMomentumUnit C.n) : Phase C.n →L[ℝ] Phase C.n)‖ ≤ 1 :=
    (faceOneDate_phaseUnit_bounds (Fin C.n)).1
  have hDef : ‖(↑J₀⁻¹ : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι))‖ *
      (‖(↑(positionMomentumUnit C.n) : Phase C.n →L[ℝ] Phase C.n)‖ *
        (2 * ‖A‖ + ‖Δ‖) * ‖Δ‖) ≤ 1/2 := by
    calc
      _ ≤ (1 : ℝ) * (1 * (2 * T + d) * d) := by gcongr
      _ ≤ 3 * T * d := by nlinarith only [mul_le_mul_of_nonneg_right hdT hd₀]
      _ ≤ _ := hSmall
  let majorant := transportMajorant (positionMomentumUnit C.n) J₀ A Δ
  have hb : (majorant : ℝ) ≤ b := stationMove_majorant_le J₀ A Δ hInv hT hAn hΔ hdT hSmall
  have hDim : (C.n : ℝ) ≤ 4 * n := by
    have h := C.dimension_le
    simp only [Fintype.card_sum] at h
    have hh : (C.n : ℝ) ≤ (((Fintype.card ι + Fintype.card ι) +
        (Fintype.card ι + Fintype.card ι) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hh
    dsimp only [n]
    linarith only [hh]
  have hRate : blockRate C.n majorant ≤ (56*n+2112*n^2)*b := by
    unfold blockRate
    calc
      _ ≤ (14 * (4*n) + 132 * (4*n)^2) * b := by gcongr
      _ = _ := by ring
  obtain ⟨U, hWeyl, _, hGraph⟩ :=
    faceOneDate_metaplectic_of_chart C x J₀ A Δ hForm₀ hForm₁ hDef (hb.trans hLog) hRate
  refine ⟨U, fun a v => hWeyl a _ _ (amplitudeCombination_valid r hr a)
    (amplitudeCombination_valid r' hr' a) ?_ ?_ v, hGraph⟩
  · rw [ampLp_amplitudeCombination r hr a, C.ampLp_coordinateMap]
  · rw [ampLp_amplitudeCombination r' hr' a, hAdd, C.ampLp_coordinateMap]

end QG.Scalar.Measurements.Stations
