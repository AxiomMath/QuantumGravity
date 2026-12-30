import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateMetaplecticRows
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateMetaplecticTransport

/-! Ordinary norm feasibility and discrepancy on the supplied physical rows. -/

noncomputable section

open scoped Classical InnerProductSpace Matrix.Norms.L2Operator NNReal
open QG.ScalarModel QG.Boson QG.Recognition
open QG.Canonical.CompactModes (numberGraph)

namespace QG.Scalar.Laboratory

local instance : InnerProductSpace ℝ RealFrameAmbient := InnerProductSpace.complexToReal

open QG.Scalar.Evaporation.TerminalSymplecticPath (frameForm)
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open QG.Scalar.Evaporation.TerminalQuadraticFrameCoordinates
open QG.Scalar.Evaporation.TerminalQuadraticCompactTransport
open QG.Scalar.Evaporation.TerminalQuadraticBlockRates (blockRate)

private abbrev PhaseMap (n : ℕ) :=
  QG.Scalar.Evaporation.TerminalQuadraticGraph.Phase n →L[ℝ] QG.Scalar.Evaporation.TerminalQuadraticGraph.Phase n

/-- The constant from the bounded finite-dimensional symplectic generator. -/
def faceOneDate_metaplecticFactor : ℝ :=
  9 * Real.exp 4 * (4 * Real.exp 4 + (2 * Real.exp 4) ^ 3)

theorem faceOneDate_metaplecticFactor_nonneg : 0 ≤ faceOneDate_metaplecticFactor := by
  unfold faceOneDate_metaplecticFactor
  positivity

private theorem metaplectic_majorant_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (J₀ : (E →L[ℝ] E)ˣ) (A Δ : E →L[ℝ] QG.Scalar.Evaporation.TerminalQuadraticGraph.Phase n)
    (hInv : ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ ≤ 1) (hA : ‖A‖ ≤ 1) {d : ℝ}
    (hd : ‖Δ‖ ≤ d) (hd₁ : d ≤ 1) :
    (transportMajorant (positionMomentumUnit n) J₀ A Δ : ℝ) ≤ faceOneDate_metaplecticFactor * d := by
  let J := positionMomentumUnit n
  have hJ : ‖(↑J : PhaseMap n)‖ ≤ 1 := (faceOneDate_phaseUnit_bounds (Fin n)).1
  have hJi : ‖(↑J⁻¹ : PhaseMap n)‖ ≤ 1 := (faceOneDate_phaseUnit_bounds (Fin n)).2
  let k := ‖(↑J : PhaseMap n)‖
  let N := ‖A‖ + ‖Δ‖
  let s := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (2 * k * N * ‖Δ‖)
  let l := N * Real.exp s
  let v := (‖Δ‖ + N * s) * Real.exp s
  let q := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (l * k)
  have hd₀ := (norm_nonneg Δ).trans hd
  have hN : N ≤ 2 := by dsimp only [N]; linarith
  have hs : s ≤ 4 * d := by
    calc
      _ ≤ (1 : ℝ) * (2 * 1 * 2 * d) := by dsimp only [s]; gcongr
      _ = _ := by ring
  have hexp : Real.exp s ≤ Real.exp 4 := Real.exp_le_exp.mpr (hs.trans (by linarith))
  have hl : l ≤ 2 * Real.exp 4 := by dsimp only [l]; gcongr
  have hv : v ≤ (9 * d) * Real.exp 4 := by
    have hx : ‖Δ‖ + N * s ≤ 9 * d := by
      have hNs : N * s ≤ 2 * (4 * d) := mul_le_mul hN hs (by positivity) (by norm_num)
      linarith
    dsimp only [v]
    gcongr
  have hq : q ≤ 2 * Real.exp 4 := by
    calc
      _ ≤ (1 : ℝ) * ((2 * Real.exp 4) * 1) := by dsimp only [q]; gcongr
      _ = _ := by ring
  change ‖(↑J⁻¹ : PhaseMap n)‖ * (k * v * (2 * q + q ^ 2 * l)) ≤ _
  calc
    _ ≤ (1 : ℝ) * (1 * (9 * d * Real.exp 4) *
        (2 * (2 * Real.exp 4) + (2 * Real.exp 4) ^ 2 * (2 * Real.exp 4))) := by gcongr
    _ = _ := by unfold faceOneDate_metaplecticFactor; ring

/-- The sum of the signed physical L² row errors uses the actual
already normalized Cauchy endpoints. -/
def faceOneDate_metaplecticOmission {ι : Type*} [Fintype ι] (q p q' p' : ι → Amp) : ℝ :=
  ∑ j : ι ⊕ ι, ‖ampLp (faceOneDate_phaseRows q' p' j - faceOneDate_phaseRows q p j)‖

/-- Uniform ordinary discrepancy price after the joint chart bound of
four active complex dimensions per supplied real Cauchy pair. -/
def faceOneDate_metaplecticPrice (n : ℕ) (d : ℝ) : ℝ :=
  (56 * (n : ℝ) + 2112 * (n : ℝ)^2) * (faceOneDate_metaplecticFactor * d)

/-- Transport the actual Gram-corrected physical quadratures, measuring
both discrepancies on the original ordinary Fock space. The choice of
unitary uses the actual omission and is common to every payload. -/
theorem faceOneDate_metaplectic_of_physicalRows {ι : Type} [Fintype ι]
    {c : Constants} (x : Realized c) (q p q' p' : ι → Amp)
    (hStart : Shift q p) (hEnd : Shift q' p')
    (hOrtho : Orthonormal ℝ (fun j => ampLp (faceOneDate_phaseRows q p j)))
    (hSmall : 3 * faceOneDate_metaplecticOmission q p q' p' ≤ 1/2)
    (hLog : faceOneDate_metaplecticFactor * faceOneDate_metaplecticOmission q p q' p' ≤
      Real.log (3 / 2)) :
    let d := faceOneDate_metaplecticOmission q p q' p'
    let δ := faceOneDate_metaplecticPrice (Fintype.card ι) d
    ∃ V₀ : Unitary x.H x.H,
      (∀ a v, V₀ (x.F.D (amplitudeCombination (faceOneDate_phaseRows q p) a) v) =
        x.F.D (amplitudeCombination (faceOneDate_phaseRows q' p') a) (V₀ v)) ∧
      ‖V₀.symm (originalSectors x).vac - (originalSectors x).vac‖ ≤ δ ∧
      ∀ v G, numberGraph x v G →
        ‖V₀ v - v‖ ≤ δ * G ∧ ‖V₀.symm v - v‖ ≤ δ * G := by
  intro d δ
  let r := faceOneDate_phaseRows q p
  let r' := faceOneDate_phaseRows q' p'
  let rows := Sum.elim r r'
  have hr (j : ι ⊕ ι) : Amplitude (r j) := faceOneDate_phaseRows_valid hStart j
  have hr' (j : ι ⊕ ι) : Amplitude (r' j) := faceOneDate_phaseRows_valid hEnd j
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
  let B := C.coordinateMap A₁ hMem₁
  let Δ := C.coordinateMap (A₁ - A₀) hMemΔ
  have hAdd : A + Δ = B := by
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
  have hAn : ‖A‖ ≤ 1 := (C.coordinateMap_norm _ _).trans_le (faceOneDate_phaseRows_opNorm_le r hOrtho)
  have hΔ : ‖Δ‖ ≤ d := by
    rw [C.coordinateMap_norm, ← amplitudeOperator_sub r r' hr hr']
    have hd₀ : 0 ≤ d := by
      dsimp only [d, faceOneDate_metaplecticOmission]
      positivity
    refine ContinuousLinearMap.opNorm_le_bound _ hd₀ fun a => ?_
    change ‖∑ j, a j • ampLp (r' j - r j)‖ ≤ d * ‖a‖
    calc
      _ ≤ ∑ j, ‖a j • ampLp (r' j - r j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖ampLp (r' j - r j)‖ * ‖a‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le a j) (norm_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; rfl
  have hPos := (norm_nonneg Δ).trans hΔ
  have hd₁ : d ≤ 1 := by linarith
  have hInv := (faceOneDate_phaseUnit_bounds ι).2
  have hJn : ‖(↑(positionMomentumUnit C.n) : PhaseMap C.n)‖ ≤ 1 :=
    (faceOneDate_phaseUnit_bounds (Fin C.n)).1
  have hDef : ‖(↑J₀⁻¹ : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι))‖ *
      (‖(↑(positionMomentumUnit C.n) : PhaseMap C.n)‖ * (2 * ‖A‖ + ‖Δ‖) * ‖Δ‖) ≤ 1/2 := by
    calc
      _ ≤ (1 : ℝ) * (1 * (2 * 1 + d) * d) := by gcongr
      _ ≤ 3 * d := by nlinarith [mul_nonneg (sub_nonneg.mpr hd₁) hPos]
      _ ≤ _ := hSmall
  let b := transportMajorant (positionMomentumUnit C.n) J₀ A Δ
  have hb : (b : ℝ) ≤ faceOneDate_metaplecticFactor * d := metaplectic_majorant_le J₀ A Δ hInv hAn hΔ hd₁
  have hDim : (C.n : ℝ) ≤ 4 * (Fintype.card ι : ℝ) := by
    have h := C.dimension_le
    simp only [Fintype.card_sum] at h
    have hh : (C.n : ℝ) ≤ (((Fintype.card ι + Fintype.card ι) +
        (Fintype.card ι + Fintype.card ι) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hh
    linarith
  have hRate : blockRate C.n b ≤ δ := by
    unfold blockRate
    calc
      _ ≤ (14 * (4 * (Fintype.card ι : ℝ)) + 132 * (4 * (Fintype.card ι : ℝ))^2) *
          (faceOneDate_metaplecticFactor * d) := by gcongr
      _ = δ := by dsimp [δ, faceOneDate_metaplecticPrice]; ring
  obtain ⟨V₀, hWeyl, hVac, hGraph⟩ :=
    faceOneDate_metaplectic_of_chart C x J₀ A Δ hForm₀ hForm₁ hDef (hb.trans hLog) hRate
  refine ⟨V₀, fun a v => hWeyl a _ _ (amplitudeCombination_valid r hr a)
    (amplitudeCombination_valid r' hr' a) ?_ ?_ v, hVac, hGraph⟩
  · rw [ampLp_amplitudeCombination r hr a, C.ampLp_coordinateMap]
  · rw [ampLp_amplitudeCombination r' hr' a, hAdd, C.ampLp_coordinateMap]

end QG.Scalar.Laboratory
