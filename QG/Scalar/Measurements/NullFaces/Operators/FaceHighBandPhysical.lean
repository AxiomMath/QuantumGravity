import QG.Scalar.Measurements.NullFaces.Operators.FaceHighBandFibre
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteBandCuts

/-! Identify the projected physical cubic before normal ordering. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson

open private whiteCut whiteCut_real from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteBandCuts

/-- The high-frequency projection in the real white one-particle space. -/
def faceHighBandWhite {h : Space3 → ℝ} (hm : Measurable h)
    (he : ∀ k, h (-k) = h k) (R : ℝ) (u : realFrameSpace) : realFrameSpace :=
  whiteCut {k | R < h k} (measurableSet_lt measurable_const hm)
    (fun k => by change R < h (-k) ↔ R < h k; rw [he k]) u

theorem faceHighBandWhite_rep {h : Space3 → ℝ} (hm : Measurable h) (he : ∀ k, h (-k) = h k)
    (R : ℝ) (u : realFrameSpace) :
    frameRep (faceHighBandWhite hm he R u) =ᵐ[volume] {k | R < h k}.indicator (frameRep u) :=
  realFrameOfAmp_rep _ (whiteCut_real _ (measurableSet_lt measurable_const hm)
    (fun k => by change R < h (-k) ↔ R < h k; rw [he k]) u)

/-- Identification of the high-band spin symbol in the three original
white slots of the installed physical primitive. -/
theorem faceHighBandSymbol_trilinear {c : Constants} (A : Shear c) {L : ℝ} (hL : 0 < L)
    {K : Shell 3 → Spins 3 → ℂ}
    (hK : ∀ u v w, A.A u v w = (∑ a : Spins 3, ∫ p,
      spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
        (frameRep u) (frameRep v) (frameRep w) p).re)
    {h : Space3 → ℝ} (hm : Measurable h) (he : ∀ k, h (-k) = h k) (R : ℝ)
    (u v w : realFrameSpace) :
    (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2)
      (fun k => faceHighBandSymbol h R L K k a) (frameRep u) (frameRep v) (frameRep w) p).re =
      6 * A.A (resetDilateReal hL (faceHighBandWhite hm he R u))
        (resetDilateReal hL (faceHighBandWhite hm he R v))
        (resetDilateReal hL (faceHighBandWhite hm he R w)) := by
  rw [resetComovingTrilinear_eq A hL hK]
  let B : Set Space3 := {k | R < h k}
  let Q := faceHighBandWhite hm he R
  have hEq (a : Spins 3) (p : Space3 × Space3) :
      spinTriple (a 0) (a 1) (a 2) (fun k => faceHighBandSymbol h R L K k a)
          (frameRep u) (frameRep v) (frameRep w) p =
        6 * spinTriple (a 0) (a 1) (a 2) (fun k => resetComovingSymbol L K k a)
          (B.indicator (frameRep u)) (B.indicator (frameRep v)) (B.indicator (frameRep w)) p := by
    have hb : (∀ i, R < h (planeTriple p i)) ↔ p.1 ∈ B ∧ p.2 ∈ B ∧ (-p.1-p.2) ∈ B := by
      constructor
      · exact fun hAll => ⟨hAll 0, hAll 1, hAll 2⟩
      · intro hp i
        fin_cases i
        · exact hp.1
        · exact hp.2.1
        · exact hp.2.2
    by_cases h₁ : p.1 ∈ B <;> by_cases h₂ : p.2 ∈ B <;> by_cases h₃ : -p.1 - p.2 ∈ B <;>
      simp [spinTriple, faceHighBandSymbol, hb, h₁, h₂, h₃, mul_assoc]
  simp_rw [hEq, integral_const_mul, ← Finset.mul_sum, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  congr 2
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  exact spinTriple_congr _ _ _ _
    ((faceHighBandWhite_rep hm he R u).symm.mono fun k hk => congrFun hk (a 0))
    ((faceHighBandWhite_rep hm he R v).symm.mono fun k hk => congrFun hk (a 1))
    ((faceHighBandWhite_rep hm he R w).symm.mono fun k hk => congrFun hk (a 2))

/-- Uniformity at the original physical symbol, with the coefficient chosen
before the regulator, threshold and incident profile. -/
theorem facePhysicalHighBand_firstLeg (c : Constants) :
    ∃ C > (0 : ℝ), ∀ A : Shear c, ∃ K : Shell 3 → Spins 3 → ℂ,
      (∀ k a (σ : Equiv.Perm (Fin 3)), K (k ∘ σ) (a ∘ σ) = K k a) ∧
      (∀ u v w, A.A u v w = (∑ a : Spins 3, ∫ p,
        spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
          (frameRep u) (frameRep v) (frameRep w) p).re) ∧
      ∀ {L : ℝ}, 1 ≤ L → ∀ {h : Space3 → ℝ}, Measurable h → ∀ (R : ℝ) (a : Spins 3)
        (u : Amp), Amplitude u →
        let G := firstLeg (a 0) (fun k => faceHighBandSymbol h R L K k a) u
        MemLp G 2 volume ∧ (∫ p, ‖G p‖ ^ 2) ≤ C * normAmp u ^ 2 := by
  obtain ⟨D, _, hD⟩ := resetPhysicalSymbol_exists c
  refine ⟨36 * faceFibreConstant D + 1,
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (mul_nonneg (by norm_num) (faceFibreConstant_nonneg D))),
    fun A => ?_⟩
  obtain ⟨K, hKm, hSymm, hK, hId⟩ := hD A
  refine ⟨K, hSymm, hId, fun {L} hL {h} hm R a u hu => ?_⟩
  obtain ⟨hMem, hMass⟩ := faceHighBand_firstLeg A.cut hL hKm hK hm R a hu
  exact ⟨hMem, hMass.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (sq_nonneg _))⟩

end QG.Scalar.Laboratory
