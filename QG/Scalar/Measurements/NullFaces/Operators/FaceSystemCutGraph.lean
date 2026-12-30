import QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedSystem
import QG.Scalar.Measurements.NullFaces.Operators.FaceHighBandPairs
import QG.Scalar.Measurements.NullFaces.Operators.FaceSystemInverseForm
import QG.Scalar.Measurements.NullFaces.Operators.FaceSystemDyadicWeight
import QG.Scalar.Fields.Operators.Ordinary

/-! The native projected system generator on the original dyadic
spectral cut, with its exact three normal-order coefficients. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition

private theorem faceCubic_difference (a : FaceWickCubic) (r u v : realFrameSpace) :
    a.A r u u - 2 * a.A r u v + a.A r v v = a.A r (v-u) (v-u) := by
  simp only [map_sub, sub_apply, a.swap₂ r v u]
  ring

private theorem faceNormalCut_graph {H : Hilbert} (S : Sectors H) {h : ℝ}
    (hh : 0 < h) {E : Spectrum H} (hE : E.nonnegative)
    (hCore : S.AnnularCore h (E.power 1)) (O N : Op H)
    {f : Amp} (hf : Amplitude f)
    (hO : ∀ (u v : realFrameSpace) w, graphInverse E 1 w = S.expVec (configuration v) →
      ⟪S.expVec (configuration u),O w⟫_ℂ = -Complex.I *
        (pairAmp (configuration u) f - pairAmp f (configuration v)) *
          Complex.exp (pairAmp (configuration u) (configuration v)))
    (a : FaceWickCubic) (b : WhiteBasis)
    (hN : ∀ (u v : realFrameSpace) w, graphInverse E 1 w = S.expVec (configuration v) →
      ⟪S.expVec (configuration u),N w⟫_ℂ = (3 / (h : ℂ)) * a.A (shift f) (v-u) (v-u) *
        Complex.exp (pairAmp (configuration u) (configuration v))) :
    (∀ w, Graph (a.spectrum h S b hf).operator (graphInverse E 1 w) ((O + N) w)) ∧
    ∀ Y : Spectrum H, Stone Y (fun t : ℝ => S.displacement (t • f)) →
      ∀ w, Graph Y.operator (graphInverse E 1 w) (O w) := by
  constructor
  · apply faceCoherentGraph_extend S hh hE hCore (O + N)
    intro v
    obtain ⟨y, hy, hyPair⟩ := a.coherent_graph h S b hf v
    refine ⟨y, hy, fun w u hw => ?_⟩
    simp only [add_apply, inner_add_right, hO u v w hw, hN u v w hw, hyPair, FaceWickCubic.symbol, add_mul]
  · intro Y hY
    apply faceCoherentGraph_extend S hh hE hCore O
    intro v
    obtain ⟨y, hy, hyPair⟩ := QG.Scalar.Fields.ordinary_graph S hf (config_valid v) hY
    exact ⟨y, hy, fun w u hw => (hO u v w hw).trans (hyPair (config_valid u)).symm⟩

set_option maxHeartbeats 2600000 in
/-- The replacing system Stone action is bounded on the original dyadic
cut. Subtracting the ordinary action leaves the three projected Wick
normal orderings with the signed coefficient from the right multiplier.
The deterministic ordinary displacement has the indicated weighted domain. -/
theorem faceProjectedSystem_cut_graph {H : Hilbert} {c : Constants}
    (F : Fock H c.hbar) (A : Shear c) (b : WhiteBasis) {R L C : ℝ}
    (hR : 1 ≤ R) (hL : 1 ≤ L)
    {K : Shell 3 → Spins 3 → ℂ}
    (hKm : ∀ a, Measurable fun k => K k a)
    (hKb : ∀ k a, ‖K k a‖ ≤ C * resetCutRatio A.cut k)
    (hK : ∀ u v w, A.A u v w = (∑ a : Spins 3, ∫ p,
      spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
        (frameRep u) (frameRep v) (frameRep w) p).re)
    (a : FaceWickCubic)
    (ha : ∀ u v w,
      let h := fun k : Space3 => c.hbar * ‖k‖
      let hm : Measurable h := by dsimp [h]; fun_prop
      let he : ∀ k, h (-k) = h k := by simp [h]
      let V := fun z => resetDilateReal (zero_lt_one.trans_le hL) (faceHighBandWhite hm he R z)
      a.A u v w = A.A (V u) (V v) (V w))
    {f : Amp} (hf : Amplitude f)
    (hfw : Amplitude (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) f))
    (D : ℝ) :
    let S := faceFockSectors F
    let h := fun k : Space3 => c.hbar * ‖k‖
    let G := fun {d e : ℕ} (de : d + e = 2) => faceHighBandPairKernel de h R L K (frameRep (shift f))
    ∃ O X : Op H,
        (∀ x, (faceStepEnergy F (faceDyadicSymbol_measurable c.hbar R)).P (Iic D) x = x →
          Graph (a.spectrum c.hbar S b hf).operator x (X x) ∧
          ∀ z, ⟪z, X x - O x⟫_ℂ = (1 / (2 * (c.hbar : ℂ))) *
            (normal S (G (d := 2) (e := 0) rfl) z x -
              2 * normal S (G (d := 1) (e := 1) rfl) z x +
              normal S (G (d := 0) (e := 2) rfl) z x)) ∧
        ∀ Y : Spectrum H, Stone Y (fun t : ℝ => S.displacement (t • f)) →
          ∀ x, (faceStepEnergy F (faceDyadicSymbol_measurable c.hbar R)).P (Iic D) x = x →
            Graph Y.operator x (O x) := by
  intro S h G
  have hm : Measurable h := by dsimp [h]; fun_prop
  have he (k : Space3) : h (-k) = h k := by simp [h]
  let E := S.jointEnergy c.hbar 0
  have hE : PowerScale S c.hbar E := S.jointScale c.quantum le_rfl
  let I := graphInverse E
  have hNonneg (k : Space3) : 0 ≤ h k := mul_nonneg c.quantum.le (norm_nonneg _)
  have hPos (k : Space3) (hk : k ≠ 0) : 0 < h k := mul_pos c.quantum (norm_pos_iff.mpr hk)
  have hWaves : InverseWaves S h I := by
    have hleg : leg c.hbar 0 = h := funext fun k => by simp [leg, h]
    rw [← hleg]
    exact faceJointInverseWaves S c.quantum
  obtain ⟨O, hO⟩ := faceLinearInverse_form S hm hNonneg hPos hWaves hf
    (faceDyadicWeightedAmplitude c (zero_lt_one.trans_le hR) hf hfw)
  have hfReal := (frameRep_real (shift f)).1
  have hMem {d e : ℕ} (de : d + e = 2) :=
    faceHighBandPair_weighted de (ω := h) hm hm he R
      (fun _ hk => hR.trans hk.le) A.cut hL hKm hKb hfReal
  have hPair {d e : ℕ} (de : d + e = 2) :
      ∃ T : Op H, ∀ z w, ⟪z,T w⟫_ℂ = normal S (G de) z (I 1 w) :=
    faceWickInverse_form S hm hNonneg hPos hWaves (by omega)
      (hMem de).1 (hMem de).2.1
  obtain ⟨T20, h20⟩ := hPair (d := 2) (e := 0) rfl
  obtain ⟨T11, h11⟩ := hPair (d := 1) (e := 1) rfl
  obtain ⟨T02, h02⟩ := hPair (d := 0) (e := 2) rfl
  let N := (1 / (2 * (c.hbar : ℂ))) • (T20 - (2 : ℂ) • T11 + T02)
  have hN (z w : H.E) : ⟪z,N w⟫_ℂ = (1 / (2 * (c.hbar : ℂ))) *
      (normal S (G (d := 2) (e := 0) rfl) z (I 1 w) -
        2 * normal S (G (d := 1) (e := 1) rfl) z (I 1 w) +
        normal S (G (d := 0) (e := 2) rfl) z (I 1 w)) := by
    simp only [N, smul_apply, add_apply, sub_apply, inner_add_right, inner_sub_right,
      inner_smul_right, h20, h11, h02]
  have hSymbol {d e : ℕ} (de : d + e = 2) (u v : realFrameSpace) :
      symbol (G de) (configuration u) (configuration v) =
        ((6 * a.A (shift f) (if 0 < d then u else v) (if 1 < d then u else v) : ℝ) : ℂ) := by
    rw [ha]
    simpa only [Complex.ofReal_mul] using
      (faceHighBandPair_symbol A (zero_lt_one.trans_le hL) hK hm he R de (shift f) u v
        (fun i => (faceHighBand_firstLeg A.cut hL hKm hKb hm R i hfReal).1))
  have hNP (u v : realFrameSpace) (w : H.E) (hw : I 1 w = S.expVec (configuration v)) :
      ⟪S.expVec (configuration u),N w⟫_ℂ = (3 / (c.hbar : ℂ)) * a.A (shift f) (v-u) (v-u) *
        Complex.exp (pairAmp (configuration u) (configuration v)) := by
    rw [hN, hw, normal_coherent S (hMem (d := 2) (e := 0) rfl).1 (config_valid u) (config_valid v),
      normal_coherent S (hMem (d := 1) (e := 1) rfl).1 (config_valid u) (config_valid v),
      normal_coherent S (hMem (d := 0) (e := 2) rfl).1 (config_valid u) (config_valid v)]
    let p := configuration u
    let q := configuration v
    let overlap := Complex.exp (pairAmp p q)
    change (1 / (2 * (c.hbar : ℂ))) *
      (symbol (G (d := 2) (e := 0) rfl) p q * overlap -
        2 * (symbol (G (d := 1) (e := 1) rfl) p q * overlap) +
        symbol (G (d := 0) (e := 2) rfl) p q * overlap) = _
    dsimp only [p, q]
    rw [hSymbol (d := 2) (e := 0) rfl u v, hSymbol (d := 1) (e := 1) rfl u v,
      hSymbol (d := 0) (e := 2) rfl u v]
    simp only [Nat.reduceLT, ite_true, ite_false]
    rw [← faceCubic_difference a (shift f) u v]
    push_cast
    ring
  obtain ⟨hX, hOrd⟩ := faceNormalCut_graph S c.quantum hE.nonnegative (hE.core zero_le_one)
    O N hf hO a b hNP
  obtain ⟨W, hW⟩ := faceDyadicCut_graphInverse F c.quantum (zero_lt_one.trans_le hR) D
  refine ⟨O.comp W, (O + N).comp W, fun x hx => ?_, fun Y hY x hx => ?_⟩
  · have hi : I 1 (W x) = x := hW x hx
    have hg := hX (W x)
    change Graph _ (I 1 (W x)) _ at hg
    rw [hi] at hg
    refine ⟨hg, fun z => ?_⟩
    simp only [ContinuousLinearMap.comp_apply, add_apply, add_sub_cancel_left, hN, hi]
  · have hg := hOrd Y hY (W x)
    rwa [hW x hx] at hg

end QG.Scalar.Laboratory
