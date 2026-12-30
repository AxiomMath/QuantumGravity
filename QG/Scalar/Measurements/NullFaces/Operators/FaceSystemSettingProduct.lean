import QG.Scalar.Measurements.NullFaces.Operators.FaceSystemSettingDifference
import QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryCutGraph

/-! The physical ordinary and replacing quadrature products on the same
combined dyadic cut, with the incident correction in the Wick term. -/

noncomputable section
open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition QG.Spectral QG.Witness

set_option maxHeartbeats 2400000 in
/-- The original, replacing and correction quadrature products have bounded
actions on one combined cut. The original-minus-replacing action, after
subtracting the linear correction, has the signed high-band Wick matrix
element with incident shift `g-f`, times the copied quadrature. -/
theorem faceProjectedSystem_setting_product {H Y : Hilbert} {c : Constants}
    {ι : Type} {u : ι → Amp} {s : Finset ι}
    (F : Fock H c.hbar) (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (J : Split H (faceSelectedFock F u s) Y)
    (B : Spectrum (faceSelectedFock F u s)) (w : s → ℝ) (hw : ∀ i, 0 < w i)
    (hB : ∀ t z, B.bounded (wave t) (faceSelectedExp F u s z) =
      faceSelectedExp F u s (faceStepCoordinates w t z))
    {R L C : ℝ} (hR : 1 ≤ R) (hL : 1 ≤ L) (D : ℝ)
    (A : Shear c) (white : WhiteBasis) {K : Shell 3 → Spins 3 → ℂ}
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
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hfW : Amplitude (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) f))
    (hgW : Amplitude (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) g))
    (hLow : ∀ᵐ k ∂volume, R < c.hbar * ‖k‖ → f k = 0)
    (E : Spectrum Y) (hE : ∀ x y,
      E.law (J.pair x y) = faceCombinedLaw (faceStepEnergy F (faceDyadicSymbol_measurable c.hbar R)) B x y)
    (O U : Spectrum H)
    (hO : Stone O (fun t : ℝ => (faceFockSectors F).displacement (t • f)))
    (hU : Stone U (fun t : ℝ => (faceFockSectors F).displacement (t • (f-g)))) :
    let S := faceFockSectors F
    let Q := a.spectrum c.hbar S white hg
    let P := (faceStepEnergy F (faceDyadicSymbol_measurable c.hbar R)).P (Iic D)
    let G := fun {d e : ℕ} (de : d + e = 2) =>
      faceHighBandPairKernel de (fun k => c.hbar * ‖k‖) R L K (frameRep (shift (g-f)))
    let Z := fun (i : s) (z : ℂ) =>
      faceAuxiliaryQuadratureCut (faceAuxiliaryOccupationBasis F hu hOrtho) w hw D R i z
    let Product := fun (M : Spectrum H) (i : s) (z : ℂ) =>
      (faceJointQuadratureSpectrum J M (faceAuxiliarySpectrum F hu i z)).mult faceQuadratureProduct
    ∃ T X V : Op H,
      (∀ x, P x = x → Graph U.operator x (V x)) ∧
      (∀ i : s, w i ≤ R → ∀ z : ℂ, ∀ v : Y.E, E.P (Iic D) v = v →
        Graph (Product O i z) v ((J.left.pull T * J.right.pull (Z i z)) v) ∧
        Graph (Product Q i z) v ((J.left.pull X * J.right.pull (Z i z)) v) ∧
        Graph (Product U i z) v ((J.left.pull V * J.right.pull (Z i z)) v)) ∧
      ∀ i : s, ∀ z : ℂ, ∀ x y : H.E, P x = x → ∀ v b : (faceSelectedFock F u s).E,
        ⟪J.pair y b,(J.left.pull (T - X - V) * J.right.pull (Z i z)) (J.pair x v)⟫_ℂ =
          (-(1 / (2 * (c.hbar : ℂ))) *
            (normal S (G (d := 2) (e := 0) rfl) y x -
              2 * normal S (G (d := 1) (e := 1) rfl) y x +
              normal S (G (d := 0) (e := 2) rfl) y x)) * ⟪b,Z i z v⟫_ℂ := by
  intro S Q P G Z Product
  obtain ⟨T, X, V, hDiff⟩ :=
    faceProjectedSystem_setting_difference F A white hR hL hKm hKb hK a ha hf hg hfW hgW hLow D
  have hω (k : Space3) : 0 ≤ faceDyadicSymbol c.hbar R k :=
    (mul_nonneg c.quantum.le (norm_nonneg _)).trans ((faceDyadicRound_bounds
      (zero_lt_one.trans_le hR) (mul_nonneg c.quantum.le (norm_nonneg k))).1)
  have productGraph (M : Spectrum H) (N : Op H)
      (hN : ∀ x, P x = x → Graph M.operator x (N x))
      (i : s) (hi : w i ≤ R) (z : ℂ) (v : Y.E) (hv : E.P (Iic D) v = v) :
      Graph (Product M i z) v ((J.left.pull N * J.right.pull (Z i z)) v) :=
    faceAuxiliary_joint_cut_graph F hu hOrtho B w hB J
      (faceDyadicSymbol_measurable c.hbar R) hω E hE hw i hi z M N hN v hv
  refine ⟨T, X, V, fun x hx => (hDiff x hx).2.2.1 U hU,
    fun i hi z v hv => ⟨?_, ?_, ?_⟩, fun i z x y hx v b => ?_⟩
  · exact productGraph O T (fun x hx => (hDiff x hx).2.1 O hO) i hi z v hv
  · exact productGraph Q X (fun x hx => (hDiff x hx).1) i hi z v hv
  · exact productGraph U V (fun x hx => (hDiff x hx).2.2.1 U hU) i hi z v hv
  · simp only [mul_apply_eq_comp, J.second, J.first, J.inner, sub_apply,
      (hDiff x hx).2.2.2 y, S, G]

end QG.Scalar.Laboratory
