import QG.Scalar.Measurements.NullFaces.Operators.FaceSystemCutGraph
import QG.Scalar.Measurements.NullFaces.Operators.FaceSystemIncidentDifference
import QG.Scalar.Measurements.NullFaces.Operators.FaceOrdinaryCutDifference
import QG.Scalar.Fields.Operators.Lines

/-! Compare the original selected ordinary profile with its replacing
native projected profile on the same dyadic cut. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition QG.Spectral

set_option maxHeartbeats 1700000 in
/-- The ordinary-minus-replacing correction splits into the ordinary
Stone action at `f-g` and the signed physical Wick form at the incident
shift of `g-f`. The low-band support belongs to the original profile. -/
theorem faceProjectedSystem_setting_difference {H : Hilbert} {c : Constants}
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
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hfW : Amplitude (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) f))
    (hgW : Amplitude (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) g))
    (hLow : ∀ᵐ k ∂volume, R < c.hbar * ‖k‖ → f k = 0) (D : ℝ) :
    let S := faceFockSectors F
    let P := (faceStepEnergy F (faceDyadicSymbol_measurable c.hbar R)).P (Iic D)
    let G := fun {d e : ℕ} (de : d + e = 2) =>
      faceHighBandPairKernel de (fun k => c.hbar * ‖k‖) R L K (frameRep (shift (g-f)))
    ∃ T X U : Op H, ∀ x, P x = x →
      Graph (a.spectrum c.hbar S b hg).operator x (X x) ∧
      (∀ Y : Spectrum H, Stone Y (fun t : ℝ => S.displacement (t • f)) → Graph Y.operator x (T x)) ∧
      (∀ Y : Spectrum H, Stone Y (fun t : ℝ => S.displacement (t • (f-g))) → Graph Y.operator x (U x)) ∧
      ∀ y, ⟪y,T x - X x - U x⟫_ℂ = -(1 / (2 * (c.hbar : ℂ))) *
        (normal S (G (d := 2) (e := 0) rfl) y x -
          2 * normal S (G (d := 1) (e := 1) rfl) y x +
          normal S (G (d := 0) (e := 2) rfl) y x) := by
  intro S P G
  obtain ⟨T, O₁, hT⟩ := faceOrdinaryCut_difference F (zero_lt_one.trans_le hR) D hf hg hfW hgW
  obtain ⟨O₂, X, hX, hO₂⟩ := faceProjectedSystem_cut_graph F A b hR hL hKm hKb hK a ha hg hgW D
  obtain ⟨Y, hY⟩ := stone_exists _ (QG.Scalar.Fields.ordinary_line S hg)
    (QG.Scalar.Fields.ordinary_continuous S hg)
  refine ⟨T, X, T - O₁, fun x hx => ⟨(hX x hx).1, (hT x hx).1, (hT x hx).2.2, fun y => ?_⟩⟩
  have hO : O₁ x = O₂ x := graphUnique ((hT x hx).2.1 Y hY) (hO₂ Y hY x hx)
  have he (k : Space3) : c.hbar * ‖-k‖ = c.hbar * ‖k‖ := by simp
  have hDiff {d e : ℕ} (de : d + e = 2) :
      normal S (G de) y x =
        normal S (faceHighBandPairKernel de (fun k => c.hbar * ‖k‖) R L K (frameRep (shift g))) y x :=
    faceHighBandNormal_incident_sub S de he R L K hf hg hLow x y
  rw [sub_apply, hO, show T x - X x - (T x - O₂ x) = -(X x - O₂ x) by abel,
    inner_neg_right, (hX x hx).2 y, hDiff, hDiff, hDiff]
  change -(_ * _) = -_ * _
  ring

end QG.Scalar.Laboratory
