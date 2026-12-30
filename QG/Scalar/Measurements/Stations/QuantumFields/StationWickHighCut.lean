import QG.Scalar.Measurements.Stations.QuantumFields.StationWickPull
import QG.Scalar.Measurements.NullFaces.Operators.FaceSystemCutGraph
import QG.Scalar.Measurements.NullFaces.Operators.FaceSettingQuadratureRows
import QG.Scalar.Measurements.NullFaces.Operators.FaceDyadicGreenWeight
import QG.Scalar.Laboratory.Resets.ResetPhysicalSymbol
import QG.Scalar.Fields.Operators.Lines
import QG.Spectral.SparseDisplacement

/-! A uniform time-one bound for the high-band station writer on the original energy cut. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition QG.Spectral QG.Scalar.Laboratory

open private frame_normAmp from QG.Boson.SpinForm
open private faceNormAmp_le_dyadicWeight faceQuadratureRowFibre_sq
  from QG.Scalar.Measurements.NullFaces.Operators.FaceSettingQuadratureRows
open private weyl_zero from QG.Scalar.Measurements.NullFaces.Operators.FaceWickCubic

set_option autoImplicit false

set_option maxHeartbeats 2400000 in
/-- On the original input energy cut, the high-band station Weyl increment is
bounded by the one-body inverse-square-root weighted norm. The constant is
uniform in the high threshold, dilation, incident amplitude and input vector. -/
theorem stationWickPull_high_weyl_cut_bound {c : Constants} {H : Hilbert}
    (F : Fock H c.hbar) (A : Shear c) (b : WhiteBasis) {d : ℝ} (hd : 0 ≤ d) :
    let W := fun k : Space3 => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹
    ∃ K > (0 : ℝ), ∀ (R : ℝ), 1 ≤ R → ∀ (L : ℝ) (hL : 1 ≤ L) (f : Amp),
      Amplitude f → Amplitude (weightAmp W f) → ∀ v : H.E,
      ‖(stationWickPull_high A (zero_lt_one.trans_le hL) R).weyl c.hbar
        (faceFockSectors F) b f (F.energy.P (Iic d) v) - F.energy.P (Iic d) v‖ ≤
        K * normAmp (weightAmp W f) * ‖v‖ := by
  intro W
  obtain ⟨C, _, hKernel⟩ := resetPhysicalSymbol_exists c
  obtain ⟨K, hKm, _, hKb, hK⟩ := hKernel A
  let D := 2 * d
  have hD : 0 ≤ D := mul_nonneg (by norm_num) hd
  let M := 9 * (1 + D)
  have hM : 0 < M := by dsimp [M]; positivity
  let B := faceQuadratureRowFibre C
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  let β : ℂ := 1 / (2 * (c.hbar : ℂ))
  let price := M * (2 + 8 * ‖β‖ * B)
  have hPrice : 0 < price := by dsimp only [price]; positivity
  refine ⟨price, hPrice, fun R hR L hL f hf hfW v => ?_⟩
  let a := stationWickPull_high A (zero_lt_one.trans_le hL) R
  let S := faceFockSectors F
  let x := F.energy.P (Iic d) v
  let h : Space3 → ℝ := fun k => c.hbar * ‖k‖
  let ω := faceDyadicSymbol c.hbar R
  have hm : Measurable h := by dsimp only [h]; fun_prop
  have he (k : Space3) : h (-k) = h k := by simp only [h, norm_neg]
  have hωm : Measurable ω := faceDyadicSymbol_measurable c.hbar R
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hRound (k : Space3) : h k ≤ ω k :=
    (faceDyadicRound_bounds hRpos (mul_nonneg c.quantum.le (norm_nonneg k))).1
  have hω (k : Space3) : 0 ≤ ω k :=
    (mul_nonneg c.quantum.le (norm_nonneg k)).trans (hRound k)
  have hωPos (k : Space3) (hk : k ≠ 0) : 0 < ω k :=
    (mul_pos c.quantum (norm_pos_iff.mpr hk)).trans_le (hRound k)
  have hωHigh (k : Space3) (hk : R < h k) : 1 ≤ ω k :=
    hR.trans (hk.le.trans (hRound k))
  have hx : (faceStepEnergy F hωm).P (Iic D) x = x :=
    faceDyadicEnergy_entryCut F c.quantum.le hRpos d v
  obtain ⟨hfDyadic, hWeight⟩ := faceDyadicWeight_of_continuous c.quantum.le hRpos hf hfW
  let g := normAmp (weightAmp (fun k => 1 + (Real.sqrt (ω k))⁻¹) f)
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  let G := fun {i j : ℕ} (ij : i + j = 2) =>
    faceHighBandPairKernel ij h R L K (frameRep (shift f))
  obtain ⟨O, X, hX, hO⟩ :=
    faceProjectedSystem_cut_graph F A b hR hL hKm hKb hK a
      (stationWickPull_high_eval A (zero_lt_one.trans_le hL) R) hf hfDyadic D
  obtain ⟨Y, hY⟩ := stone_exists _ (QG.Scalar.Fields.ordinary_line S hf)
    (QG.Scalar.Fields.ordinary_continuous S hf)
  obtain ⟨T, hT⟩ := faceOrdinaryCut_normal F hRpos D hf hfDyadic
  have hOrd : O x = T x := graphUnique (hO Y hY x hx) ((hT x hx).1 Y hY)
  have hRep {i j : ℕ} (hij : i + j ≤ 2) (U : Modes i × Modes j → ℂ)
      (hU : MemLp U 2 ((dm i).prod (dm j)))
      (hUW : MemLp (faceWickWeightedKernel ω U) 2 ((dm i).prod (dm j)))
      {N : ℝ} (hN : 0 ≤ N)
      (hMass : (∫ p, ‖faceWickWeightedKernel ω U p‖ ^ 2 ∂(dm i).prod (dm j)) ≤ N ^ 2) :
      ∃ V : Op H, ‖V x‖ ≤ M * N * ‖x‖ ∧
        ∀ z, ⟪z,V x⟫_ℂ = normal S U z x := by
    obtain ⟨V, hV, hPair⟩ := faceWickKernel_cut_exists F hω hωPos hωm hD hij U
      hU.aestronglyMeasurable hUW
    refine ⟨V, ?_, fun z => hPair z x hx⟩
    have hNorm := (Real.sqrt_le_sqrt hMass).trans_eq (Real.sqrt_sq hN)
    exact (V.le_opNorm x).trans (mul_le_mul_of_nonneg_right
      (hV.trans (mul_le_mul_of_nonneg_left hNorm hM.le)) (norm_nonneg _))
  obtain ⟨h10, h10W, h10Mass⟩ := faceOrdinaryCreation_mass ω hf hfDyadic
  obtain ⟨h01, h01W, h01Mass⟩ := faceOrdinaryLowering_mass ω hf hfDyadic
  obtain ⟨V10, n10, p10⟩ := hRep (by decide) (faceOrdinaryCreationKernel f)
    h10 h10W hg h10Mass.le
  obtain ⟨V01, n01, p01⟩ := hRep (by decide) (faceOrdinaryLoweringKernel f)
    h01 h01W hg h01Mass.le
  have hShift : normAmp (frameRep (shift f)) ≤ 2 * g := by
    rw [frame_normAmp]
    exact (shift_bound hf).trans
      (mul_le_mul_of_nonneg_left (faceNormAmp_le_dyadicWeight c R hf hfDyadic) (by norm_num))
  have hWick {i j : ℕ} (ij : i + j = 2) :
      ∃ V : Op H, ‖V x‖ ≤ M * (2 * B * g) * ‖x‖ ∧
        ∀ z, ⟪z,V x⟫_ℂ = normal S (G ij) z x := by
    obtain ⟨hG, hGW, hMass⟩ := faceHighBandPair_weighted ij hωm hm he R hωHigh
      A.cut hL hKm hKb (frameRep_real (shift f)).1
    apply hRep ij.le (G ij) hG hGW (by positivity)
    rw [← faceQuadratureRowFibre_sq] at hMass
    calc
      _ ≤ B^2 * normAmp (frameRep (shift f)) ^ 2 := hMass
      _ ≤ B^2 * (2 * g)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hShift 2) (sq_nonneg _)
      _ = _ := by ring
  obtain ⟨V20, n20, p20⟩ := hWick (i := 2) (j := 0) rfl
  obtain ⟨V11, n11, p11⟩ := hWick (i := 1) (j := 1) rfl
  obtain ⟨V02, n02, p02⟩ := hWick (i := 0) (j := 2) rfl
  have hOrdAction : O x = -Complex.I • (V10 x - V01 x) := by
    apply ext_inner_left ℂ
    intro z
    rw [hOrd, (hT x hx).2 z, inner_smul_right, inner_sub_right, p10, p01]
  have hWickAction : X x - O x = β • (V20 x - (2 : ℂ) • V11 x + V02 x) := by
    apply ext_inner_left ℂ
    intro z
    rw [(hX x hx).2 z, inner_smul_right, inner_add_right, inner_sub_right, inner_smul_right,
      p20, p11, p02]
  have hOrdNorm : ‖O x‖ ≤ 2 * (M * g * ‖x‖) := by
    rw [hOrdAction, norm_smul, norm_neg, Complex.norm_I, one_mul, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add n10 n01)
  have hWickNorm : ‖X x - O x‖ ≤ ‖β‖ * (4 * (M * (2 * B * g) * ‖x‖)) := by
    rw [hWickAction, norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ ‖V20 x‖ + ‖(2 : ℂ) • V11 x‖ + ‖V02 x‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ M * (2 * B * g) * ‖x‖ + 2 * (M * (2 * B * g) * ‖x‖) + M * (2 * B * g) * ‖x‖ := by
        rw [norm_smul, Complex.norm_ofNat]
        exact add_le_add (add_le_add n20 (mul_le_mul_of_nonneg_left n11 (by norm_num))) n02
      _ = _ := by ring
  have hGen : ‖X x‖ ≤ price * g * ‖x‖ := by
    calc
      ‖X x‖ = ‖O x + (X x - O x)‖ := by rw [add_comm (O x), sub_add_cancel]
      _ ≤ ‖O x‖ + ‖X x - O x‖ := norm_add_le _ _
      _ ≤ _ := (add_le_add hOrdNorm hWickNorm).trans_eq (by dsimp only [price]; ring)
  have hDisp : ‖a.weyl c.hbar S b f x - x‖ ≤ ‖X x‖ := by
    have hb := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := ‖X x‖)
      (f := fun t : ℝ => a.weyl c.hbar S b (t • f) x)
      (f' := fun t => Complex.I • a.weyl c.hbar S b (t • f) (X x))
      (fun t _ => (stoneAlong (a.stone c.hbar S b hf) (hX x hx).1 t).2.hasDerivWithinAt)
      (fun t _ => by simp only [norm_smul, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map, le_refl])
    simpa only [one_smul, zero_smul, weyl_zero] using hb
  have hEntry : ‖x‖ ≤ ‖v‖ := (fromSpectral F.energy).toEvents.contract measurableSet_Iic v
  exact hDisp.trans (hGen.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hWeight hPrice.le) hEntry
    (norm_nonneg _) (mul_nonneg hPrice.le (Real.sqrt_nonneg _))))

end QG.Scalar.Measurements.Stations
