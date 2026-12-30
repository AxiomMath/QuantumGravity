import QG.Scalar.Laboratory.Communication.WorkingSpace.PhysicalQuadratic
import QG.Scalar.Laboratory.Communication.Controllers.JointInsertion
import QG.Scalar.Fields.Operators.CutGraph
import QG.Scalar.Integration.Propagation.RegisteredJointDifference

/-! Two uses of the physical quadratic realization. The physical
field loses one joint order. The centered quadratic evolution
preserves each order with a polynomial price. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson Removal Recognition Spectral Fields QG.Scalar.Integration QG.Scalar.Integration.RegisteredQuiet
open private Sectors.inverse_waves from QG.Boson.Scale

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {H : Hilbert} {c : Constants}

theorem physical_quadratic_control (A : Shear c) (S : Sectors H) (B : WhiteBasis) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f → WeightedLabel f →
        (A.form (shift (dilate L f))).quadraticPart.GraphControl S B (S.jointEnergy c.hbar 1)
          (fun m => 3 * quadraticLoad C L f m) := by
  have hE := S.jointScale c.quantum zero_le_one
  obtain ⟨C, hC, hReal⟩ := physical_quadratic_realizes A S
  refine ⟨C, hC, fun {L} hL {f} hf hw m => ?_⟩
  let P := (A.form (shift (dilate L f))).quadraticPart
  have h := (hReal hL hf hw m).smul (-3)
  rw [norm_neg, Complex.norm_ofNat] at h
  refine extend_realization (X := P.stoneSpectrum S B) c.quantum hE.nonnegative
    (hE.core zero_le_one) h ?_
  intro v
  obtain ⟨y,hy,hCoeff⟩ := P.coherent_graph S B v
  refine ⟨y, hy, fun u => ?_⟩
  rw [hCoeff]
  have hr : P.r = 0 := rfl
  have hl : P.L = 0 := rfl
  have hB (z : realFrameSpace) : P.B z z = 3 * A.A (shift (dilate L f)) z z :=
    A.form_B _ _ _
  simp only [hr, hl, zero_apply, Complex.ofReal_zero, mul_zero, sub_zero, zero_sub, hB,
    Complex.ofReal_mul, Complex.ofReal_ofNat, neg_mul]

theorem physical_field_insertion (A : Shear c) (S : Sectors H) (B : WhiteBasis) (m : ℕ) :
    let E := S.jointEnergy c.hbar 1
    ∃ (C : ℕ → ℝ) (D : ℝ), (∀ i, 0 < C i) ∧ 0 < D ∧
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f → WeightedLabel f →
      Amplitude (weightAmp (jointLabelWeight (m+1)) (dilate L f)) →
      ∀ {X : Spectrum H}, Stone X (fun t => A.W S B (t • dilate L f)) →
      ∀ {v z}, Graph (E.power (m+1 : ℕ)) v z → ∃ y, Graph X.operator v y ∧
        E.graphBound m y ((D * normAmp (weightAmp (jointLabelWeight (m+1)) (dilate L f)) +
          ‖3 / (c.hbar : ℂ)‖ * quadraticLoad C L f m) * ‖z‖) := by
  intro E
  have hE := S.jointScale c.quantum zero_le_one
  have hw : InverseWaves S (leg c.hbar 1) (graphInverse E) := by
    apply Sectors.inverse_waves S hE.nonnegative c.quantum zero_le_one
    intro n v w hg
    exact ((shellEnergy c.hbar 1).spectral_graph S (powerMeas n) v w).mp hg
  obtain ⟨D, hD, hLin⟩ := joint_realizes_linear S c.quantum.le _ (graphInverse_self hE.nonnegative) hw m
  obtain ⟨C, hC, hQuad⟩ := physical_quadratic_realizes A S
  refine ⟨C, D, hC, hD, ?_⟩
  intro L hL f hf hfW hJoint X hStone v z hv
  have hAmp := dilate_valid (zero_lt_one.trans_le hL) hf
  have h := (hLin _ hAmp hJoint).add ((hQuad hL hf hfW m).smul (3 / (c.hbar : ℂ)))
  obtain ⟨T, U, _, _, hU, _, hT, hTransport, _⟩ :=
    extend_realization (X := X) c.quantum hE.nonnegative (hE.core zero_le_one) h
      (cut_graph A S B hAmp hStone)
  have hInput : v = graphInverse E 1 (graphInverse E m z) := by
    rw [← graphInverse_add hE.nonnegative, Nat.add_comm 1 m]
    exact (graphInverse_iff hE.nonnegative (m + 1) _ _).mp hv
  refine ⟨T (graphInverse E m z), ?_, U z, ?_, ?_⟩
  · rw [hInput]
    exact hT _
  · exact (graphInverse_iff hE.nonnegative m _ _).mpr (hTransport z)
  · exact (U.le_opNorm z).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg z))

theorem jointQuadratic_price (A : Shear c) (S : Sectors H) (B : WhiteBasis) {f : Amp}
    {K : ℕ → ℝ}
    (hG : (A.form (shift f)).quadraticPart.GraphControl S B (S.jointEnergy c.hbar 1) K)
    (m : ℕ) (t : ℝ) {v w : H.E} (hv : Graph ((S.jointEnergy c.hbar 1).power m) v w) :
    (S.jointEnergy c.hbar 1).graphBound m
      ((A.form (shift f)).quadraticPart.action S B t v)
      ((4 * (3 * (1 + ∑ i ∈ Finset.range (m+1), K i) * |t| + 5)^3 * Real.exp 2)^m * ‖w‖) := by
  let E := S.jointEnergy c.hbar 1
  have hE := S.jointScale c.quantum zero_le_one
  let Q := (A.form (shift f)).quadraticPart
  have hDom (a : ℝ) (u : H.E) (hu : u ∈ (E.power 1).domain) :
      Q.action S B a u ∈ (E.power 1).domain := by
    obtain ⟨z,hz⟩ := graphExists.mp hu
    obtain ⟨y, hy, _⟩ := hG.action_bound hE.nonnegative 1 a (by simpa only [Nat.cast_one] using hz)
    simpa only [Nat.cast_one] using hy.choose
  exact wickPowerPolynomial_of_scalarThirdDifference S B Q hE.nonnegative hG
    (fun r s => wickJoint_thirdScalar S B A (shift f) c.quantum r s hDom) m t hv

end QG.Scalar.Measurements.Laboratory
