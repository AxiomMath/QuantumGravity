import QG.Scalar.Fields.Occupation.OccupiedCreationShell

/-! The two-creation, one-annihilation coefficient of the same commuting Wick cubic. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson Removal
open private iteratedDeriv_real_cexp from QG.Scalar.Fields.Occupation.OccupiedCreationPhase
open private screen_conj planeLegs_nonzero from QG.Scalar.Fields.Occupation.OccupiedCreationReadback
open private planeTriple_neg from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCubicReflection
open private weightTerm from QG.Boson.Dyadic
open private legScale from QG.Boson.WhiteSymbol.Scaling
open private shellSymbol from QG.Boson.Symbol

/-- Creation uses `+i` on the tensor and annihilation uses its conjugate.
Both use phase one on the scalar configuration. -/
def cubicAnnihilationTest (w : Amp) : Amp := (-Complex.I) • rotateScalar w

theorem cubicAnnihilationTest_apply (w : Amp) (k : Space3) (a : Component) :
    cubicAnnihilationTest w k a = conj (cubicCreationPhase a) * w k a := by
  by_cases ha : a = sc
  · simp [cubicAnnihilationTest, cubicCreationPhase, rotateScalar, signAmp, undoScalar,
      ha, ← mul_assoc]
  · simp [cubicAnnihilationTest, cubicCreationPhase, rotateScalar, signAmp, undoScalar, ha]

theorem cubicAnnihilationTest_pair {f : Amp} (hf : RealSection f) (w : Amp) :
    (∫ k, ∑ a, cubicAnnihilationTest w k a * f (-k) a) =
      -Complex.I * pairAmp (undoScalar f) w := by
  unfold pairAmp
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf.2] with k hk
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hr : f (-k) a = conj (f k a) := by
    simpa only [realMate, Complex.conj_conj] using congrArg (starRingEnd ℂ) (congrFun hk a)
  rw [cubicAnnihilationTest_apply, hr]
  by_cases ha : a = sc
  · subst a
    simp only [cubicCreationPhase, ite_true, undoScalar, map_one, one_mul, map_mul, map_neg,
      Complex.conj_I, neg_neg]
    calc
      _ = -(Complex.I * Complex.I) * (conj (f k sc) * w k sc) := by
        rw [Complex.I_mul_I, neg_neg, one_mul, mul_comm]
      _ = _ := by ring
  · simp [cubicCreationPhase, undoScalar, ha, mul_assoc, mul_comm, mul_left_comm]

/-- The joint characteristic already proved for `CutField` has literal
normal cubic value `(A+B)^3` on real test amplitudes. The `A²B` term
has coefficient three before the sector-normalized ladders are applied. -/
theorem cubicMixed_realDerivative {H : Hilbert} {h : ℝ} (F : Fock H h)
    {g f w : Amp} (hg : Amplitude g) (hf : RealSection f) (hw : Amplitude w) :
    let A := ∫ k, ∑ a, cubicCreationTest g k a * f (-k) a
    let B := ∫ k, ∑ a, cubicAnnihilationTest w k a * f (-k) a
    Complex.I ^ 3 * iteratedDeriv 3 (cubicNormalCharacteristic F g f w) 0 =
      A ^ 3 + 3 * A ^ 2 * B + 3 * A * B ^ 2 + B ^ 3 := by
  rw [funext (cubicNormalCharacteristic_eq F hg hf.1 hw)]
  simp only [iteratedDeriv_real_cexp, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    cubicCreationTest_pair, cubicAnnihilationTest_pair hf]
  ring

/-- Two momenta are outgoing and the third is incident. Reversing
only the creation momenta gives the signed conserving triad. -/
def cubicMixedSigned (k : Shell 3) : Shell 3 := ![-k 0, -k 1, k 2]

def cubicMixedPhase (a : Spins 3) : ℂ :=
  cubicCreationPhase (a 0) * cubicCreationPhase (a 1) * conj (cubicCreationPhase (a 2))

def cubicLabMixedRaw (c : Constants) (cut : ShearCut) (j : ℕ) (k : Shell 3) (a : Spins 3) : ℂ :=
  3 * cubicLabWhiteShell c cut j (cubicMixedSigned k) a * cubicMixedPhase a

/-- The ordered two-out, one-in laboratory kernel with all physical
screens. The symmetry of the canonical polarization accounts for 3. -/
def cubicLabMixed (c : Constants) (cut : ShearCut) (j : ℕ) : Shell 3 → Spins 3 → ℂ :=
  cubicProjectSpins (cubicLabMixedRaw c cut j)

theorem cubicLabMixed_pair (c : Constants) (cut : ShearCut) (j : ℕ) (k : Shell 3)
    (hk : ∀ l, k l ≠ 0) (v : Fin 3 → Fibre) (hv : ∀ l, Screen (k l) (v l)) :
    (∑ a : Spins 3, cubicLabMixed c cut j k a * ∏ l, v l (a l)) =
      3 * ∑ b : Spins 3, cubicLabWhiteShell c cut j (cubicMixedSigned k) b *
        ((cubicCreationPhase (b 0) * v 0 (b 0)) * (cubicCreationPhase (b 1) * v 1 (b 1)) *
          (conj (cubicCreationPhase (b 2)) * v 2 (b 2))) := by
  rw [cubicLabMixed, cubicProjectSpins_pair _ _ hk v hv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [cubicLabMixedRaw, cubicMixedPhase, Fin.prod_univ_three]
  ring

theorem cubicLabMixed_measurable (c : Constants) (cut : ShearCut) (j : ℕ) (a : Spins 3) :
    Measurable (fun k => cubicLabMixed c cut j k a) := by
  have hs : Measurable cubicMixedSigned := by
    refine measurable_pi_iff.mpr fun l => ?_
    fin_cases l
    · exact (measurable_pi_apply (0 : Fin 3)).neg
    · exact (measurable_pi_apply (1 : Fin 3)).neg
    · exact measurable_pi_apply (2 : Fin 3)
  unfold cubicLabMixed cubicProjectSpins cubicLabMixedRaw
  exact Finset.univ.measurable_sum fun b _ =>
    ((measurable_const.mul ((cubicLabWhiteShell_measurable c cut j b).comp hs)).mul
      measurable_const).mul (Finset.measurable_fun_prod _ fun l _ =>
        (TensorTests.measurable_screenCoordinate (b l) (a l)).comp (measurable_pi_apply l))

/-- A daughter-leg radial majorant on the original laboratory momenta.
Its constant depends on the physical constants and the fixed spin space. -/
theorem cubicLabMixed_majorant (c : Constants) :
    ∃ B : ℝ, 0 < B ∧ ∀ (cut : ShearCut) j (k : Shell 3) (a : Spins 3),
      ‖cubicLabMixed c cut j k a‖ ≤ B * shellMajorant cut.first (k 0) := by
  obtain ⟨B, hB, hb⟩ := cubicLabWhiteShell_majorant c
  let A := (Fintype.card (Spins 3) : ℝ) * (3 * B)
  have hcard : 0 < Fintype.card (Spins 3) := Fintype.card_pos_iff.mpr ⟨fun _ => sc⟩
  refine ⟨A, by unfold A; positivity, fun cut j k a => ?_⟩
  unfold cubicLabMixed cubicProjectSpins
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Spins 3, 3 * (B * shellMajorant cut.first (k 0)) :=
      Finset.sum_le_sum fun b _ => by
        rw [norm_mul, norm_prod]
        refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
          (fun _ _ => norm_nonneg _) (fun _ _ => cubicScreenCoordinate_norm_le _ _ _))).trans ?_
        have hphase (a : Component) : ‖cubicCreationPhase a‖ = 1 := by
          unfold cubicCreationPhase
          split_ifs <;> simp
        have he : ‖cubicLabMixedRaw c cut j k b‖ = 3 * ‖cubicLabWhiteShell c cut j (cubicMixedSigned k) b‖ := by
          simp [cubicLabMixedRaw, cubicMixedPhase, hphase]
        rw [he]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have h₀ : (cubicMixedSigned k) 0 = -k 0 := rfl
        simpa only [h₀, shellMajorant, norm_neg] using hb cut j (cubicMixedSigned k) b 0
    _ = A * shellMajorant cut.first (k 0) := by simp [A]; ring

/-- The daughter coordinates parameterize the literal plane `k₁+k₂=p`. -/
def cubicMixedPlane (q : Space3 × Space3) : Shell 3 := ![q.1, q.2, q.1 + q.2]

theorem cubicMixedSigned_plane (q : Space3 × Space3) :
    cubicMixedSigned (cubicMixedPlane q) = planeTriple (-q) := by
  funext l
  fin_cases l
  · rfl
  · rfl
  · change q.1 + q.2 = -(-q.1) - -q.2
    simp

private theorem mixedPlane_ne_zero (q : Space3 × Space3) (h : ∀ l, planeTriple q l ≠ 0) :
    ∀ l, cubicMixedPlane q l ≠ 0 := by
  intro l
  fin_cases l
  · exact h 0
  · exact h 1
  · have hn := h 2
    change -q.1 - q.2 ≠ 0 at hn
    change q.1 + q.2 ≠ 0
    intro hq
    exact hn (by rw [sub_eq_add_neg, ← neg_add, hq, neg_zero])

set_option maxHeartbeats 1000000 in
/-- On the Cartesian plane the bounded mixed kernel contracts with two
outgoing coherent tests and one incident test exactly as the canonical
white polarization with its two creation and one annihilation insertions. -/
theorem cubicLabMixed_plane (c : Constants) (cut : ShearCut) (j : ℕ)
    {g₀ g₁ w : Amp} (hg₀ : Amplitude g₀) (hg₁ : Amplitude g₁) (hw : Amplitude w) :
    (∫ q : Space3 × Space3, ∑ a : Spins 3, cubicLabMixed c cut j (cubicMixedPlane q) a *
        (conj (g₀ q.1 (a 0)) * conj (g₁ q.2 (a 1)) * w (q.1 + q.2) (a 2))) =
      3 * ∫ q, cubicPlaneContraction (cubicLabWhiteShell c cut j)
        ![cubicCreationTest g₀, cubicCreationTest g₁, cubicAnnihilationTest w] q := by
  let R := MeasurableEquiv.neg (Space3 × Space3)
  have hR : MeasurePreserving R volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure Space3)).prod
      (Measure.measurePreserving_neg (volume : Measure Space3))
  let L := cubicPlaneContraction (cubicLabWhiteShell c cut j)
    ![cubicCreationTest g₀, cubicCreationTest g₁, cubicAnnihilationTest w]
  change (∫ q, _) = 3 * ∫ q, L q
  rw [← hR.integral_comp' L, ← integral_const_mul]
  have hscreen₂ : ∀ᵐ q : Space3 × Space3 ∂volume, Screen (q.1 + q.2) (w (q.1 + q.2)) := by
    have hh := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hw.2
    filter_upwards [(plane_leg_quasiMeasurePreserving 2).ae hh] with q hq
    change Screen (-(-q.1 - q.2)) (w (-(-q.1 - q.2))) at hq
    simpa [sub_eq_add_neg, add_comm] using hq
  apply integral_congr_ae
  filter_upwards [planeLegs_nonzero, (plane_leg_quasiMeasurePreserving 0).ae hg₀.2,
    (plane_leg_quasiMeasurePreserving 1).ae hg₁.2, hscreen₂] with q hn h₀ h₁ h₂
  let v : Fin 3 → Fibre := ![fun a => conj (g₀ q.1 a), fun a => conj (g₁ q.2 a), w (q.1 + q.2)]
  have hv (l : Fin 3) : Screen (cubicMixedPlane q l) (v l) := by
    fin_cases l
    · exact screen_conj h₀
    · exact screen_conj h₁
    · exact h₂
  have he := cubicLabMixed_pair c cut j _ (mixedPlane_ne_zero q hn) v hv
  simp only [L, R, MeasurableEquiv.neg_apply, cubicPlaneContraction, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ← mul_assoc]
  simp only [v, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, cubicMixedSigned_plane, ← mul_assoc] at he
  rw [he]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  change _ = cubicLabWhiteShell c cut j (planeTriple (-q)) a *
    cubicCreationTest g₀ (-q.1) (a 0) * cubicCreationTest g₁ (-q.2) (a 1) *
      cubicAnnihilationTest w (-(-q.1) - -q.2) (a 2)
  simp only [cubicCreationTest, neg_neg, sub_neg_eq_add, cubicAnnihilationTest_apply]
  ring

end QG.Scalar.Fields.OccupiedSandwich
