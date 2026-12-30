import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPeriodicSolve

/-! The Fourier vacuum operator is the negative divergence of its
scalar and longitudinal test fluxes. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Geometry QG.Canonical

set_option maxHeartbeats 800000

private def differentialSymbol (k : Space3) (i : Axis) : ℂ := Complex.I * (k i : ℂ)

private def longitudinalFluxSymbol (k : Space3) (v : Axis → ℂ) (i j : Axis) : ℂ :=
  2 * (differentialSymbol k i * v j + differentialSymbol k j * v i -
    (2 / 3 : ℂ) * (kr i j : ℂ) * ∑ a, differentialSymbol k a * v a)

private theorem differentialSymbol_mul (k : Space3) (i j : Axis) :
    differentialSymbol k i * differentialSymbol k j = -((k i : ℂ) * (k j : ℂ)) := by
  unfold differentialSymbol
  calc
    _ = Complex.I ^ 2 * ((k i : ℂ) * (k j : ℂ)) := by ring
    _ = _ := by rw [Complex.I_sq, neg_one_mul]

private theorem frequencySquare_sum (k : Space3) :
    (∑ i : Axis, (k i : ℂ) * (k i : ℂ)) = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum]
  simp only [pow_two, Complex.ofReal_mul]

private theorem scalarSymbol_negative_divergence (k : Space3) (u : ℂ) :
    -(∑ i : Axis, differentialSymbol k i * (differentialSymbol k i * u)) =
      ((‖k‖ ^ 2 : ℝ) : ℂ) * u := by
  simp only [← mul_assoc, differentialSymbol_mul, neg_mul, Finset.sum_neg_distrib,
    ← Finset.sum_mul, neg_neg, frequencySquare_sum]

private theorem longitudinalFluxSymbol_negative_divergence (k : Space3) (v : Axis → ℂ)
    (j : Axis) : -(∑ i, differentialSymbol k i * longitudinalFluxSymbol k v i j) = vectorSymbol k v j := by
  have h₁ : ∑ i, differentialSymbol k i * (differentialSymbol k i * v j) =
      -(((‖k‖ ^ 2 : ℝ) : ℂ) * v j) :=
    neg_eq_iff_eq_neg.mp (scalarSymbol_negative_divergence k (v j))
  have h₂ : ∑ i, differentialSymbol k i * (differentialSymbol k j * v i) =
      -((k j : ℂ) * frequencyDot k v) := by
    simp only [← mul_assoc, differentialSymbol_mul, neg_mul, Finset.sum_neg_distrib, frequencyDot,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have h₃ : ∑ i, differentialSymbol k i * ((2 / 3 : ℂ) * (kr i j : ℂ) *
      ∑ a, differentialSymbol k a * v a) = -((2 / 3 : ℂ) * (k j : ℂ) * frequencyDot k v) := by
    have he : (∑ i, differentialSymbol k i * ((2 / 3 : ℂ) * (kr i j : ℂ) *
        ∑ a, differentialSymbol k a * v a)) =
        differentialSymbol k j * ((2 / 3 : ℂ) * ∑ a, differentialSymbol k a * v a) := by
      rw [Finset.sum_eq_single j]
      · simp [kr]
      · intro i _ hi
        simp [kr, hi]
      · simp
    rw [he]
    simp only [differentialSymbol, frequencyDot, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = Complex.I ^ 2 * ((2 / 3 : ℂ) * (k j : ℂ) * ((k i : ℂ) * v i)) := by ring
      _ = _ := by rw [Complex.I_sq, neg_one_mul]
  have hsum :
      (∑ i, differentialSymbol k i * longitudinalFluxSymbol k v i j) =
        2 * (-(‖k‖ ^ 2 : ℝ) * v j - (k j : ℂ) * frequencyDot k v +
          (2 / 3 : ℂ) * (k j : ℂ) * frequencyDot k v) := by
    unfold longitudinalFluxSymbol
    simp only [show ∀ i (z : ℂ), differentialSymbol k i * (2 * z) =
      2 * (differentialSymbol k i * z) from fun i z => by ring,
      ← Finset.mul_sum, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      h₁, h₂, h₃]
    push_cast
    ring
  rw [hsum]
  by_cases hk : k = 0
  · simp [hk, vectorSymbol, frequencyDot, PiLp.zero_apply]
  · have hn : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk))
    let r : ℂ := ((‖k‖ ^ 2 : ℝ) : ℂ)
    have hr : r ≠ 0 := hn
    unfold vectorSymbol frequencyProjection
    change -(2 * (-r * v j - (k j : ℂ) * frequencyDot k v +
      (2 / 3 : ℂ) * (k j : ℂ) * frequencyDot k v)) =
      2 * r * (v j + (k j : ℂ) * (frequencyDot k v / r) / 3)
    field_simp [hr]
    ring

private def rotatedFluxSymbol (k : Space3) (p : SymbolTuple) (i : Axis) : AuxiliarySlot → ℂ
  | (false, none) => differentialSymbol k i * p.1.1
  | (false, some j) => longitudinalFluxSymbol k p.1.2 i j
  | (true, none) => differentialSymbol k i * p.2.1
  | (true, some j) => longitudinalFluxSymbol k p.2.2 i j

def flatFluxModes (c : Constants) (Q : ℝ) (b : AuxiliarySlot → ModeDensity) : FluxModes :=
  fun i j l k => rotatedFluxSymbol (shiftedFrequency Q l k)
    (vacuumRotation c (symbolTupleOf fun a => b a l k)) i j

theorem flatFluxModes_negative_divergence (c : Constants) (Q : ℝ)
    (b : AuxiliarySlot → ModeDensity) (j : AuxiliarySlot) (l : ℤ) (k : Space3) :
    -divergenceModes Q (flatFluxModes c Q b) j l k =
      symbolSlot (vacuumAuxSymbol c (shiftedFrequency Q l k) (symbolTupleOf fun a => b a l k)) j := by
  have hd (i : Axis) :
      auxModeMultiplier Q i l k = differentialSymbol (shiftedFrequency Q l k) i :=
    auxModeMultiplier_eq_shifted Q i l k
  simp only [divergenceModes, flatFluxModes, hd]
  rcases j with ⟨(_ | _), (_ | _)⟩ <;> simp only [rotatedFluxSymbol, vacuumAuxSymbol, symbolSlot]
  · exact scalarSymbol_negative_divergence _ _
  · exact longitudinalFluxSymbol_negative_divergence _ _ _
  · exact scalarSymbol_negative_divergence _ _
  · exact longitudinalFluxSymbol_negative_divergence _ _ _

/-- The modal equation holds in divergence form on the full Lebesgue
space, since the vanishing shifted frequency in each mode is null. -/
theorem fixedPoint_totalFlux_divergence {c : Constants} {Q : ℝ} {b : AuxiliarySlot → ModeDensity}
    {G : AuxiliarySlot → ModeDensity} {F : FluxModes}
    (h : ∀ j l, b j l =ᵐ[volume] residualInverseModes c Q G F j l) (j : AuxiliarySlot) (l : ℤ) :
    divergenceModes Q (flatFluxModes c Q b + F) j l =ᵐ[volume] G j l := by
  filter_upwards [ae_all_iff.mpr fun a => h a l,
    (volume : Measure Space3).ae_ne (-((Q * (l : ℝ)) • axis 2))] with k hb hk
  have hk' : shiftedFrequency Q l k ≠ 0 := by
    intro hzero
    exact hk (eq_neg_of_add_eq_zero_left hzero)
  have he : symbolTupleOf (fun a => b a l k) =
      symbolTupleOf (fun a => residualInverseModes c Q G F a l k) := congrArg symbolTupleOf (funext hb)
  have hdiv := flatFluxModes_negative_divergence c Q b j l k
  rw [he, residualInverseModes_equation c Q G F l k hk'] at hdiv
  have hdiv' : -divergenceModes Q (flatFluxModes c Q b) j l k = divergenceModes Q F j l k - G j l k := by
    rcases j with ⟨(_ | _), (_ | _)⟩ <;> exact hdiv
  have hadd : divergenceModes Q (flatFluxModes c Q b + F) j l k =
      divergenceModes Q (flatFluxModes c Q b) j l k + divergenceModes Q F j l k := by
    simp only [divergenceModes, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hadd, neg_eq_iff_eq_neg.mp hdiv']
  ring

private def FluxMass (s : ℕ) (f : ModeDensity) : Prop :=
  (∀ l, Measurable (f l)) ∧ modeSourceNorm s 1 f < ∞

private theorem FluxMass.add {s : ℕ} {f g : ModeDensity} (hf : FluxMass s f) (hg : FluxMass s g) :
    FluxMass s (f + g) :=
  ⟨fun l => (hf.1 l).add (hg.1 l),
    (modeSourceNorm_add_le s le_rfl f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)⟩

private def scaleMode (a : ℂ) (f : ModeDensity) : ModeDensity := fun l k => a * f l k

private theorem FluxMass.scale {s : ℕ} {f : ModeDensity} (hf : FluxMass s f) (a : ℂ) :
    FluxMass s (scaleMode a f) := by
  refine ⟨fun l => measurable_const.mul (hf.1 l), ?_⟩
  change modeSourceNorm s 1 (fun l k => a * f l k) < ∞
  rw [modeSourceNorm_const_mul]
  exact ENNReal.mul_lt_top (show ‖a‖ₑ < ∞ by simp) hf.2

private theorem FluxMass.sum {s : ℕ} {ι : Type*} [Fintype ι] {f : ι → ModeDensity}
    (hf : ∀ i, FluxMass s (f i)) : FluxMass s (∑ i, f i) := by
  refine ⟨fun l => ?_, (modeSourceNorm_sum_le Finset.univ s le_rfl f).trans_lt
    (ENNReal.sum_lt_top.mpr fun i _ => (hf i).2)⟩
  have he : (∑ i, f i) l = fun k => ∑ i, f i l k := by funext k; simp only [Finset.sum_apply]
  rw [he]
  exact Finset.measurable_sum _ fun i _ => (hf i).1 l

private def auxiliaryGradientMode (s : ℕ) {Q : ℝ} (z : AuxiliaryModeGraph Q)
    (j : AuxiliarySlot) (i : Axis) : ModeDensity :=
  affineAuxJetMode s z (.inr (j, i))

private theorem auxiliaryGradientMode_mass (s : ℕ) {Q : ℝ} (z : AuxiliaryModeGraph Q)
    (j : AuxiliarySlot) (i : Axis) : FluxMass s (auxiliaryGradientMode s z j i) :=
  ⟨affineAuxJetMode_measurable s z _, (affineAuxJetMode_norm_le s z _).trans_lt
    (ENNReal.mul_lt_top (by norm_num) enorm_lt_top)⟩

private def longitudinalModeFlux (D : Axis → Axis → ModeDensity) (i j : Axis) : ModeDensity :=
  scaleMode 2 (D j i + D i j + scaleMode (-(2 / 3 : ℂ) * (kr i j : ℂ)) (∑ a, D a a))

private theorem longitudinalModeFlux_mass {s : ℕ} {D : Axis → Axis → ModeDensity}
    (hD : ∀ a i, FluxMass s (D a i)) (i j : Axis) : FluxMass s (longitudinalModeFlux D i j) :=
  (((hD j i).add (hD i j)).add ((FluxMass.sum (fun a => hD a a)).scale _)).scale 2

private def rotatedGradientFlux (c : Constants) (D : AuxiliarySlot → Axis → ModeDensity)
    (i : Axis) : AuxiliarySlot → ModeDensity
  | (false, none) => scaleMode (-(c.gamma : ℂ)⁻¹) (D (false, none) i) +
      scaleMode (-2 / (c.gamma : ℂ)) (D (true, none) i)
  | (false, some j) => longitudinalModeFlux
      (fun a k => scaleMode (2 * c.gamma : ℂ) (D (false, some a) k) + D (true, some a) k) i j
  | (true, none) => scaleMode (-2 / (c.gamma : ℂ)) (D (false, none) i)
  | (true, some j) => longitudinalModeFlux (fun a k => D (false, some a) k) i j

private theorem flatFluxModes_graph_eq (s : ℕ) (c : Constants) {Q : ℝ} (z : AuxiliaryModeGraph Q)
    (i : Axis) (j : AuxiliarySlot) :
    flatFluxModes c Q (fun j => graphDensity s (z j)) i j =
      rotatedGradientFlux c (auxiliaryGradientMode s z) i j := by
  funext l k
  rcases j with ⟨(_ | _), (_ | a)⟩ <;>
    simp only [flatFluxModes, rotatedFluxSymbol, vacuumRotation, symbolTupleOf, rotatedGradientFlux,
      longitudinalModeFlux, longitudinalFluxSymbol, scaleMode, auxiliaryGradientMode,
      affineAuxJetMode, auxModeMultiplier_eq_shifted, differentialSymbol, Pi.add_apply,
      Fin.sum_univ_three] <;> ring

set_option maxHeartbeats 1800000 in
/-- At the same envelope order, the vacuum flux against an auxiliary
test is integrable because it is linear in the shifted first derivatives. -/
theorem flatFluxModes_graph_mass (s : ℕ) (c : Constants) {Q : ℝ} (z : AuxiliaryModeGraph Q)
    (i : Axis) (j : AuxiliarySlot) :
    let b := fun j : AuxiliarySlot => graphDensity s (z j)
    (∀ l, Measurable (flatFluxModes c Q b i j l)) ∧
      modeSourceNorm s 1 (flatFluxModes c Q b i j) < ∞ := by
  change FluxMass s (flatFluxModes c Q (fun j => graphDensity s (z j)) i j)
  rw [flatFluxModes_graph_eq]
  have hD := auxiliaryGradientMode_mass s z
  rcases j with ⟨(_ | _), (_ | a)⟩
  · exact ((hD (false, none) i).scale (-(c.gamma : ℂ)⁻¹)).add
      ((hD (true, none) i).scale (-2 / (c.gamma : ℂ)))
  · exact longitudinalModeFlux_mass
      (fun k m => ((hD (false, some k) m).scale (2 * c.gamma : ℂ)).add (hD (true, some k) m)) i a
  · exact (hD (false, none) i).scale (-2 / (c.gamma : ℂ))
  · exact longitudinalModeFlux_mass (fun k m => hD (false, some k) m) i a

private theorem evalMode_scaleMode (Q t : ℝ) (x : Space3) (a : ℂ) (f : ModeDensity) :
    evalMode Q (scaleMode a f) t x = a * evalMode Q f t x :=
  evalMode_const_mul Q t x a f

private theorem FluxMass.eval_add {s : ℕ} {f g : ModeDensity} (hf : FluxMass s f) (hg : FluxMass s g)
    (Q t : ℝ) (x : Space3) :
    evalMode Q (f + g) t x = evalMode Q f t x + evalMode Q g t x := by
  let F : Fin 2 → ModeDensity := ![f, g]
  have h (j : Fin 2) : FluxMass s (F j) := by
    fin_cases j
    · exact hf
    · exact hg
  simpa only [F, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    evalMode_sum F Q t x (fun j l => ((h j).1 l).aestronglyMeasurable) (fun j => (h j).2)

private theorem FluxMass.eval_sum {s : ℕ} {ι : Type*} [Fintype ι]
    {f : ι → ModeDensity} (hf : ∀ i, FluxMass s (f i)) (Q t : ℝ) (x : Space3) :
    evalMode Q (∑ i, f i) t x = ∑ i, evalMode Q (f i) t x :=
  evalMode_sum f Q t x (fun i l => ((hf i).1 l).aestronglyMeasurable) (fun i => (hf i).2)

private theorem evalMode_longitudinalModeFlux {s : ℕ} {D : Axis → Axis → ModeDensity}
    (hD : ∀ a i, FluxMass s (D a i)) (Q t : ℝ) (x : Space3) (i j : Axis) :
    evalMode Q (longitudinalModeFlux D i j) t x =
      2 * (evalMode Q (D j i) t x + evalMode Q (D i j) t x -
        (2 / 3 : ℂ) * (kr i j : ℂ) * ∑ a, evalMode Q (D a a) t x) := by
  have hsum := FluxMass.sum (fun a => hD a a)
  have htrace := hsum.scale (-(2 / 3 : ℂ) * (kr i j : ℂ))
  unfold longitudinalModeFlux
  change evalMode Q (fun l k => (2 : ℂ) *
    (D j i + D i j + scaleMode (-(2 / 3 : ℂ) * (kr i j : ℂ)) (∑ a, D a a)) l k) t x = _
  rw [evalMode_const_mul, ((hD j i).add (hD i j)).eval_add htrace Q t x,
    (hD j i).eval_add (hD i j) Q t x]
  unfold scaleMode
  rw [evalMode_const_mul, FluxMass.eval_sum (fun a => hD a a) Q t x]
  ring

/-- The vacuum mode flux, after summation, is the ordinary scalar and
longitudinal flux of the reconstructed spatial gradients. -/
theorem evalMode_flatFluxModes_graph (s : ℕ) (c : Constants) {Q : ℝ} (z : AuxiliaryModeGraph Q)
    (t : ℝ) (x : Space3) (i : Axis) (j : AuxiliarySlot) :
    let D (a : AuxiliarySlot) (k : Axis) := evalMode Q (affineAuxJetMode s z (.inr (a,k))) t x
    let P (Y : Axis → Axis → ℂ) (a : Axis) := 2 * (Y a i + Y i a -
      (2 / 3 : ℂ) * (kr i a : ℂ) * ∑ k, Y k k)
    evalMode Q (flatFluxModes c Q (fun j => graphDensity s (z j)) i j) t x =
      match j with
      | (false, none) => -(c.gamma : ℂ)⁻¹ * D (false, none) i +
        (-2 / (c.gamma : ℂ)) * D (true, none) i
      | (false, some a) => P (fun a k => (2 * c.gamma : ℂ) * D (false, some a) k + D (true, some a) k) a
      | (true, none) => (-2 / (c.gamma : ℂ)) * D (false, none) i
      | (true, some a) => P (fun a k => D (false, some a) k) a := by
  let D := auxiliaryGradientMode s z
  have hD := auxiliaryGradientMode_mass s z
  change evalMode Q (flatFluxModes c Q (fun j => graphDensity s (z j)) i j) t x = _
  rw [flatFluxModes_graph_eq]
  rcases j with ⟨(_ | _), (_ | a)⟩
  · simp only [rotatedGradientFlux]
    rw [((hD _ _).scale _).eval_add ((hD _ _).scale _) Q t x]
    simp only [evalMode_scaleMode, auxiliaryGradientMode]
  · simp only [rotatedGradientFlux]
    rw [evalMode_longitudinalModeFlux (fun a k => ((hD _ _).scale _).add (hD _ _)) Q t x]
    have he (a k : Axis) :
        evalMode Q (scaleMode (2 * c.gamma : ℂ) (D (false, some a) k) + D (true, some a) k) t x =
          (2 * c.gamma : ℂ) * evalMode Q (D (false, some a) k) t x +
            evalMode Q (D (true, some a) k) t x := by
      rw [((hD _ _).scale _).eval_add (hD _ _) Q t x]
      exact congrArg (· + evalMode Q (D (true, some a) k) t x) (evalMode_const_mul Q t x _ _)
    simp only [D, auxiliaryGradientMode] at he
    simp only [auxiliaryGradientMode, he]
  · simp only [rotatedGradientFlux, evalMode_scaleMode, auxiliaryGradientMode]
  · simp only [rotatedGradientFlux]
    exact evalMode_longitudinalModeFlux (fun a k => hD (false, some a) k) Q t x i a

end QG.Scalar.Geometry.AuxiliaryPrice
