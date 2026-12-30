import QG.Scalar.BlackHoles.Records.Histories.Comparison
import QG.Scalar.BlackHoles.Records.Histories.Smoothing
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! All offset-dependent transfer vectors are Borel measurable. -/

noncomputable section

open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.RecordTape
open QG.Canonical.BodyLaunch QG.Canonical.GuideOffset
open QG.Canonical.BH.Driven (Load)
open QG.Witness (pairWith)
open MeasureTheory Set

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape}

private theorem offset_cis_continuous : Continuous cis := by
  unfold cis
  fun_prop

private theorem offset_guide_regular (hR : 0 < R) (u : t.Port) (q : ℝ)
    {f : Wave} (hm : f ∈ guideList L u q) : Continuous f ∧ HasCompactSupport f := by
  unfold guideList at hm
  induction hm using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, _, rfl⟩ := hf
    have hg : Continuous fun k : ℝ => L.g (guideWidth d R * (k - price t u)) :=
      (L.guide.1 0).continuous.comp (by fun_prop)
    have hphase : Continuous fun k : ℝ =>
        cis (-k * L.slit.G (L.m (L.recv u)) (4 * Lw d R) - (k - price t u) * (q - L.recv u)) :=
      offset_cis_continuous.comp (by fun_prop)
    have hwidth : 0 < guideWidth d R := Real.rpow_pos_of_pos hR _
    refine ⟨?_, guide_support (L := L) (q := price t u) hwidth ?_⟩
    · unfold detuned
      exact (((Complex.continuous_ofReal.sub continuous_const).pow j).mul continuous_const
        |>.mul (Complex.continuous_ofReal.comp hg)).mul hphase
    · intro k hk
      simp [detuned, hk]
  | zero => exact ⟨continuous_const, HasCompactSupport.zero⟩
  | add f g _ _ hf hg => exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  | smul c f _ hf => exact ⟨hf.1.const_smul c, hf.2.smul_left⟩

private theorem offset_coefficient_continuous (D₀ : Receiver t L P) (hR : 0 < R)
    (u : t.Port) (m : Mode R) :
    Continuous fun ρ => coefficient D₀ u ρ m := by
  let f := D₀.G u m (L.recv u)
  let g := D₀.G u 0 (L.recv u)
  have hmem (j : Mode R) : D₀.G u j (L.recv u) ∈ guideList L u (L.recv u) := by
    rw [← (D₀.basis u (L.recv u)).1]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hf : Continuous f := (offset_guide_regular hR u (L.recv u) (hmem m)).1
  have hg := offset_guide_regular hR u (L.recv u) (hmem 0)
  have hc : Continuous fun k => conj (f k) := Complex.continuous_conj.comp hf
  have hi : Integrable (fun k => conj (f k) * g k) :=
    (hc.mul hg.1).integrable_of_hasCompactSupport hg.2.mul_left
  change Continuous fun ρ => ∫ k in Ioi (0 : ℝ),
    conj (f k) * (cis (-(k - price t u) * ρ) * g k)
  refine continuous_of_dominated (bound := fun k => ‖conj (f k) * g k‖)
    ?_ ?_ hi.norm.integrableOn ?_
  · intro ρ
    exact (hc.mul ((offset_cis_continuous.comp (by fun_prop)).mul hg.1)).aestronglyMeasurable
  · intro ρ
    exact ae_of_all _ fun k => by
      simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul, le_rfl]
  · exact ae_of_all _ fun k => continuous_const.mul
      ((offset_cis_continuous.comp (continuous_const.mul continuous_id)).mul continuous_const)

private theorem offset_unitCoefficient_measurable (D₀ : Receiver t L P) (hR : 0 < R)
    (u : t.Port) (m : Mode R) : Measurable fun ρ => unitCoefficient D₀ u ρ m := by
  have hw : Continuous fun ρ => QG.Canonical.GuideOffset.weight D₀ u ρ := by
    unfold QG.Canonical.GuideOffset.weight
    exact continuous_finsetSum _ fun j _ => ((offset_coefficient_continuous D₀ hR u j).norm).pow 2
  exact (offset_coefficient_continuous D₀ hR u m).measurable.div
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hw)).measurable

private theorem offset_pathCoefficient_measurable (D₀ : Receiver t L P) (hR : 0 < R)
    (π : Path t) (b : P.String) : Measurable fun ρ => pathCoefficient D₀ ρ π b := by
  unfold pathCoefficient
  refine Finset.measurable_prod _ fun u _ => ?_
  unfold occupationCoefficient
  by_cases hcount : (∑ m : Mode R, (b (D₀.fresh u m)).val) = (π u).val
  · simp only [ite_eq_left hcount]
    exact measurable_const.mul (Finset.measurable_prod _ fun m _ =>
      ((offset_unitCoefficient_measurable D₀ hR u m).pow_const _).div measurable_const)
  · simp only [ite_eq_right hcount]
    exact measurable_const

private theorem offsetGuide_measurable {M : Hilbert} {ε : ℝ} (D₀ : Receiver t L P)
    (old : Iso M (OldRegister D₀)) (W : Window D₀ ε)
    (hR : 0 < R) (π : Path t) (v : M.E) :
    Measurable fun ρ => offsetGuide D₀ old W ρ π v := by
  let E : Set ℝ := ({0} : Set ℝ)ᶜ ∩ Icc (-width R) (width R)
  have hE : MeasurableSet E := (MeasurableSet.singleton 0).compl.inter measurableSet_Icc
  have hcoord (b : P.String) :
      Measurable fun ρ => ⟪ket b, offsetGuide D₀ old W ρ π v⟫_ℂ := by
    let f (ρ : ℝ) := pathCoefficient D₀ ρ π b * ⟪ket (oldPart D₀ b), old v⟫_ℂ
    let g (_ : ℝ) := ⟪ket b, guideFromOld D₀ old π v⟫_ℂ
    have hEq : (fun ρ => ⟪ket b, offsetGuide D₀ old W ρ π v⟫_ℂ) = E.piecewise f g := by
      funext ρ
      by_cases hρ : ρ ∈ E
      · rw [piecewise_eq_of_mem E f g hρ]
        exact offsetGuide_coeff D₀ old W hρ.2 hρ.1 π v b
      · rw [piecewise_eq_of_notMem E f g hρ]
        by_cases hz : ρ = 0
        · subst ρ
          rw [offsetGuide_zero]
        · have hout : ρ ∉ Icc (-width R) (width R) := fun hin => hρ ⟨hz, hin⟩
          rw [offsetGuide_outside D₀ old W hout]
    rw [hEq]
    exact Measurable.piecewise hE ((offset_pathCoefficient_measurable D₀ hR π b).mul
      measurable_const) measurable_const
  have hbasis (ρ : ℝ) : (∑ b : P.String, ⟪ket b, offsetGuide D₀ old W ρ π v⟫_ℂ • ket b) =
      offsetGuide D₀ old W ρ π v :=
    (EuclideanSpace.basisFun P.String ℂ).sum_repr' _
  rw [← funext hbasis]
  exact Finset.measurable_sum _ fun b _ => (hcoord b).smul measurable_const

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {f : Factors x} {B : QG.Canonical.BH.System w f J F}
variable {i : Bool} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first} {ε δ : ℝ}

theorem offset_amplitude_continuous (a : Load A i h d s₀ ε δ)
    (z : Draw t) (v : Letters.E) (l : Fin a.old) (π : Path t) (j : ℕ) :
    Continuous fun ρ => a.amplitudes t z v l π j ρ := by
  have hphase (k : Fin a.rem) : Continuous fun ρ => a.phaseAt ρ (ket k) := by
    simp only [QG.Canonical.BH.Driven.Load.phaseAt, sum_apply, smul_apply]
    exact continuous_finsetSum _ fun r _ =>
      (offset_cis_continuous.comp (continuous_id.mul continuous_const)).smul continuous_const
  unfold QG.Canonical.BH.Driven.Load.amplitudes QG.Canonical.BH.Driven.Load.coeff
  exact continuous_finsetSum _ fun b _ => continuous_const.mul
    (continuous_finsetSum _ fun k _ =>
      (continuous_const.inner (a.W.continuous.comp (hphase k))).mul continuous_const)

/-- The concrete transfer is measurable on the whole offset line for each incident vector. -/
theorem comparison_transfer_measurable (a : Load A i h d s₀ ε δ)
    (D₀ : Receiver t L P) (old : Iso (Dits a.old) (OldRegister D₀)) (W : Window D₀ ε)
    (z : Draw t) (v : Letters.E) :
    Measurable (β := EuclideanSpace ℂ (P.String × Residual d R s₀))
      (fun ρ : ℝ => (comparison a D₀ old W z).transfer ρ v) := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  let S := registerSplit (Equiv.refl (P.String × Residual d R s₀))
  change Measurable fun ρ => coherentOutput a D₀ old W z S ρ v
  unfold coherentOutput pathColumn
  refine Finset.measurable_sum _ fun π _ => Finset.measurable_sum _ fun j _ =>
    Finset.measurable_sum _ fun l _ => (offset_amplitude_continuous a z v l π j).measurable.smul ?_
  exact (pairWith S (residualKet d R s₀ (endLevel t π) j)).continuous.measurable.comp
    (offsetGuide_measurable D₀ old W hR π (ket l))


end QG.Scalar.Records
