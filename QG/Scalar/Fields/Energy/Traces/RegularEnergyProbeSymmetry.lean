import QG.Scalar.Fields.Energy.Traces.RegularEnergyActiveCoordinates
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeStageGerms
import QG.Boson.WhiteActions

/-! Exact parity and reversal of the probe weights on the original
Lebesgue space, with a mate-closed native probe selection. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule units)

theorem regularEnergy_translate_sign (y : Space3) (z : Amp) :
    DS.translate y (signAmp z) = signAmp (DS.translate y z) := by
  funext k a
  by_cases h : a = sc <;> simp [DS.translate, signAmp, h, smul_eq_mul]

theorem regularEnergy_translate_mate (y : Space3) (z : Amp) :
    DS.translate y (realMate z) = realMate (DS.translate y z) := by
  have h (f : Amp) : DS.translate y f = spaceAmp y f := by
    funext k a
    simp only [DS.translate, spaceAmp, cis, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg,
      mul_neg, neg_mul]
    rw [real_inner_comm k y]
  simp only [h, space_mate]

private theorem regularEnergy_scalar_sign (z : Amp) : scalar (signAmp z) = -scalar z := by
  funext k a
  cases a <;> simp [scalar, signAmp, sc]

private theorem regularEnergy_scalar_mate (z : Amp) : scalar (realMate z) = realMate (scalar z) := by
  funext k a
  cases a <;> simp [scalar, realMate]

theorem regularEnergyCanonicalProbePower_sign {n : ℕ} (p : Fin n → Amp) (z : Amp) :
    probePower p (signAmp z) = probePower p z := by
  unfold probePower
  apply Finset.sum_congr rfl
  intro i _
  rw [regularEnergy_scalar_sign]
  have hpair : pairAmp (p i) (-scalar z) = -pairAmp (p i) (scalar z) := by
    simp only [pairAmp, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, integral_neg]
  rw [hpair, norm_neg]

/-- The canonical power of a list closed under the physical mate
is unchanged by momentum reversal, even when its tests are complex. -/
theorem regularEnergyCanonicalProbePower_mate {n : ℕ} (p : Fin n → Amp)
    (π : Equiv.Perm (Fin n)) (hp : ∀ i, realMate (p i) = p (π i)) (z : Amp) :
    probePower p (realMate z) = probePower p z := by
  unfold probePower
  rw [← Equiv.sum_comp π (fun i => ‖pairAmp (p i) (scalar (realMate z))‖ ^ 2)]
  apply Finset.sum_congr rfl
  intro i _
  rw [regularEnergy_scalar_mate, ← hp, mate_pair, Complex.norm_conj]

/-- Real-valued radial scalar probes are a sufficient pointwise
criterion for the mate invariance of the installed probe power. -/
theorem regularEnergyCanonicalProbePower_mate_of_real_radial {n : ℕ} (p : Fin n → Amp)
    (hScalar : ∀ i, scalar (p i) = p i) (hRad : ∀ i, radialScalar (p i))
    (hReal : ∀ i k, conj (p i k sc) = p i k sc) (z : Amp) :
    probePower p (realMate z) = probePower p z := by
  apply regularEnergyCanonicalProbePower_mate p (.refl _) (fun i => ?_) z
  funext k a
  cases a with
  | inl q =>
    have hzero (k : Space3) : p i k (.inl q) = 0 :=
      (congrFun (congrFun (hScalar i) k) (.inl q)).symm
    simp [realMate, hzero]
  | inr u =>
    cases u
    change conj (p i (-k) sc) = p i k sc
    rw [hRad i (-k) k (norm_neg k), hReal i k]

theorem regularEnergyStageWeight_sign {s : Schedule} {j : ℕ} (S : Stage s j) (z : Amp) :
    weight S.probe S.cutoff (signAmp z) = weight S.probe S.cutoff z := by
  funext y
  rw [weight, weight, regularEnergy_translate_sign, regularEnergyCanonicalProbePower_sign]

theorem regularEnergyStageWeight_mate {s : Schedule} {j : ℕ} (S : Stage s j)
    (π : Equiv.Perm (Fin S.count)) (hp : ∀ i, realMate (S.probe i) = S.probe (π i)) (z : Amp) :
    weight S.probe S.cutoff (realMate z) = weight S.probe S.cutoff z := by
  funext y
  rw [weight, weight, regularEnergy_translate_mate, regularEnergyCanonicalProbePower_mate _ π hp]

private theorem regularEnergyAnnular_mate {p : Amp} (hp : Annular p) : Annular (realMate p) := by
  obtain ⟨hAmp, hSmooth, a, b, ha, hab, hBand⟩ := hp
  refine ⟨mate_valid hAmp, fun c n => ?_, a, b, ha, hab, ?_⟩
  · exact Complex.conjCLE.contDiff.comp ((hSmooth c n).comp contDiff_id.neg)
  · intro k hk
    have h := hBand (-k) (by simpa only [norm_neg] using hk)
    funext c
    simp [realMate, h]

/-- Keep both a separating annular test and its canonical mate. The
physical mesh and the native power formula are used with this selected
list, and the original threshold still has the factor-four margin. -/
theorem regularEnergySelectMateClosedNativeProbes
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Continuation g J) (t : ℝ) :
    ∃ n : ℕ, ∃ p : Fin n → Amp, ∃ e > (0 : ℝ),
      (∀ i, Annular (p i) ∧ scalar (p i) = p i ∧ radialScalar (p i)) ∧
      (∃ π : Equiv.Perm (Fin n), ∀ i, realMate (p i) = p (π i)) ∧
      ∀ L ∈ Icc (1 / 4 : ℝ) 4, 4 * e ≤ probePower p (L • dilate L (toAmp units (A.y t))) := by
  obtain ⟨n, p, e, he, hp, hPower⟩ := continuation_select_native_probes A t
  let q : Fin n ⊕ Fin n → Amp := Sum.elim p (fun i => realMate (p i))
  let I : (Fin n ⊕ Fin n) ≃ Fin (n+n) := finSumFinEquiv
  let p' := q ∘ I.symm
  let π : Equiv.Perm (Fin (n+n)) := (I.symm.trans (Equiv.sumComm (Fin n) (Fin n))).trans I
  refine ⟨n+n, p', e, he, ?_, ⟨π, ?_⟩, ?_⟩
  · intro i
    change Annular (q (I.symm i)) ∧ scalar (q (I.symm i)) = q (I.symm i) ∧
      radialScalar (q (I.symm i))
    cases I.symm i with
    | inl l => exact hp l
    | inr l =>
      refine ⟨regularEnergyAnnular_mate (hp l).1, ?_, ?_⟩
      · change scalar (realMate (p l)) = realMate (p l)
        rw [regularEnergy_scalar_mate, (hp l).2.1]
      · intro k k' h
        change conj (p l (-k) sc) = conj (p l (-k') sc)
        rw [(hp l).2.2 (-k) (-k') (by simpa only [norm_neg] using h)]
  · intro i
    change realMate (q (I.symm i)) = q (I.symm (I ((Equiv.sumComm (Fin n) (Fin n)) (I.symm i))))
    rw [I.symm_apply_apply]
    cases I.symm i with
    | inl _ => rfl
    | inr l => exact mate_involutive (p l)
  · intro L hL
    apply (hPower L hL).trans
    unfold probePower
    rw [← Equiv.sum_comp I (fun i => ‖pairAmp (p' i) _‖ ^ 2), Fintype.sum_sum_type]
    simp only [p', Function.comp_apply, I.symm_apply_apply, q, Sum.elim_inl, Sum.elim_inr]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end QG.Scalar.Fields
