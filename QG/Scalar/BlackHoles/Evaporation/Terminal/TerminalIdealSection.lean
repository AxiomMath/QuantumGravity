import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularMarginal
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! The canonical ideal terminal column is a vector of its terminal L² space. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.ScalarModel.RecordTape QG.Recognition QG.Witness
open QG.Canonical.BH.IdleLaw QG.Canonical.PartnerSplit QG.Scalar.Records

namespace QG.Scalar.Evaporation

private theorem degree_measurable {n : ℕ} {f : Mat3 → ℂ} (hf : f ∈ Driven.degree n) :
    Measurable f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, a, b, rfl⟩ := hf
    exact Finset.measurable_prod _ fun r _ =>
      Complex.continuous_ofReal.measurable.comp
        ((measurable_pi_apply (b r)).comp (measurable_pi_apply (a r)))
  | zero => exact measurable_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul z f _ hf => exact measurable_const.mul hf

private theorem split_pair_continuous {H K E : Hilbert} (S : Split H K E) :
    Continuous (fun p : H.E × K.E => S.pair p.1 p.2) := by
  let J : H.E →ₗ[ℂ] K.E →L[ℂ] E.E := {
    toFun u := pairWith (swapLegs S) u
    map_add' u v := by
      apply ContinuousLinearMap.ext
      intro w
      exact map_add (pairWith S w) u v
    map_smul' z u := by
      apply ContinuousLinearMap.ext
      intro w
      exact map_smul (pairWith S w) z u }
  have hJ (u : H.E) : ‖J u‖ ≤ 1 * ‖u‖ := by
    refine (J u).opNorm_le_bound (mul_nonneg zero_le_one (norm_nonneg u)) ?_
    intro v
    change ‖S.pair u v‖ ≤ _
    rw [pairNorm, one_mul]
  exact ((J.mkContinuous 1 hJ).continuous.comp continuous_fst).clm_apply continuous_snd

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}

private theorem angular_partner_measurable (P : Opening B s) (j : P.partnerFrame.Index) :
    Measurable (fun z : Mat3 × QG.Canonical.PartnerFrame.Signs =>
      P.partnerFrame.partner P.frame.χ z.1 z.2 j) := by
  let := P.frame.uniform.1
  have hχ : Measurable (fun g => (P.frame.χ g : ℂ)) := degree_measurable P.frame.spectrum
  have hB := degree_measurable (P.partnerFrame.angular j.1)
  have hM : Measurable (fun q : Mat3 × Mat3 => q.1.transpose * q.2) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.measurable_sum _ fun k _ => ?_
    have hki : Measurable (fun a : Mat3 => a k i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply k)
    have hkj : Measurable (fun a : Mat3 => a k j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply k)
    exact (hki.comp measurable_fst).mul (hkj.comp measurable_snd)
  have h : Measurable (fun q : Mat3 × Mat3 =>
      conj (P.partnerFrame.basis j.1 q.2) * (P.frame.χ (q.1.transpose * q.2) : ℂ)) :=
    (Complex.continuous_conj.measurable.comp (hB.comp measurable_snd)).mul (hχ.comp hM)
  apply measurable_from_prod_countable_left
  intro a
  change Measurable (fun g : Mat3 => (QG.Canonical.PartnerFrame.character j.2 a / 2) *
    ∫ k, conj (P.partnerFrame.basis j.1 k) * P.frame.χ (g.transpose * k) ∂P.frame.μ)
  exact measurable_const.mul (h.stronglyMeasurable.integral_prod_right' (ν := P.frame.μ)).measurable

private theorem signed_coeff_aemeasurable (P : Opening B s) (G : Feed p P)
    (v : (Dits P.orient).E) (j : Fin (QG.ScalarModel.BH.IdleLaw.dimension P.d P.initial)) :
    AEMeasurable (fun z : Mat3 × QG.Canonical.PartnerFrame.Signs =>
      P.frame.enter ((G.admission.rotate z.1 z.2).symm v) j)
      (P.frame.μ.prod Measure.count) := by
  let a₀ := G.sections.pre
  let u := P.frame.enter.toContinuousLinearMap.adjoint (ket j)
  let V (a : QG.Canonical.PartnerFrame.Signs) : Unitary x.H x.H :=
    signedAction x (LinearIsometryEquiv.refl ℂ x.H.E) P.axes.parity a
  let z (a : QG.Canonical.PartnerFrame.Signs) :=
    a₀.toContinuousLinearMap.adjoint ((V a).symm (a₀ v))
  choose coeff hdeg hagree using fun a => P.frame.spin (z a) u
  let F (p : Mat3 × QG.Canonical.PartnerFrame.Signs) := conj (coeff p.2 p.1)
  have hF : Measurable F :=
    measurable_from_prod_countable_left fun a =>
      Complex.continuous_conj.measurable.comp (degree_measurable (hdeg a))
  apply hF.aemeasurable.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae P.frame.uniform.2.1] with q hq
  have hr : P.axes.rotation q.1 (a₀ u) = a₀ (P.frame.rotate q.1 u) := by
    have he := G.admission.action q.1 hq (false, false) u
    rw [G.admission.unsigned q.1 hq] at he
    simpa [Data.full, signedAction, a₀] using he
  have hV : a₀ (G.admission.rotate q.1 q.2 u) = V q.2 (a₀ (P.frame.rotate q.1 u)) := by
    rw [← G.admission.action q.1 hq q.2 u]
    dsimp [Data.full, signedAction, V]
    rw [hr]
  symm
  calc
    _ = ⟪ket j, P.frame.enter ((G.admission.rotate q.1 q.2).symm v)⟫_ℂ :=
      (EuclideanSpace.basisFun_inner _ _ _ _).symm
    _ = ⟪u, (G.admission.rotate q.1 q.2).symm v⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left P.frame.enter.toContinuousLinearMap _ _).symm
    _ = ⟪G.admission.rotate q.1 q.2 u, v⟫_ℂ := by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        ((G.admission.rotate q.1 q.2).inner_map_map u ((G.admission.rotate q.1 q.2).symm v)).symm
    _ = ⟪a₀ (G.admission.rotate q.1 q.2 u), a₀ v⟫_ℂ := (a₀.inner_map_map _ _).symm
    _ = ⟪a₀ (P.frame.rotate q.1 u), (V q.2).symm (a₀ v)⟫_ℂ := by
      rw [hV]
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        ((V q.2).inner_map_map (a₀ (P.frame.rotate q.1 u)) ((V q.2).symm (a₀ v)))
    _ = ⟪P.frame.rotate q.1 u, z q.2⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right a₀.toContinuousLinearMap _ _).symm
    _ = conj ⟪z q.2, P.frame.rotate q.1 u⟫_ℂ := (inner_conj_symm _ _).symm
    _ = F q := by rw [← hagree q.2 q.1 hq]

private theorem terminalSeed_aestronglyMeasurable (P : Opening B s) (G : Feed p P)
    (v : (Dits P.orient).E) :
    AEStronglyMeasurable (fun z : Mat3 × QG.Canonical.PartnerFrame.Signs =>
      P.transport.out (QG.Canonical.PartnerEntry.seed G.admission P.transport z.1 z.2 v))
      (P.frame.μ.prod Measure.count) := by
  have hSeed : AEStronglyMeasurable (fun z : Mat3 × QG.Canonical.PartnerFrame.Signs =>
      QG.Canonical.PartnerEntry.seed G.admission P.transport z.1 z.2 v)
      (P.frame.μ.prod Measure.count) := by
    unfold QG.Canonical.PartnerEntry.seed
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    exact (((signed_coeff_aemeasurable P G v i).mul
      (angular_partner_measurable P j).aemeasurable).div_const 2).aestronglyMeasurable.smul
        aestronglyMeasurable_const
  exact P.transport.out.continuous.comp_aestronglyMeasurable hSeed

variable {T : Table B} {D : Placement Y T} {L : Chart D}
  {A : QG.Canonical.BH.Occupation B} {i : Bool} {R : ℝ}

private theorem terminalIdeal_norm_sq_entry (N : Link D L) (h : R ≥ A.first)
    (s : Live B) (t : ℝ) (v : Letters.E) (q : Four × Mat3 × QG.Canonical.PartnerFrame.Signs)
    (hq : spinFrame q.2.1) :
    ‖idealExit N A i h s t v q.1 q.2.1 q.2.2‖ ^ 2 =
      (∑ j, ‖exitOld N A i h s t v j (QG.Canonical.OldSpectrum.offset t q.1)‖ ^ 2) / 4 := by
  let P := T.atKey s
  let e (j : Fin P.orient) (q : Four) :=
    exitOld N A i h s t v j (QG.Canonical.OldSpectrum.offset t q)
  have E := terminalIdeal_old_entry (i := i) N h s t v q.1 hq q.2.2 (1 : Op x.H)
  rw [P.join.joint.left.total] at E
  change (⟪idealExit N A i h s t v q.1 q.2.1 q.2.2,
    idealExit N A i h s t v q.1 q.2.1 q.2.2⟫_ℂ).re =
      (∑ j, (⟪e j q.1, e j q.1⟫_ℂ).re) / 4 at E
  calc
    _ = (⟪idealExit N A i h s t v q.1 q.2.1 q.2.2,
      idealExit N A i h s t v q.1 q.2.1 q.2.2⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = _ := E
    _ = _ := congrArg (fun r : ℝ => r / 4)
      (Finset.sum_congr rfl fun j _ => (norm_sq_eq_re_inner (𝕜 := ℂ) (e j q.1)).symm)

/-- The canonical ideal exit is square integrable on its original age, centre,
frame and counting-sign law. -/
theorem terminalIdeal_memLp (N : Link D L) (h : R ≥ A.first)
    (s : Live B) (t : ℝ) (v : Letters.E) :
    MemLp (fun q => idealExit N A i h s t v q.1 q.2.1 q.2.2)
      2 (terminalMeasure (T.atKey s).frame.μ) := by
  let P := T.atKey s
  let ν := P.frame.μ.prod (Measure.count : Measure QG.Canonical.PartnerFrame.Signs)
  let μ := terminalMeasure P.frame.μ
  let := P.frame.uniform.1
  let e (j : Fin P.orient) (q : Four) :=
    exitOld N A i h s t v j (QG.Canonical.OldSpectrum.offset t q)
  have he (j : Fin P.orient) : MemLp (e j) 2 (volume : Measure Four) :=
    (Lp.memLp _).comp_measurePreserving (QG.Canonical.OldSpectrum.offset_preserves t)
  have hsm : AEStronglyMeasurable
      (fun q => idealExit N A i h s t v q.1 q.2.1 q.2.2) μ := by
    unfold idealExit
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    exact (split_pair_continuous P.join.joint).comp_aestronglyMeasurable
      (((he j).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (ν := ν))).prodMk
        ((terminalSeed_aestronglyMeasurable P (N.source s) (ket j)).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Four)))))
  apply (memLp_two_iff_integrable_sq_norm hsm).mpr
  have hnorm : Integrable (fun q : Four => (∑ j, ‖e j q‖ ^ 2) / 4) :=
    (integrable_finsetSum _ fun j _ => (he j).integrable_norm_pow (p := 2) (by decide)).div_const 4
  apply (hnorm.comp_fst ν).congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_fst.ae P.frame.uniform.2.1)] with q hq
  exact (terminalIdeal_norm_sq_entry (i := i) N h s t v q hq).symm

/-- The ideal section for the terminal comparison, with the original pointwise
formula almost everywhere. -/
def terminalIdeal_section (N : Link D L) (h : R ≥ A.first) (s : Live B) (t : ℝ) (v : Letters.E) :
    Lp (T.atKey s).join.total.E 2 (terminalMeasure (T.atKey s).frame.μ) :=
  (terminalIdeal_memLp (i := i) N h s t v).toLp _

theorem terminalIdeal_section_ae (N : Link D L) (h : R ≥ A.first)
    (s : Live B) (t : ℝ) (v : Letters.E) :
    ∀ᵐ q ∂terminalMeasure (T.atKey s).frame.μ,
      terminalIdeal_section (i := i) N h s t v q = idealExit N A i h s t v q.1 q.2.1 q.2.2 :=
  (terminalIdeal_memLp (i := i) N h s t v).coeFn_toLp

/-- The ideal terminal mass is exactly the bare old mass, with the original
offset measure and the counting measure on both signs. -/
theorem terminalIdeal_section_norm_sq (N : Link D L) (h : R ≥ A.first)
    (s : Live B) (t : ℝ) (v : Letters.E) :
    ‖terminalIdeal_section (i := i) N h s t v‖ ^ 2 =
      ∑ j, ‖exitOld N A i h s t v j‖ ^ 2 := by
  let P := T.atKey s
  let ν := P.frame.μ.prod (Measure.count : Measure QG.Canonical.PartnerFrame.Signs)
  let μ := terminalMeasure P.frame.μ
  let u := terminalIdeal_section (i := i) N h s t v
  let e (j : Fin P.orient) := QG.Canonical.OldSpectrum.inOffset x.H t (exitOld N A i h s t v j)
  let := P.frame.uniform.1
  have hν : ν.real Set.univ = 4 := by
    have hprod : ν Set.univ =
        Measure.count (Set.univ : Set QG.Canonical.PartnerFrame.Signs) := by
      change P.frame.μ.prod Measure.count Set.univ = _
      conv_lhs => rw [← (Set.univ_prod_univ : (Set.univ : Set Mat3) ×ˢ
        (Set.univ : Set QG.Canonical.PartnerFrame.Signs) = _)]
      rw [Measure.prod_prod, measure_univ, one_mul]
    rw [Measure.real_def, hprod, ← Measure.real_def, Measure.count_real_univ,
      Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]
    norm_num
  have hEq : ∀ᵐ q ∂μ, ‖u q‖ ^ 2 = (∑ j, ‖e j q.1‖ ^ 2) / 4 := by
    have he (j : Fin P.orient) := (Measure.quasiMeasurePreserving_fst (ν := ν)).ae
      (QG.Canonical.OldSpectrum.inOffset_ae t (exitOld N A i h s t v j))
    filter_upwards [terminalIdeal_section_ae (i := i) N h s t v, ae_all_iff.mpr he,
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Four))).ae
        ((Measure.quasiMeasurePreserving_fst (ν := (Measure.count :
          Measure QG.Canonical.PartnerFrame.Signs))).ae P.frame.uniform.2.1)] with q hu hq hg
    rw [show u q = _ from hu, terminalIdeal_norm_sq_entry (i := i) N h s t v q hg]
    exact congrArg (fun r : ℝ => r / 4)
      (Finset.sum_congr rfl fun j _ => congrArg (fun z : x.H.E => ‖z‖ ^ 2) (hq j).symm)
  have hOld (j : Fin P.orient) : Integrable (fun q => ‖e j q‖ ^ 2) :=
    (Lp.memLp (e j)).integrable_norm_pow (p := 2) (by decide)
  have hNorm (j : Fin P.orient) : (∫ q, ‖e j q‖ ^ 2) = ‖exitOld N A i h s t v j‖ ^ 2 := by
    rw [← (QG.Canonical.OldSpectrum.inOffset x.H t).norm_map (exitOld N A i h s t v j)]
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) (e j) (e j))]
    exact integral_congr_ae (.of_forall fun q => norm_sq_eq_re_inner (𝕜 := ℂ) (e j q))
  change ‖u‖ ^ 2 = _
  calc
    ‖u‖ ^ 2 = ∫ q, ‖u q‖ ^ 2 ∂μ := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
        ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
      exact integral_congr_ae (.of_forall fun q => (norm_sq_eq_re_inner (𝕜 := ℂ) (u q)).symm)
    _ = (4 : ℝ) * ((∫ q : Four, ∑ j, ‖e j q‖ ^ 2) / 4) := by
      rw [integral_congr_ae hEq, show μ = (volume : Measure Four).prod ν from rfl,
        integral_fun_fst (fun q : Four => (∑ j, ‖e j q‖ ^ 2) / 4), hν, smul_eq_mul, integral_div]
    _ = _ := by
      rw [show (4 : ℝ) * ((∫ q : Four, ∑ j, ‖e j q‖ ^ 2) / 4) =
        (∫ q : Four, ∑ j, ‖e j q‖ ^ 2) by ring, integral_finsetSum _ (fun j _ => hOld j)]
      exact Finset.sum_congr rfl fun j _ => hNorm j

end QG.Scalar.Evaporation
