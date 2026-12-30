import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage
import QG.Boson.Free

/-! Spatial conjugation of one-leg rows on the physical Fock carrier. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral

open private countContract_ae from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private countAnnihilation_other from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical
open private countUnitary_continuous_apply from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage

variable {H : Hilbert} (S : Sectors H)

private def countSpatial (hbar : ℝ) (b : Space3) : Unitary H H :=
  translations (S.fock hbar).charge hbar (0,-b)

private theorem countSpatial_continuous (hbar : ℝ) (v : H.E) :
    Continuous fun b => countSpatial S hbar b v :=
  (translations_strong (hbar := hbar) (S.fock hbar).charge v).comp (by fun_prop)

/-- The translated bounded block is strongly continuous. This also applies
to the smooth middle ladder on any fixed occupation columns. -/
theorem relativeEntry_countSpatial_conjugation_continuous (hbar : ℝ) (T : Op H) (v : H.E) :
    Continuous fun b => countSpatial S hbar b (T (countSpatial S hbar (-b) v)) :=
  countUnitary_continuous_apply (countSpatial_continuous S hbar)
    (T.continuous.comp ((countSpatial_continuous S hbar v).comp continuous_neg))

private theorem countSpatial_phase {hbar : ℝ} (hh : hbar ≠ 0) (b : Space3) {n : ℕ} (k : Shell n) :
    character hbar (0,-b) (freeTotal hbar k) = cis (⟪∑ j, k j, b⟫_ℝ) := by
  rw [character, freeTotal_space, zero_mul, zero_sub, inner_neg_left, neg_neg,
    ← Finset.smul_sum, real_inner_smul_right, real_inner_comm b, mul_div_cancel_left₀ _ hh]
  rfl

private theorem countSpatial_wave {hbar : ℝ} (hh : hbar ≠ 0) (b : Space3) (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, S.wave n (countSpatial S hbar b v) k =
      cis (⟪∑ j, k j, b⟫_ℝ) • S.wave n v k := by
  filter_upwards [S.charge_bounded (hbar := hbar) (charBB hbar (0,-b)) n v] with k hk
  exact hk.trans (by rw [countSpatial_phase hh])

private theorem countSpatial_cis_mul (x y : ℝ) : cis (x+y) = cis x * cis y := by
  rw [cis, cis, cis, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Conjugation by the physical translations produces the exact phase on
the removed mode. The common spectator phase cancels. -/
theorem relativeEntry_countAnnihilation_spatial {hbar : ℝ} (hh : hbar ≠ 0) (n : ℕ)
    {f : Amp} (hf : Amplitude f) (v : H.E) (b : Space3) :
    relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf b) v =
      countSpatial S hbar b (relativeEntry_countAnnihilation S n
        (relativeEntry_countProbe_memLp hf 0) (countSpatial S hbar (-b) v)) := by
  apply S.ext
  intro m
  let u := countSpatial S hbar (-b) v
  let C := relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf 0) u
  by_cases hm : m = n
  · subst m
    have hIn := countContract_ae (P := fun (a : Modes 1) (x : Modes n) =>
      S.wave (1+n) u (Removal.join a x).1 (Removal.join a x).2 =
        (cis (⟪∑ j, (Removal.join a x).1 j, -b⟫_ℝ) • S.wave (1+n) v (Removal.join a x).1) (Removal.join a x).2)
      (ae_join (d := 1) (n := n) (countSpatial_wave S hh (-b) (1+n) v))
    filter_upwards [relativeEntry_countAnnihilation_wave S n (relativeEntry_countProbe_memLp hf b) v,
      relativeEntry_countAnnihilation_wave S n (relativeEntry_countProbe_memLp hf 0) u,
      countSpatial_wave S hh b n C, hIn] with q h₁ h₂ h₃ h₄
    change _ = S.wave n (countSpatial S hbar b C) q
    rw [h₁, h₃]
    rw [show S.wave n C q = _ from h₂]
    funext p
    simp only [relativeEntry_countContract, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h₄ p] with a ha
    simp only [Pi.smul_apply, smul_eq_mul] at ha
    simp only [raw, ha]
    have h0 : cis 0 = 1 := by simp [cis]
    simp only [relativeEntry_countProbe, inner_zero_right, neg_zero, h0, one_mul]
    rw [show (∑ j, (Removal.join a (q, p)).1 j) = a.1 0 + ∑ j, q j by
      simp [Removal.join, Fin.sum_univ_add]]
    rw [inner_neg_right, inner_add_left, neg_add, countSpatial_cis_mul]
    have hone : cis (⟪∑ j, q j, b⟫_ℝ) * cis (-⟪∑ j, q j, b⟫_ℝ) = 1 := by
      rw [← countSpatial_cis_mul, add_neg_cancel]
      simp [cis]
    calc
      _ = (cis (⟪∑ j, q j, b⟫_ℝ) * cis (-⟪∑ j, q j, b⟫_ℝ)) *
          (cis (-⟪a.1 0, b⟫_ℝ) * conj (f (a.1 0) (a.2 0)) *
            ((Real.sqrt (((1+n).factorial : ℝ) / n.factorial) : ℂ) *
              S.wave (1+n) v (Removal.join a (q,p)).1 (Removal.join a (q,p)).2)) := by rw [hone, one_mul]
      _ = _ := by ring
  · filter_upwards [countAnnihilation_other S n m hm (relativeEntry_countProbe_memLp hf b) v,
      countAnnihilation_other S n m hm (relativeEntry_countProbe_memLp hf 0) u,
      countSpatial_wave S hh b m C] with q h₁ h₂ h₃
    change _ = S.wave m (countSpatial S hbar b C) q
    rw [h₁, h₃, show S.wave m C q = 0 from h₂, smul_zero]
    rfl

end QG.Scalar.Fields
