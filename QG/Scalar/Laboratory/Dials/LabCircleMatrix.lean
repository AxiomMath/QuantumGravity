import QG.Scalar.Laboratory.Dials.LabDialColumns

/-! The finite addressed drive is the Fourier compression of the
angular derivative and the original operator-valued circle potential. -/

noncomputable section
open MeasureTheory
namespace QG.Scalar.Laboratory
open ScalarModel Canonical.Timing ContinuousLinearMap
open ScalarModel.Lab (Ordinary Means Step Frequency ω)

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {t : List (ℝ × ℝ)}

private theorem labCircle_cis_shift (a b u : ℝ) :
    cis ((b-a)*u) = cis (-a*u) * cis (b*u) := by
  rw [show (b-a)*u = -a*u+b*u by ring]
  unfold cis
  rw [← Complex.exp_add]
  push_cast
  ring_nf

/-- The entries of the genuine finite dial applied to arbitrary
frequency columns split into the exact diagonal clock frequency and
the Fourier coefficient of the pointwise physical control. -/
theorem labCircle_entry_apply_sum (C : Circle D S ε y g t) {r : ℕ}
    (k : Frequency r) (v : Frequency r → x.H.E) :
    (∑ l, C.entry k l (v l)) =
      ω k • v k + (16 : ℝ)⁻¹ •
        ∫ u in (-8 : ℝ)..8, cis (-ω k*u) • C.B u (∑ l, cis (ω l*u) • v l) := by
  classical
  let G (l : Frequency r) (u : ℝ) := cis ((ω l-ω k)*u) • C.B u
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hC : Continuous C.B := (C.regular.1 0).continuous
  have hG (l : Frequency r) : Continuous (G l) :=
    (hcis.comp (by fun_prop)).smul hC
  have hI (l : Frequency r) :
      ((∫ u in (-8 : ℝ)..8, G l u) (v l)) = ∫ u in (-8 : ℝ)..8, G l u (v l) :=
    ContinuousLinearMap.intervalIntegral_apply ((hG l).intervalIntegrable _ _) _
  have happly (l : Frequency r) : C.entry k l (v l) =
      (if k = l then ω l • v l else 0) + (16 : ℝ)⁻¹ • ∫ u in (-8 : ℝ)..8, G l u (v l) := by
    simp only [Circle.entry, add_apply, smul_apply]
    change (if k = l then ω l • (1 : Op x.H) else 0) (v l) +
      (16 : ℝ)⁻¹ • ((∫ u in (-8 : ℝ)..8, G l u) (v l)) = _
    rw [hI]
    split <;> simp
  simp only [happly, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hdiag : (∑ l : Frequency r, if k = l then ω l • v l else 0) = ω k • v k := by
    rw [Finset.sum_eq_single k]
    · rw [ite_eq_left rfl]
    · intro l _ hl
      rw [ite_eq_right (Ne.symm hl)]
    · simp
  rw [hdiag]
  congr 2
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_congr
    intro u _
    change (∑ l, G l u (v l)) = _
    simp only [G, labCircle_cis_shift, smul_apply, mul_smul, map_sum, map_smul, Finset.smul_sum]
  · intro l _
    exact (((ContinuousLinearMap.apply ℂ x.H.E (v l)).continuous.comp (hG l)).intervalIntegrable _ _)

end QG.Scalar.Laboratory
