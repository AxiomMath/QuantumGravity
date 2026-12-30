import QG.Scalar.Integration.Shapes.RegisteredShapeOriginalWalk
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningFrames

/-! Scalar reflection and rest rotation of the original partner seed coefficients. -/

noncomputable section

open Filter MeasureTheory Matrix QG.ScalarModel QG.ScalarModel.BH QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Opening)
open scoped Classical ComplexConjugate

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open private degree_continuous from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningFrames
open private partnerSpinFrame_mul partnerSpinFrame_transpose from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularAssembly
open private partnerVacancySO3_embedding from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorHaar

set_option autoImplicit false

namespace OriginalWalk

variable {c : Constants} {x : Realized c} {H : QG.ScalarModel.Null.Harmonics} {F : Barrier}
    {s : IdleLaw.Setting}

/-- Flipping the scalar sign multiplies the partner coordinate by its own character. -/
theorem partner_sign (P : OriginalWalk x H F s) (g : Mat3) (e : PartnerFrame.Signs)
    (j : P.partnerFrame.Index) :
    P.partnerFrame.partner P.frame.χ g e j =
      PartnerFrame.character j.2 (false, true) *
        P.partnerFrame.partner P.frame.χ g (e.1, !e.2) j := by
  rcases j with ⟨j, j₁, j₂⟩
  rcases e with ⟨e₁, e₂⟩
  cases j₂ <;> cases e₂ <;>
    simp [PartnerFrame.Data.partner, PartnerFrame.character] <;> ring

private def kernelCoefficient (P : OriginalWalk x H F s) (g : Mat3) (i : Fin P.partnerFrame.n) : ℂ :=
  ∫ h, conj (P.partnerFrame.basis i h) * (P.frame.χ (g.transpose * h) : ℂ) ∂P.frame.μ

private theorem reproduce_kernel {P : OriginalWalk x H F s}
    (G : Entry P) {g h : Mat3} (hg : spinFrame g) (hh : spinFrame h) :
    ∑ i, kernelCoefficient P g i * P.partnerFrame.basis i h =
      (P.frame.χ (g.transpose * h) : ℂ) := by
  have hr := G.admission.reproduce g h hg hh (false, false) (false, false)
  rw [ite_eq_left rfl, Fintype.sum_prod_type] at hr
  have hs (i : Fin P.partnerFrame.n) :
      (∑ t : PartnerFrame.Signs, P.partnerFrame.partner P.frame.χ g (false, false) (i, t) *
        P.partnerFrame.section (i, t) h (false, false)) =
        2 * (kernelCoefficient P g i * P.partnerFrame.basis i h) := by
    change (∑ t : PartnerFrame.Signs, (PartnerFrame.character t (false, false) / 2 *
      kernelCoefficient P g i) * (P.partnerFrame.basis i h *
        PartnerFrame.character t (false, false))) = _
    simp [PartnerFrame.character, PartnerFrame.Signs]
    ring
  simp_rw [hs, ← Finset.mul_sum] at hr
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hr

/-- The partner coordinate at the actual opening is the rotated coefficient
of the inverse-rotated frame, using the same matrix as the stored partner basis. -/
theorem partner_rotation {P : OriginalWalk x H F s}
    (G : Entry P) {g R : Mat3} (hg : spinFrame g) (hR : spinFrame R)
    (e : PartnerFrame.Signs) (j : P.partnerFrame.Index) :
    P.partnerFrame.partner P.frame.χ g e j =
      ∑ i, P.partnerFrame.rotation R j i * P.partnerFrame.partner P.frame.χ (R.transpose * g) e i := by
  let D := P.partnerFrame
  let z := kernelCoefficient P (R.transpose * g)
  let ψ (i : Fin D.n) (h : Mat3) := conj (D.basis j.1 h) * D.basis i (R.transpose * h)
  let ρ (i : Fin D.n) : ℂ := ∫ h, ψ i h ∂P.frame.μ
  have hψ (i : Fin D.n) : Integrable (ψ i) P.frame.μ := by
    have hc : Continuous (ψ i) := (Complex.continuous_conj.comp
      (degree_continuous (D.angular j.1))).mul ((degree_continuous (D.angular i)).comp
        (continuous_const.mul continuous_id))
    rw [QG.Scalar.Microscopic.partnerUniformFrames_eq_map P.frame.uniform]
    exact (integrable_map_measure hc.aestronglyMeasurable
      partnerVacancySO3_embedding.measurable.aemeasurable).mpr
      ((hc.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have hRt := partnerSpinFrame_transpose hR
  have hg' := partnerSpinFrame_mul hRt hg
  have hm (h : Mat3) : (R.transpose * g).transpose * (R.transpose * h) = g.transpose * h := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc g.transpose,
      ← Matrix.mul_assoc R, mul_eq_one_comm.mp hR.1, Matrix.one_mul]
  have he : (fun h => conj (D.basis j.1 h) * (P.frame.χ (g.transpose * h) : ℂ)) =ᵐ[P.frame.μ]
      fun h => ∑ i, z i * ψ i h := by
    filter_upwards [P.frame.uniform.2.1] with h hh
    have hw := reproduce_kernel G hg' (partnerSpinFrame_mul hRt hh)
    rw [hm] at hw
    rw [← hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [ψ]; ring
  have hk : kernelCoefficient P g j.1 = ∑ i, ρ i * z i := by
    calc
      _ = ∫ h, ∑ i, z i * ψ i h ∂P.frame.μ := integral_congr_ae he
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ => (hψ i).const_mul (z i))]
        simp only [integral_const_mul, ρ, mul_comm]
  rw [Fintype.sum_prod_type]
  have hf (i : Fin D.n) :
      (∑ t : PartnerFrame.Signs, D.rotation R j (i, t) *
        D.partner P.frame.χ (R.transpose * g) e (i, t)) =
        PartnerFrame.character j.2 e / 2 * (ρ i * z i) := by
    rw [Finset.sum_eq_single j.2]
    · have hRii : D.rotation R j (i, j.2) = ρ i := ite_eq_left rfl
      rw [hRii]
      change ρ i * (PartnerFrame.character j.2 e / 2 * z i) = _
      ring
    · intro t _ ht
      simp [PartnerFrame.Data.rotation, Ne.symm ht]
    · simp
  change PartnerFrame.character j.2 e / 2 * kernelCoefficient P g j.1 =
    ∑ i : Fin D.n, ∑ t : PartnerFrame.Signs, D.rotation R j (i, t) *
      D.partner P.frame.χ (R.transpose * g) e (i, t)
  simp_rw [hf]
  rw [← Finset.mul_sum, hk]

end OriginalWalk

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}

theorem partner_sign (P : Opening B s) (g : Mat3) (e : PartnerFrame.Signs)
    (j : P.partnerFrame.Index) :
    P.partnerFrame.partner P.frame.χ g e j =
      PartnerFrame.character j.2 (false, true) *
        P.partnerFrame.partner P.frame.χ g (e.1, !e.2) j :=
  OriginalWalk.partner_sign (OriginalWalk.ofOpening P) g e j

theorem partner_rotation {P : Opening B s} {b : Radius} {p : Body.Calibration b}
    (G : Feed p P) {g R : Mat3} (hg : spinFrame g) (hR : spinFrame R)
    (e : PartnerFrame.Signs) (j : P.partnerFrame.Index) :
    P.partnerFrame.partner P.frame.χ g e j =
      ∑ i, P.partnerFrame.rotation R j i * P.partnerFrame.partner P.frame.χ (R.transpose * g) e i :=
  OriginalWalk.partner_rotation (OriginalWalk.ofFeed G) hg hR e j

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
