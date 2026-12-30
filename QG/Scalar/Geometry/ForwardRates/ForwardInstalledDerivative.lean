import QG.Scalar.Geometry.ForwardRates.ForwardSignedDerivative
import QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeRawRows

/-! The signed derivative of the installed buffered ADM flow gives both
inverse prior quadratures with prices at every fixed energy order. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Composite QG.Canonical.BH.RegularFlow

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The fixed-date first variation of the original continuation flow
is the uncut screened path in the order-three phase norm. -/
theorem radial_forward_signed_derivative
    (A : Canonical.BH.Continuation g J) (a d : ℝ) {b : Amp} (hb : Annular b)
    {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H) (hEnd : |d-a| ≤ T) :
    HasDerivAt (fun z => coordinates 3 (A.flow a d (ray (A.y a) b z)))
      (coordinates 3 (toEnergy units (radialSelectedAnnularPath A a hT hTH b (d-a)))) 0 := by
  apply radial_forward_signed_derivative_of_noLoss A a d hb hT hTH hEnd
  intro K hK
  obtain ⟨B,hB,hPrice⟩ := radial_affine_physical_remainder_orderThree A hK
  refine ⟨B,hB,fun t ht u hu => ?_⟩
  obtain ⟨hSmooth,hRate⟩ := radial_signed_generator_spec A t hu
  exact hPrice t ht hu hSmooth hRate

/-- At a fixed prior resolution, the actual inverse tangent at the prior
date maps both annular quadratures to ordinary amplitudes with smooth
energy. On a compact set of entrance dates, each energy order has a
common relative bound and a common absolute bound for the finite list. -/
theorem compact_inverse_prior
    (A : Canonical.BH.Continuation g J) (p : Prior) (n : ℕ) {K : Set ℝ} (hK : IsCompact K) :
    (∀ a ∈ K, ∀ j : Fin (p.count n),
      Amplitude ((A.tangent a p.date).inverse (p.e j)) ∧
      Amplitude ((A.tangent a p.date).inverse (Complex.I • p.e j)) ∧
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ∧
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j)))) ∧
    ∀ m, ∃ E ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ a ∈ K, ∀ j : Fin (p.count n),
      (xNorm m (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ≤ E ∧
        xNorm m (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ≤ E) ∧
      (xNorm m (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ≤
          C * xNorm m (toEnergy units (p.e j)) ∧
        xNorm m (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ≤
          C * xNorm m (toEnergy units (Complex.I • p.e j))) := by
  obtain ⟨T,hT,hCover⟩ := exists_prior_centred_slab p hK
  have hTH : T < T + 1 := lt_add_of_pos_right _ zero_lt_one
  apply compact_inverse_prior_of_forward_phase_derivative A p n hK hT hTH hCover
  intro a ha b hb
  refine ⟨3, radial_forward_signed_derivative A a p.date hb hT hTH ?_⟩
  simpa only [abs_sub_comm] using hCover a ha

end QG.Scalar.Geometry.Dirichlet
