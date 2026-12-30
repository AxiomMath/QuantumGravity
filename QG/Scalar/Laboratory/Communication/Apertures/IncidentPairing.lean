import QG.Scalar.Laboratory.Controls.LabFrameSynthesisAtDyad

/-! The adjoint frame pairing for the incident packets, including
columns cut off by a shell event. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson Canonical.InstalledSupply
open private QG.Scalar.Laboratory.positionLeg_integrable QG.Scalar.Laboratory.positionLegRow QG.Scalar.Laboratory.positionScale QG.Scalar.Laboratory.positionRow_prod
  QG.Scalar.Laboratory.positionRow_integrable QG.Scalar.Laboratory.labelSectors from QG.Scalar.Laboratory.Controls.LabFrameSynthesis

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j : ℕ}

private theorem leg_pairing (E : Envelopes) (i : Fin 40) (p : Space3) :
    (∫ X, conj (QG.Scalar.Laboratory.positionLegRow c j p X) * positionLeg E j i X) =
      packetAmp c E j i p sc := by
  simp only [packetAmp, ite_true, envelopeTransform, real_inner_smul_left, ← integral_const_mul,
    QG.Scalar.Laboratory.positionLegRow, QG.Scalar.Laboratory.positionScale, map_mul, Complex.conj_ofReal, cis, ← Complex.exp_conj,
    Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul, mul_assoc]

private theorem position_pairing (E : Envelopes) (p : Forty) :
    (∫ X, conj (positionRow c (physicalS j) p X) * packet E j X) =
      ∏ i, packetAmp c E j i (p i) sc := by
  let f (i : Fin 40) (X : Space3) := conj (QG.Scalar.Laboratory.positionLegRow c j (p i) X) * positionLeg E j i X
  calc
    _ = ∫ X : Forty, ∏ i, f i (X i) := by
      apply integral_congr_ae
      refine ae_of_all _ fun X => ?_
      simp only [QG.Scalar.Laboratory.positionRow_prod, map_prod, f, Finset.prod_mul_distrib]
      rfl
    _ = ∏ i, ∫ X, f i X := integral_fintype_prod_volume_eq_prod f
    _ = _ := Finset.prod_congr rfl fun i _ => leg_pairing E i (p i)

private theorem packet_integrable (E : Envelopes) (j : ℕ) : Integrable (packet E j) :=
  Integrable.fintype_prod (QG.Scalar.Laboratory.positionLeg_integrable E j)

theorem incident_pairing (D : Labels x j) (E : Envelopes) (z u : x.H.E) :
    (∫ X, ⟪D.atFrame z X, packet E j X • u⟫_ℂ) =
      ∫ p, ⟪D.momentum z p, (∏ i, packetAmp c E j i (p i) sc) • u⟫_ℂ := by
  let f (X p : Forty) := conj (positionRow c (physicalS j) p X) * packet E j X * ⟪D.momentum z p, u⟫_ℂ
  have hpos : Continuous (fun w : Forty × Forty => positionRow c (physicalS j) w.2 w.1) := by
    unfold positionRow cis
    fun_prop
  have hf : Integrable (fun w : Forty × Forty => f w.1 w.2) (volume.prod volume) := by
    let C := ‖(((physicalS j * c.length / (2 * Real.pi)) ^ (60 : ℕ) : ℝ) : ℂ)‖
    apply (((packet_integrable E j).norm.const_mul C).mul_prod ((D.reads z).1.norm.mul_const ‖u‖)).mono'
    · exact (hpos.star.aestronglyMeasurable.mul (packet_integrable E j).aestronglyMeasurable.comp_fst).mul
        ((D.reads z).1.aestronglyMeasurable.comp_snd.inner aestronglyMeasurable_const)
    · refine ae_of_all _ fun w => ?_
      dsimp only [f]
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      have he : ‖positionRow c (physicalS j) w.2 w.1‖ = C := by
        rw [positionRow, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, mul_one]
      rw [he]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)
  calc
    _ = ∫ X, ∫ p, f X p := by
      apply integral_congr_ae
      refine ae_of_all _ fun X => ?_
      dsimp only
      rw [Labels.atFrame, ← inner_conj_symm, ← integral_inner (QG.Scalar.Laboratory.positionRow_integrable D z X),
        ← integral_conj]
      apply integral_congr_ae
      refine ae_of_all _ fun p => ?_
      dsimp only [f]
      rw [inner_conj_symm, inner_smul_left, inner_smul_right, ← mul_assoc]
    _ = ∫ p, ∫ X, f X p := integral_integral_swap hf
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun p => ?_
      simp only [f, integral_mul_const, position_pairing, inner_smul_right]

theorem labels_idempotent (D : Labels x j) (v : x.H.E) : D.U (D.U v) = D.U v := by
  apply (QG.Scalar.Laboratory.labelSectors x).ext
  intro n
  filter_upwards [D.selects n (D.U v), D.selects n v] with k hk hv
  funext a
  change x.F.wave n (D.U (D.U v)) k a = x.F.wave n (D.U v) k a
  rw [hk, hv]
  split_ifs <;> rfl

theorem selected_of_highColumn {D : Labels x j} {v : Forty → x.H.E} {b : x.H.E}
    (h : highColumn D v b) : D.U b = b := by
  apply ext_inner_left ℂ
  intro z
  have hm : D.momentum (D.U z) =ᵐ[volume] D.momentum z := by
    have hread (m : ℕ) : ∀ᵐ p ∂volume,
        x.F.wave m (D.momentum (D.U z) p) =ᵐ[volume] x.F.wave m (D.momentum z p) := by
      filter_upwards [(D.reads (D.U z)).2.2 m, (D.reads z).2.2 m] with p hp hz
      rw [labels_idempotent] at hp
      exact hp.trans hz.symm
    exact (ae_all_iff.mpr hread).mono fun p hp => (QG.Scalar.Laboratory.labelSectors x).ext hp
  have he : D.atFrame (D.U z) = D.atFrame z := by
    funext X
    exact integral_congr_ae (hm.mono fun p hp => by simp only [hp])
  rw [← QG.Scalar.Laboratory.labels_selection_symmetric, h.2, h.2, he]

end QG.Scalar.Measurements.Laboratory
