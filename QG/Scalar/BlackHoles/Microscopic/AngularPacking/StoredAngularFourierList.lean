import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularFourierTranslation
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictIncidentGram

/-! Coherent exterior bounds on the full original angular list. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Canonical QG.Scalar.Binding
open QG.Scalar.Binding.MovingSpin QG.Scalar.Binding.MovingSpinOrthogonality
open QG.ScalarModel.BH.IdleLaw hiding positionWave
open QG.ScalarModel.BH hiding count exterior
open scoped Classical ComplexConjugate ContDiff FourierTransform InnerProductSpace Matrix.Norms.Elementwise Topology

namespace QG.Scalar.Microscopic.StoredAngularFourierList

open QG.Canonical.RadialDelay (Position)
open StoredAngularFourierMoment
open StoredAngularFourierTail (radiusScale)
open StoredAngularFourierTranslation (install_translated_exterior_rapid)
open StoredAngularEnvelopeJets (envelope)
open StoredAngularProfiles (wave)
open StoredPartnerColumns (count)
open MovingSpinCover
open private partnerSpinPolynomialSpace partnerSpinPolynomialSpace_finrank_le
  partnerFrame_degree_mem partnerSpinIndex_card from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorSpan
open private index_card_bound from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularHaarJets
open private weighted_norm_sum_sq from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictIncidentGram

/-- Every supplied Haar-orthonormal frame fits the polynomial dimension
of the actual spin range, including for a different choice of basis. -/
theorem angular_dimension_le {s : IdleLaw.Setting} {μ : Measure Mat3} {m : ℝ}
    (D : PartnerFrame.Data s μ) (hμ : uniformFrames μ) (hm : threshold s ≤ m) :
    (D.n : ℝ) ≤ 343*m^6 := by
  let u (a : Fin D.n) (g : SU2) := D.basis a (cover g).val
  have hv (a : Fin D.n) : Continuous (u a) :=
    (StoredAngularAction.degree_smooth (D.angular a)).continuous.comp
      (continuous_subtype_val.comp continuous_cover)
  have hGram (a j : Fin D.n) : (∫ g : SU2, conj (u a g) * u j g ∂haar) =
      if a = j then 1 else 0 := by
    let F (g : Mat3) := conj (D.basis a g) * D.basis j g
    have hmap : Measure.map (fun g : SU2 => (cover g).val) haar = μ := by
      rw [partnerUniformFrames_eq_map hμ, ← map_haar,
        Measure.map_map continuous_subtype_val.measurable continuous_cover.measurable]
      rfl
    have hF : Continuous F :=
      ((StoredAngularAction.degree_smooth (D.angular a)).continuous.star).mul
        (StoredAngularAction.degree_smooth (D.angular j)).continuous
    calc
      _ = ∫ g, F g ∂(Measure.map (fun g : SU2 => (cover g).val) haar) :=
        (integral_map (continuous_subtype_val.comp continuous_cover).measurable.aemeasurable
          hF.aestronglyMeasurable).symm
      _ = ∫ g, F g ∂μ := by rw [hmap]
      _ = _ := D.orthogonal a j
  have hLI : LinearIndependent ℂ u := by
    apply Fintype.linearIndependent_iff.mpr
    intro b hb a
    have hZero (g : SU2) : ∑ j, b j * u j g = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hb g
    have hInt : (∫ g : SU2, ∑ j, b j * (conj (u a g) * u j g) ∂haar) = 0 := by
      have hPoint (g : SU2) : (∑ j, b j * (conj (u a g) * u j g)) = 0 := by
        calc
          _ = ∑ j, conj (u a g) * (b j * u j g) := Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [← Finset.mul_sum, hZero g, mul_zero]
      simp_rw [hPoint, integral_zero]
    rw [integral_finsetSum] at hInt
    · simp_rw [integral_const_mul, hGram] at hInt
      simpa [mul_ite, eq_comm] using hInt
    · intro j _
      exact (continuous_const.mul ((hv a).star.mul (hv j))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  let U (a : Fin D.n) : partnerSpinPolynomialSpace (2*Jp s) :=
    ⟨u a, partnerFrame_degree_mem (D.angular a)⟩
  have hU : LinearIndependent ℂ U := LinearIndependent.of_comp
    (partnerSpinPolynomialSpace (2*Jp s)).subtype hLI
  have hCard := hU.fintype_card_le_finrank.trans
    ((partnerSpinPolynomialSpace_finrank_le (2*Jp s)).trans_eq (partnerSpinIndex_card s).symm)
  have hCard' : D.n ≤ Fintype.card (PartnerSpinIndex s) := by
    simpa only [Fintype.card_fin] using hCard
  exact (Nat.cast_le.mpr hCard').trans (index_card_bound hm)

private theorem exterior_sum_le {c : Constants} (x : Realized c) {n : ℕ} (σ : Spins n)
    {ι : Type*} [Fintype ι] (u : ι → x.H.E) (a : ι → ℂ) (R : ℝ) :
    (∫ p in exterior R, ‖positionRead x σ (∑ j, a j • u j) p‖^2) ≤
      (∑ j, ‖a j‖^2) * ∑ j, ∫ p in exterior R, ‖positionRead x σ (u j) p‖^2 := by
  let A := positionRead x σ
  let t := ∑ j, ‖a j‖^2
  let S := exterior (n := n) R
  have hsum : ⇑(A (∑ j, a j • u j)) =ᵐ[volume]
      fun p => ∑ j, a j • A (u j) p := by
    rw [map_sum]
    simp_rw [map_smul]
    exact (Lp.coeFn_fun_finsetSum Finset.univ _).trans
      ((eventuallyEq_sum fun i _ => Lp.coeFn_smul (a i) (A (u i))).mono
        (fun p hp => by simpa only [Finset.sum_apply, Pi.smul_apply] using hp))
  have hPoint : ∀ᵐ p ∂volume.restrict S,
      ‖A (∑ j, a j • u j) p‖^2 ≤ t * ∑ j, ‖A (u j) p‖^2 := by
    filter_upwards [ae_restrict_of_ae hsum] with p hp
    rw [hp]
    refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a j‖) (fun j => ‖A (u j) p‖))
    simpa only [norm_smul] using norm_sum_le Finset.univ (fun j => a j • A (u j) p)
  have hInt (v : x.H.E) : IntegrableOn (fun p => ‖A v p‖^2) S :=
    ((Lp.memLp (A v)).integrable_norm_pow (by decide)).integrableOn
  have hMajor : IntegrableOn (fun p => t * ∑ j, ‖A (u j) p‖^2) S :=
    (integrable_finsetSum Finset.univ fun j _ => hInt (u j)).const_mul _
  have h := integral_mono_ae (hInt _) hMajor hPoint
  rwa [integral_const_mul, integral_finsetSum Finset.univ (fun j _ => hInt (u j))] at h

/-- The full coherent installed angular list in either scalar sector is
rapidly localized after every common permitted translation. The right
side is paid by the squared norm of the original coherent Fock input. -/
theorem install_list_exterior_rapid (c : Constants) (C η τ N : ℝ)
    (hη : 0 < η) (hτ : 0 < τ) (hτ' : τ ≤ 7/36) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ m : ℝ in atTop,
      ∀ {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
        {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
        {μ : Measure Mat3} (P : QG.Canonical.BH.IdleLaw.Opening B s) (D : PartnerFrame.Data s μ),
        uniformFrames μ → ∀ (hp : 7*P.ports.C < C) (hd : P.d.C < C) (hm : 0 < m),
        threshold s ≤ m → ∃ v : D.Index → x.H.E,
          PartnerFrame.Carries D x v ∧
          (∀ j, BodyPlacement.Partner x s P.d.partner m τ C (v j) ∧
            x.F.wave (count j.2.2) (v j) =ᵐ[volume]
              vacancyScalarSector (wave D (envelope (τ := τ) P hp hd hm j.2.2).envelope (j.1,j.2.1))) ∧
          ∀ (odd : Bool) (a : Fin D.n × Bool → ℂ) (X : Space3), ‖X‖ ≤ (r s.1)^(1/4 : ℝ) →
            let u := ∑ j, a j • v (j.1,j.2,odd)
            (∫ p in exterior (radiusScale c * η * m), ‖positionRead x (vacancyScalarSpin (count odd))
                (SpatialInput.translate x X u) p‖^2) ≤ K*m^(-N)*‖u‖^2 := by
  obtain ⟨K, hK, hInstall⟩ := install_translated_exterior_rapid c C η τ (N+6) hη hτ hτ'
  refine ⟨686*K, mul_nonneg (by norm_num) hK, ?_⟩
  filter_upwards [hInstall] with m hI
  intro x w f J F B s μ P D hμ hp hd hm ht
  obtain ⟨v, hCarries, hV⟩ := hI P D hμ hp hd hm ht
  refine ⟨v, hCarries, fun j => ⟨(hV j).1, (hV j).2.1⟩, ?_⟩
  intro odd a X hX u
  let R := radiusScale c * η * m
  let U := fun j : Fin D.n × Bool => v (j.1,j.2,odd)
  let T := SpatialInput.translate x X
  let σ := vacancyScalarSpin (count odd)
  have hNorm : ‖u‖^2 = ∑ j, ‖a j‖^2 := by
    change ‖∑ j, a j • U j‖^2 = _
    rw [weighted_norm_sum_sq U a]
    · have hU (j : Fin D.n × Bool) : ‖U j‖ = 1 := by
        have h := hCarries.1 (j.1,j.2,odd) (j.1,j.2,odd)
        rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at h
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        rw [one_pow]
        change ‖v (j.1,j.2,odd)‖^2 = 1
        apply Complex.ofReal_injective
        push_cast
        exact h
      simp_rw [hU, one_pow, mul_one]
    · intro j k hne
      have hh : (j.1,j.2,odd) ≠ (k.1,k.2,odd) := by
        intro h
        exact hne (Prod.ext (congrArg (fun z : D.Index => z.1) h) (congrArg (fun z : D.Index => z.2.1) h))
      exact (hCarries.1 _ _).trans (ite_eq_right hh)
  have hCard : (Fintype.card (Fin D.n × Bool) : ℝ) ≤ 686*m^6 := by
    have hD := angular_dimension_le D hμ ht
    simp [Fintype.card_prod]
    linarith
  have hEach (j : Fin D.n × Bool) :
      (∫ p in exterior R, ‖positionRead x σ (T (U j)) p‖^2) ≤ K*m^(-(N+6)) :=
    (hV (j.1,j.2,odd)).2.2 X hX
  have hSum : (∑ j, ∫ p in exterior R, ‖positionRead x σ (T (U j)) p‖^2) ≤
      (686*K)*m^(-N) := calc
    _ ≤ ∑ _j : Fin D.n × Bool, K*m^(-(N+6)) :=
      Finset.sum_le_sum fun j _ => hEach j
    _ = (Fintype.card (Fin D.n × Bool) : ℝ)*(K*m^(-(N+6))) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (686*m^6)*(K*m^(-(N+6))) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast m 6, mul_mul_mul_comm, ← Real.rpow_add hm]
      congr 2
      push_cast
      ring
  have hT : T u = ∑ j, a j • T (U j) := by simp [u, map_sum, map_smul]; rfl
  change (∫ p in exterior R, ‖positionRead x σ (T u) p‖^2) ≤ _
  rw [hT, mul_comm ((686*K)*m^(-N))]
  refine (exterior_sum_le x σ (T ∘ U) a R).trans ?_
  rw [← hNorm]
  exact mul_le_mul_of_nonneg_left hSum (sq_nonneg _)

end QG.Scalar.Microscopic.StoredAngularFourierList
