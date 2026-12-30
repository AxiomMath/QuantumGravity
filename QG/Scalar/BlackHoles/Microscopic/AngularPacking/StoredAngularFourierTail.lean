import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularFourierMoment
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularHaarJets

/-! Rapid exterior mass of the original stored partner on its exact Fock sector. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Scalar.Binding
open QG.ScalarModel.BH hiding count
open scoped Classical ContDiff Topology

namespace QG.Scalar.Microscopic.StoredAngularFourierTail

open StoredAngularFourierMoment
open StoredAngularUniformOpening (width width_and_degree_rate)
open StoredAngularUniformCut (fixedWeights_smooth)
open StoredAngularEnvelopeJets (envelope)
open StoredAngularHaarJets (haar_wave_derivative_integral_bound)
open StoredAngularProfiles (wave wave_smooth wave_compact)
open StoredPartnerColumns (count)
open StoredPolygonCoordinates (length_pos)
open private width_pos from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularUniformOpening
open private opening_price_pos opening_constant_pos from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularOpeningNormalization

private def loss (odd : Bool) : ℕ := 2*(3*count odd-2+8)+3*count odd

/-- Convert a radius in Planck lengths to the coordinates of the canonical
inverse Fourier transform, where its phase has the factor 2π. -/
def radiusScale (c : Constants) : ℝ := c.length / (2*Real.pi)

private theorem radiusScale_pos (c : Constants) : 0 < radiusScale c :=
  div_pos (length_pos c) (mul_pos (by norm_num) Real.pi_pos)

private theorem mass_one_le {s : IdleLaw.Setting} {m : ℝ} (ht : threshold s ≤ m) : 1 ≤ m := by
  have hr : 1 ≤ r s.1 := by unfold r; exact one_le_pow₀ (by norm_num)
  exact (Real.one_le_rpow hr (by norm_num : (0 : ℝ) ≤ 9/10)).trans ht

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : IdleLaw.Setting} {μ : Measure Mat3} {m τ C : ℝ}

private theorem rate_ratio_pow {m a b τ : ℝ} (hm : 0 < m) (q : ℕ) :
    (a*m^(1-τ))^(2*q)/(b*m)^(2*q) = (a/b)^(2*q)*m^(-τ*((2*q : ℕ) : ℝ)) := by
  rw [← div_pow, mul_div_mul_comm, mul_pow]
  congr 1
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hm, ← Real.rpow_mul_natCast hm.le]
  congr 2
  ring

/-- A joint exterior estimate on all original physical legs. The loss is
66 in the six-scalar sector and 75 in the seven-scalar sector, independent
of the derivative order. The constant is uniform over the opening, frame,
mass, column and allowed narrowness at fixed c, C, η and q. -/
theorem haar_wave_exterior_bound (c : Constants) (odd : Bool) (C η : ℝ)
    (hη : 0 < η) (q : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
      {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} {m τ : ℝ}
      {μ : Measure Mat3} (P : QG.Canonical.BH.IdleLaw.Opening B s) (D : PartnerFrame.Data s μ),
      uniformFrames μ → ∀ (hp : 7*P.ports.C < C) (hd : P.d.C < C) (hm : 0 < m),
      threshold s ≤ m → 0 ≤ τ → τ ≤ 7/36 → ∀ j : Fin D.n × Bool,
      (∫ p in exterior (radiusScale c * η * m),
        ‖positionWave (wave D (envelope (τ := τ) P hp hd hm odd).envelope j) p‖^2) ≤
          K * m^((loss odd : ℝ) - τ*((2*q : ℕ) : ℝ)) := by
  obtain ⟨M, hM, hwave⟩ := haar_wave_derivative_integral_bound c odd C q
  let a := 450*C+4/C
  let b := radiusScale c * η
  have hb : 0 < b := mul_pos (radiusScale_pos c) hη
  let K := (3*count odd : ℝ)*M*(a/b)^(2*q)
  refine ⟨K, ?_, ?_⟩
  · unfold K
    exact mul_nonneg (mul_nonneg (by positivity) hM) (by rw [pow_mul]; positivity)
  intro x w f J F B s m τ μ P D hμ hp hd hm ht hτ₀ hτ j
  let W := wave D (envelope (τ := τ) P hp hd hm odd).envelope j
  have hs : ContDiff ℝ ∞ W := wave_smooth D _ (fixedWeights_smooth odd) j
  have hc : HasCompactSupport W := wave_compact D _ j
  have hr := mul_pos hb hm
  have hJet := jet_controls_exterior hs hc hr q
  have hRate := width_and_degree_rate P hp ht hτ odd
  have hRate₀ : 0 ≤ (width odd P.d.partner m τ C)⁻¹ + (Jp s : ℝ)/P.d.partner := by
    have he := opening_price_pos P
    exact add_nonneg (inv_nonneg.mpr (width_pos he hm (opening_constant_pos P hp) odd).le)
      (div_nonneg (Nat.cast_nonneg _) he.le)
  have hJ := hwave P D hμ hp hd hm ht hτ₀ hτ j
  have hBound : (∫ k, ‖iteratedFDeriv ℝ q W k‖^2) ≤ M*m^(loss odd)*(a*m^(1-τ))^(2*q) :=
    hJ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRate₀ hRate _) (by positivity))
  have hTail := hJet.trans (mul_le_mul_of_nonneg_left hBound (by positivity : 0 ≤ (3*count odd : ℝ)))
  have hDiv : (∫ p in exterior (b*m), ‖positionWave W p‖^2) ≤
      (3*count odd : ℝ)*(M*m^(loss odd)*(a*m^(1-τ))^(2*q))/(b*m)^(2*q) := by
    apply (le_div_iff₀ (pow_pos hr (2*q))).mpr
    rw [mul_comm]
    exact hTail
  refine hDiv.trans_eq ?_
  calc
    (3*count odd : ℝ)*(M*m^(loss odd)*(a*m^(1-τ))^(2*q))/(b*m)^(2*q) =
        ((3*count odd : ℝ)*M*m^(loss odd))*((a*m^(1-τ))^(2*q)/(b*m)^(2*q)) := by ring
    _ = K * m^((loss odd : ℝ) - τ*((2*q : ℕ) : ℝ)) := by
      rw [rate_ratio_pow hm, ← Real.rpow_natCast m (loss odd), Real.rpow_sub hm, neg_mul, Real.rpow_neg hm.le]
      unfold K
      ring

/-- For every fixed positive narrowness, the exact stored column has
rapid squared exterior mass beyond any fixed positive fraction of the mass. -/
theorem haar_wave_exterior_rapid (c : Constants) (odd : Bool) (C η τ N : ℝ)
    (hη : 0 < η) (hτ : 0 < τ) (hτ' : τ ≤ 7/36) :
    ∃ K ≥ (0 : ℝ), ∀ {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
      {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} {m : ℝ}
      {μ : Measure Mat3} (P : QG.Canonical.BH.IdleLaw.Opening B s) (D : PartnerFrame.Data s μ),
      uniformFrames μ → ∀ (hp : 7*P.ports.C < C) (hd : P.d.C < C) (hm : 0 < m),
      threshold s ≤ m → ∀ j : Fin D.n × Bool,
      (∫ p in exterior (radiusScale c * η * m),
        ‖positionWave (wave D (envelope (τ := τ) P hp hd hm odd).envelope j) p‖^2) ≤
          K * m^(-N) := by
  obtain ⟨q, hq⟩ := exists_nat_ge (((loss odd : ℝ)+N)/(2*τ))
  have hOrder := (div_le_iff₀ (mul_pos (by norm_num) hτ)).mp hq
  obtain ⟨K, hK, hTail⟩ := haar_wave_exterior_bound c odd C η hη q
  refine ⟨K, hK, ?_⟩
  intro x w f J F B s m μ P D hμ hp hd hm ht j
  refine (hTail P D hμ hp hd hm ht hτ.le hτ' j).trans ?_
  apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (mass_one_le ht) _) hK
  push_cast
  nlinarith only [hOrder]

/-- The rapid tail is realized by the same installed angular family,
with its complete Haar frame and both scalar and reflection characters.
The positive radius is expressed in Planck lengths. -/
theorem install_exterior_rapid (c : Constants) (C η τ N : ℝ)
    (hη : 0 < η) (hτ : 0 < τ) (hτ' : τ ≤ 7/36) :
    ∃ K ≥ (0 : ℝ), ∀ {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
      {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} {m : ℝ}
      {μ : Measure Mat3} (P : QG.Canonical.BH.IdleLaw.Opening B s) (D : PartnerFrame.Data s μ),
      uniformFrames μ → ∀ (hp : 7*P.ports.C < C) (hd : P.d.C < C) (hm : 0 < m),
      threshold s ≤ m → ∃ v : D.Index → x.H.E,
        PartnerFrame.Carries D x v ∧ ∀ j,
          BodyPlacement.Partner x s P.d.partner m τ C (v j) ∧
          x.F.wave (count j.2.2) (v j) =ᵐ[volume]
            vacancyScalarSector (wave D (envelope (τ := τ) P hp hd hm j.2.2).envelope (j.1,j.2.1)) ∧
          (∫ p in exterior (radiusScale c * η * m),
            ‖positionRead x (vacancyScalarSpin (count j.2.2)) (v j) p‖^2) ≤ K*m^(-N) := by
  choose K hK hTail using fun odd => haar_wave_exterior_rapid c odd C η τ N hη hτ hτ'
  refine ⟨max (K false) (K true), (hK false).trans (le_max_left _ _), ?_⟩
  intro x w f J F B s m μ P D hμ hp hd hm ht
  let U := fun odd => (envelope (τ := τ) P hp hd hm odd).envelope
  obtain ⟨v, hCarries, hV⟩ := StoredAngularFock.install x D U fixedWeights_smooth hμ
  refine ⟨v, hCarries, fun j => ⟨(hV j).1, (hV j).2, ?_⟩⟩
  let W := wave D (U j.2.2) (j.1,j.2.1)
  have hRead := positionRead_ae x (vacancyScalarSpin (count j.2.2)) (v j)
    (wave_smooth D (U j.2.2) (fixedWeights_smooth j.2.2) (j.1,j.2.1))
    (wave_compact D (U j.2.2) (j.1,j.2.1))
    ((hV j).2.mono fun k hk => by
      change x.F.wave _ (v j) k _ = W k
      rw [hk]
      simp [vacancyScalarSector, W])
  rw [setIntegral_congr_ae (exterior_measurable _) (hRead.mono fun p h _ => by rw [h])]
  refine (hTail j.2.2 P D hμ hp hd hm ht (j.1,j.2.1)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hm.le _)
  cases j.2.2
  · exact le_max_left _ _
  · exact le_max_right _ _

end QG.Scalar.Microscopic.StoredAngularFourierTail
