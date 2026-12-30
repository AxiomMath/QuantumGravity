import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyFactorTails

/-! Uniform estimates for the exact stored family and for the polynomial cost of joining. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical ContDiff

namespace QG.Scalar.Microscopic.PhysicalHighBodyRates

open StoredPartnerColumns (count)
open StoredAngularEnvelopeJets (envelope)
open StoredAngularProfiles (wave profile)
open QG.Scalar.Binding (vacancyScalarSector)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test)
open PhysicalMaskedFillingCutGraph (length_pos)
open PhysicalHighBodyFactorTails (stored_position_test)
open private common_displacement_small from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellInterior

variable {c : Constants} (x : Realized c)

theorem dyad_one_le (s : IdleLaw.Setting) : 1 ≤ r s.1 := by
  unfold r
  exact one_le_pow₀ (by norm_num)

theorem mass_rate_to_dyad {s : IdleLaw.Setting} {m N : ℝ} (hN : 0 ≤ N)
    (ht : threshold s ≤ m) : m^(-2*N:ℝ) ≤ (r s.1)^(-N) := by
  have hr := dyad_one_le s
  have hr' := zero_lt_one.trans_le hr
  refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr' _) ht
    (by linarith : -2*N ≤ 0)).trans ?_
  rw [← Real.rpow_mul hr'.le]
  exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)

/-- For every requested decay order, test the same already installed angular column. -/
theorem eventually_stored_test {C η τ N : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (hτ' : τ ≤ 7/36) :
    ∀ᶠ m : ℝ in atTop, ∀ {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
      {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} {μ : Measure Mat3}
      (P : QG.Canonical.BH.IdleLaw.Opening B s) (D : PartnerFrame.Data s μ),
      ∀ (_hμ : uniformFrames μ) (hp : 7*P.ports.C < C) (hd : P.d.C < C) (hm : 0 < m),
      threshold s ≤ m → ∀ (j : D.Index) (v : x.H.E),
      x.F.wave (count j.2.2) v =ᵐ[volume]
        vacancyScalarSector (wave D (envelope (τ := τ) P hp hd hm j.2.2).envelope (j.1,j.2.1)) →
      ∀ X : Space3, ‖X‖ ≤ (r s.1)^(1/4:ℝ) →
      ‖test x (length_pos x) (η*m) (count j.2.2) (restore x 0 X v)‖ ≤ m^(-N) := by
  choose K _hK hTail using fun odd =>
    StoredAngularFourierTail.haar_wave_exterior_rapid c odd C (η/2) τ (2*N+1) (half_pos hη) hτ hτ'
  filter_upwards [common_displacement_small η hη,
    eventually_ge_atTop (max (K false) (K true))] with m hShift hmK
  intro w f J F B s μ P D hμ hp hd hm ht j v hv X hX
  let E := fun odd => (envelope (τ := τ) P hp hd hm odd).envelope
  let G := profile D (E j.2.2) (StoredAngularUniformCut.fixedWeights_smooth j.2.2) hμ (j.1,j.2.1)
  have hK' : K j.2.2 ≤ m := by
    cases j.2.2
    · exact (le_max_left _ _).trans hmK
    · exact (le_max_right _ _).trans hmK
  refine stored_position_test x G hv X (R₀ := (η/2)*m) (by positivity) ?_ ?_
  · linarith [hX.trans (hShift s ht)]
  · have ht' := hTail j.2.2 P D hμ hp hd hm ht (j.1,j.2.1)
    rw [mul_assoc] at ht'
    refine ht'.trans ?_
    calc
      _ ≤ m * m^(-(2*N+1)) := mul_le_mul_of_nonneg_right hK' (by positivity)
      _ = (m^(-N))^2 := by
        nth_rw 1 [← Real.rpow_one m]
        rw [← Real.rpow_add hm, ← Real.rpow_natCast, ← Real.rpow_mul hm.le]
        norm_num
        congr 1
        ring

/-- Two signs give four copies of the original finite Haar angular list. -/
theorem stored_card {s : IdleLaw.Setting} {μ : Measure Mat3} {m : ℝ}
    (D : PartnerFrame.Data s μ) (hμ : uniformFrames μ) (ht : threshold s ≤ m) :
    (Fintype.card D.Index : ℝ) ≤ 1372*m^6 := by
  have hD := StoredAngularFourierList.angular_dimension_le D hμ ht
  change (Fintype.card (Fin D.n × (Bool × Bool)) : ℝ) ≤ _
  simp [Fintype.card_prod]
  linarith

/-- The two total degrees cost the displayed polynomial before the target dyad decay. -/
theorem eventually_join_budget {count M N : ℝ} (hCount : 0 ≤ count) (hM : 0 < M)
    (l : ℕ) :
    ∀ᶠ m : ℝ in atTop, ∀ s : IdleLaw.Setting, m ≤ M*r s.1 →
      ∀ (n card : ℕ), (n : ℝ) ≤ count*m^2 → (card : ℝ) ≤ 1372*m^6 →
      (1+(n+15:ℕ):ℝ)^l *
        ((card:ℝ) * (3 * (1+(n+15:ℕ):ℝ)^15 *
          (r s.1)^(-(N+((2*(l+15)+6:ℕ):ℝ)+1)))) ≤ (r s.1)^(-N)/2 := by
  let p : ℕ := 2*(l+15)+6
  let Q := (count+16)*M^2
  let L := 1372*M^6
  let T := 3*L*Q^(l+15)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  filter_upwards [eventually_ge_atTop (max 1 (M*(2*T)))] with m hm
  intro s hTop n card hn hc
  let R := r s.1
  have hR : 0 < R := zero_lt_one.trans_le (dyad_one_le s)
  have hm₁ := (le_max_left _ _).trans hm
  have hm₀ := zero_lt_one.trans_le hm₁
  have hA : (1+(n+15:ℕ):ℝ) ≤ Q*R^2 := calc
    _ ≤ (count+16)*m^2 := by
      push_cast
      nlinarith only [hn, one_le_pow₀ hm₁ (n := 2)]
    _ ≤ (count+16)*(M*R)^2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm₀.le hTop _) (by positivity)
    _ = _ := by dsimp [Q]; ring
  have hC : (card:ℝ) ≤ L*R^6 := hc.trans <| calc
    _ ≤ 1372*(M*R)^6 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm₀.le hTop _) (by norm_num)
    _ = _ := by dsimp [L]; ring
  have hT : T ≤ R / 2 := by
    have h := (le_max_right _ _).trans hm |>.trans hTop
    have := (mul_le_mul_iff_right₀ hM).mp h
    linarith
  change _ * (_ * (_ * _ * R^(-(N+(p:ℝ)+1)))) ≤ R^(-N)/2
  calc
    _ ≤ (Q*R^2)^l * ((L*R^6) * (3 * (Q*R^2)^15 * R^(-(N+(p:ℝ)+1)))) := by gcongr
    _ = T * (R^(p:ℕ) * R^(-(N+(p:ℝ)+1))) := by
      dsimp only [T, p]
      rw [pow_add, pow_add, pow_mul, mul_pow, mul_pow]
      ring
    _ = T * R^(-N-1:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hR]
      congr 2
      ring
    _ ≤ (R/2) * R^(-N-1:ℝ) := mul_le_mul_of_nonneg_right hT (by positivity)
    _ = _ := by
      rw [div_mul_eq_mul_div]
      nth_rw 1 [← Real.rpow_one R]
      rw [← Real.rpow_add hR]
      congr 2
      ring

/-- Pass from one uniform large-mass event to every level above the
original fixed-fraction dyad floor. -/
theorem eventually_mass_at_dyad_levels {A : ℝ → Prop} (hA : ∀ᶠ m in atTop, A m)
    {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ j : ℕ in atTop, ∀ m : ℝ, σ*r j ≤ m → A m := by
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hA
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [(hr.const_mul_atTop hσ).eventually_ge_atTop m₀] with j hj m hm
  exact hm₀ m (hj.trans hm)

/-- Put a uniform mass event into the live-level window of `Link.bodyInterior`. -/
theorem eventually_live_mass_levels {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    {B : QG.Canonical.BH.System w f J F} {A : IdleLaw.Setting → ℝ → Prop}
    (hA : ∀ᶠ m : ℝ in atTop, ∀ s : IdleLaw.Setting,
      0 < m → threshold s ≤ m → m ≤ (21/5 : ℝ)*r s.1 → A s m)
    {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ j : ℕ in atTop, ∀ s : QG.Canonical.BH.IdleLaw.Live B, s.val.1 = j →
      ∀ k : ℕ, σ*r j ≤ mass s.val k → threshold s.val < mass s.val k →
        mass s.val k ≤ 2*s.val.2.1 → A s.val (mass s.val k) := by
  filter_upwards [eventually_mass_at_dyad_levels hA hσ] with j hj s hs k hk ht hTop
  have hr : 0 < r j := by unfold r; positivity
  have hm := (mul_pos hσ hr).trans_le hk
  have hLive := s.property.2.1.2
  have hMass : mass s.val k ≤ (21/5 : ℝ)*r s.val.1 := by linarith only [hTop, hLive]
  exact hj _ hk s.val hm ht.le hMass

end QG.Scalar.Microscopic.PhysicalHighBodyRates
