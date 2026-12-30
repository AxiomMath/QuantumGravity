import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingLocalizedHalf
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
import QG.Boson.Coordinates
import QG.Boson.Cone
import QG.Boson.Coherent
import QG.Boson.LegActions

/-! Realize the localized scalar-plus-TT modes in the original one-particle
Fock sector, with the physical radian momentum convention. -/

noncomputable section

open Filter FourierTransform MeasureTheory QG.ScalarModel
open scoped ComplexConjugate FourierTransform InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingOneParticle

open PressureFillingSemiclassical (Spatial)
open PressureFillingWeylHilbert (ComponentSpace)
open PressureFillingWeylFlight (scalarFlight scalarFlight_read flightPhase flightPhase_angular)
open private memLp_dilation_arg from QG.Boson.LegActions
open private wave_bounded from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight
open QG.Recognition (wave sqRep sqCoe)
open QG.Boson (dilate_valid dilate_pair dilate_inverse exponential_valid exponential_inner
  screen_add screen_smul screen_zero)
open QG.ScalarModel.BH (frequency)

private abbrev F := Lp.fourierTransformₗᵢ Space3 ℂ

/-- Cycle-frequency Fourier coordinates of the spatial Hilbert sum. -/
def momentumAmp (u : ComponentSpace Component) : Amp := fun p i => (F (u i) : Spatial) p

private theorem momentumAmp_add (u v : ComponentSpace Component) :
    momentumAmp (u + v) =ᵐ[volume] momentumAmp u + momentumAmp v := by
  have h (i : Component) := Lp.coeFn_add (F (u i)) (F (v i))
  filter_upwards [ae_all_iff.mpr h] with p hp
  funext i
  change (F (u i + v i) : Spatial) p = _
  rw [map_add]
  exact hp i

private theorem momentumAmp_smul (z : ℂ) (u : ComponentSpace Component) :
    momentumAmp (z • u) =ᵐ[volume] z • momentumAmp u := by
  have h (i : Component) := Lp.coeFn_smul z (F (u i))
  filter_upwards [ae_all_iff.mpr h] with p hp
  funext i
  change (F (z • u i) : Spatial) p = _
  rw [map_smul]
  exact hp i

/-- The subspace satisfying the physical scalar-plus-TT screen in
momentum coordinates. -/
def screened : Submodule ℂ (ComponentSpace Component) where
  carrier := {u | ∀ᵐ k ∂volume, Screen k (momentumAmp u k)}
  zero_mem' := by
    have h (i : Component) : (F ((0 : ComponentSpace Component) i) : Spatial) =ᵐ[volume]
        (0 : Space3 → ℂ) := by simpa using (Lp.coeFn_zero ℂ 2 (volume : Measure Space3))
    filter_upwards [ae_all_iff.mpr h] with k hk
    rw [show momentumAmp 0 k = 0 from funext hk]
    exact screen_zero k
  add_mem' {u v} hu hv := by
    filter_upwards [hu, hv, momentumAmp_add u v] with p h₁ h₂ h₃
    rw [h₃]
    exact screen_add h₁ h₂
  smul_mem' z {u} hu := by
    filter_upwards [hu, momentumAmp_smul z u] with p h₁ h₂
    rw [h₂]
    exact screen_smul _ h₁

theorem screen_scaled_iff {a : ℝ} (ha : a ≠ 0) (p : Space3) (v : Fibre) :
    Screen (a • p) v ↔ Screen p v := by
  unfold Screen
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum,
    mul_eq_zero, Complex.ofReal_ne_zero.mpr ha, false_or]

/-- Every vector with the retained screen has an admissible one-particle
amplitude. -/
theorem momentumAmp_valid (u : screened) : Amplitude (momentumAmp u) :=
  ⟨fun i => Lp.memLp (F ((u : ComponentSpace Component) i)), u.property⟩

theorem momentumAmp_pair (u v : ComponentSpace Component) :
    pairAmp (momentumAmp u) (momentumAmp v) = ⟪u,v⟫_ℂ := by
  rw [pairAmp, integral_finsetSum, PiLp.inner_apply]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [← F.inner_map_map (u i) (v i), L2.inner_def]
      simp only [momentumAmp, RCLike.inner_apply']
  · exact fun i _ => (Lp.memLp (F (u i))).star.integrable_mul (Lp.memLp (F (v i)))

/-- A chart of physical length `a` uses `a k/(2π)` in cycle coordinates.
Its Fourier density is normalized in physical Lebesgue measure. For a
dimensionless body scale `A`, the physical chart length is `A*c.length`. -/
def physicalAmp (a : ℝ) (u : ComponentSpace Component) : Amp :=
  dilate (a / (2 * Real.pi)) (momentumAmp u)

theorem physicalAmp_valid {a : ℝ} (ha : 0 < a) (u : screened) :
    Amplitude (physicalAmp a u) := dilate_valid (by positivity) (momentumAmp_valid u)

theorem physicalAmp_pair {a : ℝ} (ha : 0 < a) (u v : ComponentSpace Component) :
    pairAmp (physicalAmp a u) (physicalAmp a v) = ⟪u,v⟫_ℂ := by
  rw [physicalAmp, physicalAmp, dilate_pair (by positivity), momentumAmp_pair]

private theorem physicalAmp_add {a : ℝ} (ha : 0 < a) (u v : ComponentSpace Component) :
    physicalAmp a (u + v) =ᵐ[volume] physicalAmp a u + physicalAmp a v := by
  have hL : a / (2 * Real.pi) ≠ 0 := by positivity
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL).ae
    (momentumAmp_add u v)] with k hk
  funext i
  simp only [physicalAmp, dilate, congrFun hk i, Pi.add_apply, mul_add]

private theorem physicalAmp_smul {a : ℝ} (ha : 0 < a) (z : ℂ) (u : ComponentSpace Component) :
    physicalAmp a (z • u) =ᵐ[volume] z • physicalAmp a u := by
  have hL : a / (2 * Real.pi) ≠ 0 := by positivity
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL).ae
    (momentumAmp_smul z u)] with k hk
  funext i
  simp only [physicalAmp, dilate, congrFun hk i, Pi.smul_apply, smul_eq_mul, mul_left_comm _ z]

/-- Exact one-particle annular support after conversion from the scaled
Weyl momentum to the canonical physical frequency. -/
theorem physicalAmp_frequency_support {c : Constants} {a K α β : ℝ}
    (ha : 0 < a) (hK : 0 < K) (hl : 0 < c.length)
    {u : ComponentSpace Component}
    (h : ∀ᵐ p ∂volume, let k := (K / (2 * Real.pi))⁻¹ • p
      (¬ (α < ‖k‖ ∧ ‖k‖ < β) → momentumAmp u p = 0)) :
    ∀ᵐ k ∂volume, ¬ (c.length * (α * K / a) < frequency c k ∧
      frequency c k < c.length * (β * K / a)) → physicalAmp a u k = 0 := by
  have hL : a / (2 * Real.pi) ≠ 0 := by positivity
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL).ae h] with k hk
  have he : (K / (2 * Real.pi))⁻¹ • ((a / (2 * Real.pi)) • k) = (a / K) • k := by
    rw [smul_smul]
    congr 1
    field_simp [hK.ne', Real.pi_ne_zero]
  change (¬ (α < ‖(K / (2 * Real.pi))⁻¹ • ((a / (2 * Real.pi)) • k)‖ ∧
    ‖(K / (2 * Real.pi))⁻¹ • ((a / (2 * Real.pi)) • k)‖ < β) → _) at hk
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity)] at hk
  intro hn
  have hbad : ¬ (α < a / K * ‖k‖ ∧ a / K * ‖k‖ < β) := by
    intro hs
    apply hn
    unfold frequency
    constructor
    · apply mul_lt_mul_of_pos_left _ hl
      exact (div_lt_iff₀ ha).mpr (by
        have h' : α < a * ‖k‖ / K := by
          simpa only [div_mul_eq_mul_div] using hs.1
        simpa only [mul_comm a ‖k‖] using (lt_div_iff₀ hK).mp h')
    · apply mul_lt_mul_of_pos_left _ hl
      have h' : a * ‖k‖ / K < β := by
        simpa only [div_mul_eq_mul_div] using hs.2
      exact (lt_div_iff₀ ha).mpr (by
        simpa only [mul_comm a ‖k‖] using (div_lt_iff₀ hK).mp h')
  funext i
  simp only [physicalAmp, dilate, hk hbad, Pi.zero_apply, mul_zero]

variable {c : Constants} (x : Realized c)

private def sectors : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

private theorem lift_exists {a : ℝ} (ha : 0 < a) (u : screened) :
    ∃ v : x.H.E, x.F.wave 1 v =ᵐ[volume] exponentialSector (physicalAmp a u) 1 ∧
      ∀ n, n ≠ 1 → x.F.wave n v =ᵐ[volume] 0 :=
  vacancyFock_singleSector x.F (exponential_valid (physicalAmp_valid ha u) 1)

private def lift {a : ℝ} (ha : 0 < a) (u : screened) : x.H.E :=
  (lift_exists x ha u).choose

private theorem lift_wave {a : ℝ} (ha : 0 < a) (u : screened) :
    x.F.wave 1 (lift x ha u) =ᵐ[volume] exponentialSector (physicalAmp a u) 1 :=
  (lift_exists x ha u).choose_spec.1

private theorem lift_other {a : ℝ} (ha : 0 < a) (u : screened) {n : ℕ} (hn : n ≠ 1) :
    x.F.wave n (lift x ha u) =ᵐ[volume] 0 :=
  (lift_exists x ha u).choose_spec.2 n hn

private theorem oneMomentum_preserving :
    MeasurePreserving (fun k : Shell 1 => k 0) volume volume := by
  rw [volume_pi]
  exact measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure Space3))

private theorem lift_add {a : ℝ} (ha : 0 < a) (u v : screened) :
    lift x ha (u + v) = lift x ha u + lift x ha v := by
  apply (sectors x).ext
  intro n
  by_cases hn : n = 1
  · subst n
    filter_upwards [lift_wave x ha (u + v), lift_wave x ha u, lift_wave x ha v,
      (sectors x).wave_add 1 (lift x ha u) (lift x ha v),
      oneMomentum_preserving.quasiMeasurePreserving.ae (physicalAmp_add ha u v)] with k h₁ h₂ h₃ h₄ h₅
    change x.F.wave 1 (lift x ha (u + v)) k = x.F.wave 1 (lift x ha u + lift x ha v) k
    change x.F.wave 1 (lift x ha u + lift x ha v) k =
      x.F.wave 1 (lift x ha u) k + x.F.wave 1 (lift x ha v) k at h₄
    rw [h₁, h₄]
    funext i
    simp only [Pi.add_apply, h₂, h₃, exponentialSector, Fin.prod_univ_one]
    rw [show (↑(u + v) : ComponentSpace Component) = ↑u + ↑v from rfl, congrFun h₅ (i 0)]
    simp
  · filter_upwards [lift_other x ha (u + v) hn, lift_other x ha u hn, lift_other x ha v hn,
      (sectors x).wave_add n (lift x ha u) (lift x ha v)] with k h₁ h₂ h₃ h₄
    change x.F.wave n (lift x ha (u + v)) k = x.F.wave n (lift x ha u + lift x ha v) k
    change x.F.wave n (lift x ha u + lift x ha v) k =
      x.F.wave n (lift x ha u) k + x.F.wave n (lift x ha v) k at h₄
    simp [h₁, h₄, h₂, h₃]

private theorem lift_smul {a : ℝ} (ha : 0 < a) (z : ℂ) (u : screened) :
    lift x ha (z • u) = z • lift x ha u := by
  apply (sectors x).ext
  intro n
  by_cases hn : n = 1
  · subst n
    filter_upwards [lift_wave x ha (z • u), lift_wave x ha u,
      (sectors x).wave_smul 1 z (lift x ha u),
      oneMomentum_preserving.quasiMeasurePreserving.ae (physicalAmp_smul ha z u)] with k h₁ h₂ h₃ h₄
    change x.F.wave 1 (lift x ha (z • u)) k = x.F.wave 1 (z • lift x ha u) k
    change x.F.wave 1 (z • lift x ha u) k = z • x.F.wave 1 (lift x ha u) k at h₃
    rw [h₁, h₃]
    funext i
    simp only [Pi.smul_apply, h₂, exponentialSector, Fin.prod_univ_one, smul_eq_mul]
    rw [show (↑(z • u) : ComponentSpace Component) = z • (↑u : ComponentSpace Component) from rfl,
      congrFun h₄ (i 0)]
    simp
  · filter_upwards [lift_other x ha (z • u) hn, lift_other x ha u hn,
      (sectors x).wave_smul n z (lift x ha u)] with k h₁ h₂ h₃
    change x.F.wave n (lift x ha (z • u)) k = x.F.wave n (z • lift x ha u) k
    change x.F.wave n (z • lift x ha u) k = z • x.F.wave n (lift x ha u) k at h₃
    simp [h₁, h₃, h₂]

private theorem lift_pair {a : ℝ} (ha : 0 < a) (u v : screened) :
    ⟪lift x ha u, lift x ha v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [vacancyFock_pairing x.F (lift_wave x ha u) (lift_wave x ha v)
    (fun _ hn => lift_other x ha v hn), exponential_inner, Submodule.coe_inner]
  simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] using
    physicalAmp_pair ha (u : ComponentSpace Component) (v : ComponentSpace Component)

/-- The dimension and every coherent norm are preserved in the original
scalar-plus-TT one-particle Fock sector. The scale is the body-chart
dilation in the physical frequency variable. -/
def embed {a : ℝ} (ha : 0 < a) : screened →ₗᵢ[ℂ] x.H.E where
  toFun := lift x ha
  map_add' := lift_add x ha
  map_smul' := lift_smul x ha
  norm_map' u := by
    have hp := congrArg Complex.re (lift_pair x ha u u)
    rw [Submodule.coe_inner] at hp
    simp only [← RCLike.re_to_complex, inner_self_eq_norm_sq] at hp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hp

theorem embed_wave {a : ℝ} (ha : 0 < a) (u : screened) :
    x.F.wave 1 (embed x ha u) =ᵐ[volume] fun k i => physicalAmp a u (k 0) (i 0) := by
  refine (lift_wave x ha u).mono fun k hk => ?_
  funext i
  change x.F.wave 1 (lift x ha u) k i = _
  rw [hk, exponentialSector, Fin.prod_univ_one]
  simp

theorem embed_other {a : ℝ} (ha : 0 < a) (u : screened) {n : ℕ} (hn : n ≠ 1) :
    x.F.wave n (embed x ha u) =ᵐ[volume] 0 := lift_other x ha u hn

/-- The spatial flight of the screened Hilbert sum acts componentwise. -/
def screenedFlight (t : ℝ) (u : screened) : screened := by
  let v := WithLp.toLp 2 (fun i : Component => scalarFlight t ((u : ComponentSpace Component) i))
  have h (i : Component) := scalarFlight_read t ((u : ComponentSpace Component) i)
  refine ⟨v, ?_⟩
  filter_upwards [u.property, ae_all_iff.mpr h] with p hp hRead
  have he : momentumAmp v p = flightPhase t p • momentumAmp u p := funext hRead
  rw [he]
  exact screen_smul _ hp

theorem screenedFlight_apply (t : ℝ) (u : screened) (i : Component) :
    (screenedFlight t u : ComponentSpace Component) i = scalarFlight t ((u : ComponentSpace Component) i) :=
  rfl

/-- Body-coordinate time `t` corresponds to physical free time `a*t`. -/
theorem physicalAmp_flight {a : ℝ} (ha : 0 < a) (t : ℝ) (u : screened) :
    physicalAmp a (screenedFlight t u) =ᵐ[volume] freeFlight (a * t) (physicalAmp a u) := by
  let L := a / (2 * Real.pi)
  have hL : 0 < L := by dsimp [L]; positivity
  have h (i : Component) := scalarFlight_read t ((u : ComponentSpace Component) i)
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae
    (ae_all_iff.mpr h)] with k hk
  funext i
  have hm : t * (2 * Real.pi * ‖L • k‖) = a * t * ‖k‖ := by
    rw [norm_smul, Real.norm_of_nonneg hL.le]
    dsimp [L]
    field_simp [Real.pi_ne_zero]
  change (L ^ (3 / 2 : ℝ) : ℝ) * (𝓕 (scalarFlight t ((u : ComponentSpace Component) i)) : Spatial)
    (L • k) = _
  rw [hk i, flightPhase_angular]
  simp only [freeFlight, physicalAmp, dilate, momentumAmp, wave]
  change _ * (Complex.exp (Complex.I * ↑(-t * (2 * Real.pi * ‖L • k‖))) * _) = _
  rw [neg_mul, hm, Complex.ofReal_neg, mul_neg, neg_mul]
  change (↑(L ^ (3 / 2 : ℝ)) : ℂ) * (Complex.exp (-(Complex.I * ↑(a * t * ‖k‖))) *
    (F ((u : ComponentSpace Component) i) : Spatial) (L • k)) =
      Complex.exp (-(Complex.I * ↑(a * t * ‖k‖))) *
        ((↑(L ^ (3 / 2 : ℝ)) : ℂ) * (F ((u : ComponentSpace Component) i) : Spatial) (L • k))
  ac_rfl

private theorem one_time_character {h : ℝ} (hh : 0 < h) (t : ℝ) (k : Shell 1) :
    character h (-t, 0) (freeTotal h k) = Complex.exp (-Complex.I * (t * ‖k 0‖ : ℝ)) := by
  have he : (-t * (freeTotal h k).1 - ⟪(0 : Space3),(freeTotal h k).2⟫_ℝ) / h =
      -(t * ‖k 0‖) := by
    rw [inner_zero_left, sub_zero, QG.Boson.freeTotal_time, Fin.sum_univ_one]
    field_simp [hh.ne']
  rw [character]
  change Complex.exp (Complex.I * (((-t * (freeTotal h k).1 -
    ⟪(0 : Space3),(freeTotal h k).2⟫_ℝ) / h : ℝ) : ℂ)) = _
  rw [he, Complex.ofReal_neg, mul_neg, neg_mul]

/-- The componentwise half-wave is exactly the canonical free operation
on the installed one-particle vector. -/
theorem embed_flight {a : ℝ} (ha : 0 < a) (hh : 0 < c.hbar) (t : ℝ) (u : screened) :
    embed x ha (screenedFlight t u) = x.F.free (a * t) (embed x ha u) := by
  rw [← QG.Spectral.translations_time, QG.Spectral.translations_spectral]
  apply (sectors x).ext
  intro n
  have hFree := wave_bounded x (QG.Recognition.charBB c.hbar (-(a * t), 0)) n (embed x ha u)
  by_cases hn : n = 1
  · subst n
    filter_upwards [embed_wave x ha (screenedFlight t u), embed_wave x ha u, hFree,
      oneMomentum_preserving.quasiMeasurePreserving.ae (physicalAmp_flight ha t u)] with k h₁ h₂ h₃ h₄
    change x.F.wave 1 (embed x ha (screenedFlight t u)) k =
      x.F.wave 1 (x.F.charge.bounded (character c.hbar (-(a * t), 0)) (embed x ha u)) k
    rw [h₁, h₃, h₂, h₄, one_time_character hh]
    rfl
  · filter_upwards [embed_other x ha (screenedFlight t u) hn, embed_other x ha u hn, hFree]
      with k h₁ h₂ h₃
    change x.F.wave n (embed x ha (screenedFlight t u)) k =
      x.F.wave n (x.F.charge.bounded (character c.hbar (-(a * t), 0)) (embed x ha u)) k
    simp [h₁, h₂, h₃]

/-- A retained scalar-plus-TT space belongs to the screened spatial
carrier before any Fock or physical-scale dilation. -/
theorem retained_le_screened {b α β δ ε αGate βGate d K : ℝ} (hK : 0 < K)
    (hβ : 0 ≤ βGate) (hd : 0 < d)
    (W : PressureFillingWeylHilbert.FillingOperators b α β δ ε αGate βGate d K)
    (E : Submodule ℂ (ComponentSpace Component)) (D : E ≃L[ℂ] E)
    (hD : ∀ u, (D u : ComponentSpace Component) = (W.sandwich.adjoint.comp W.sandwich) u) :
    E ≤ screened := by
  intro u hu
  change ∀ᵐ p ∂volume, Screen p (momentumAmp u p)
  filter_upwards [PressureFillingRetainedSupport.retained_fourier_support hβ hd W E D hD ⟨u, hu⟩]
    with p hp
  have hp' : Screen ((K / (2 * Real.pi))⁻¹ • (p + (1 / 2 : ℝ) • (0 : Space3))) (momentumAmp u p) := hp.2
  rw [smul_zero, add_zero] at hp'
  exact (screen_scaled_iff (by positivity) p (momentumAmp u p)).mp hp'

/-- The canonical Fock support test for the installed spatial annular
modes, with the dimensionless body scale in its frequency bound. -/
theorem embed_band {a K α β : ℝ} (ha : 0 < a) (hK : 0 < K)
    (u : screened)
    (h : ∀ᵐ p ∂volume, let k := (K / (2 * Real.pi))⁻¹ • p
      (¬ (α < ‖k‖ ∧ ‖k‖ < β) → momentumAmp u p = 0)) :
    QG.Canonical.BodyPlacement.Supported x
      (embed x (mul_pos ha (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum))) u)
      (fun n k _ => n = 1 ∧ ∀ j, frequency c (k j) ∈ Set.Ioo (α * K / a) (β * K / a)) := by
  let L := a * c.length
  have hl : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hL : 0 < L := mul_pos ha hl
  change QG.Canonical.BodyPlacement.Supported x (embed x hL u) _
  intro n
  by_cases hn : n = 1
  · subst n
    filter_upwards [embed_wave x hL u,
      oneMomentum_preserving.quasiMeasurePreserving.ae
        (physicalAmp_frequency_support hL hK hl h)] with k h₁ h₂
    intro i hi
    rw [h₁] at hi
    have h₀ : c.length * (α * K / L) = α * K / a := by
      dsimp [L]
      field_simp [ha.ne', hl.ne']
    have h₁' : c.length * (β * K / L) = β * K / a := by
      dsimp [L]
      field_simp [ha.ne', hl.ne']
    refine ⟨rfl, ?_⟩
    intro j
    have hj : j = 0 := Subsingleton.elim ..
    subst j
    change α * K / a < frequency c (k 0) ∧ frequency c (k 0) < β * K / a
    suffices hs : c.length * (α * K / L) < frequency c (k 0) ∧
        frequency c (k 0) < c.length * (β * K / L) by simpa only [h₀, h₁'] using hs
    by_contra hs
    exact hi (congrFun (h₂ hs) (i 0))
  · filter_upwards [embed_other x hL u hn] with k hk
    intro i hi
    exact False.elim (hi (congrFun hk i))

private theorem oneShell_preserving :
    MeasurePreserving (fun k : Space3 => (fun _ : Fin 1 => k)) volume volume :=
  (oneMomentum_preserving.symm (MeasurableEquiv.piUnique (fun _ : Fin 1 => Space3)))

private def oneAmp (v : x.H.E) : Amp :=
  fun k i => x.F.wave 1 v (fun _ => k) (fun _ => i)

private theorem oneAmp_memLp (v : x.H.E) (i : Component) :
    MemLp (fun k => oneAmp x v k i) 2 volume :=
  ((x.F.valid 1 v).1 (fun _ => i)).comp_measurePreserving oneShell_preserving

private theorem oneAmp_embed {a : ℝ} (ha : 0 < a) (u : screened) :
    oneAmp x (embed x ha u) =ᵐ[volume] physicalAmp a u := by
  filter_upwards [oneShell_preserving.quasiMeasurePreserving.ae (embed_wave x ha u)] with k hk
  exact funext fun i => congrFun hk (fun _ => i)

/-- Read the one-particle component of the canonical state in the
position coordinates of the chart with physical length `a`. -/
def spatialRead (a : ℝ) (v : x.H.E) (i : Component) : Spatial :=
  F.symm (sqRep volume (fun k => dilate (a / (2 * Real.pi))⁻¹ (oneAmp x v) k i))

theorem spatialRead_embed {a : ℝ} (ha : 0 < a) (u : screened) (i : Component) :
    spatialRead x a (embed x ha u) i = (u : ComponentSpace Component) i := by
  let L := a / (2 * Real.pi)
  have hL : 0 < L := by dsimp [L]; positivity
  have hv : MemLp (fun k => dilate L⁻¹ (oneAmp x (embed x ha u)) k i) 2 volume :=
    (memLp_dilation_arg (oneAmp_memLp x (embed x ha u) i) (inv_ne_zero hL.ne')).const_smul
      ((L⁻¹ ^ (3 / 2 : ℝ) : ℝ) : ℂ)
  apply F.injective
  change F (F.symm (sqRep volume _)) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  filter_upwards [sqCoe hv, (Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
    (inv_ne_zero hL.ne')).ae (oneAmp_embed x ha u)] with k hk hAmp
  rw [hk]
  have he : dilate L⁻¹ (oneAmp x (embed x ha u)) k i =
      dilate L⁻¹ (dilate L (momentumAmp u)) k i := by
    simp only [dilate]
    exact congrArg (fun z : ℂ => (↑(L⁻¹ ^ (3 / 2 : ℝ)) : ℂ) * z) (congrFun hAmp i)
  rw [he]
  simpa only [inv_inv, momentumAmp] using
    congrFun (congrFun (dilate_inverse (inv_pos.mpr hL) (momentumAmp u)) k) i

/-- The actual free wait is read in the same spatial chart. -/
theorem spatialRead_free {a : ℝ} (ha : 0 < a) (hh : 0 < c.hbar)
    (t : ℝ) (u : screened) (i : Component) :
    spatialRead x a (x.F.free (a * t) (embed x ha u)) i =
      scalarFlight t ((u : ComponentSpace Component) i) := by
  rw [← embed_flight x ha hh, spatialRead_embed, screenedFlight_apply]

/-- The attained one-sided phase count, annular support and rapid
short-time spatial tail hold simultaneously in the original Fock space.
`A` is the dimensionless body size and the free wait is measured in units
of the physical chart length `A*c.length`. -/
theorem physical_localized_half_modes {b α β ξ : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hαβ : α < β) (hξ : 0 < ξ) (hh : 0 < c.hbar) :
    ∃ τ > 0, ∃ C : ℕ → ℝ, (∀ N, 0 ≤ C N) ∧ ∀ᶠ K : ℝ in atTop,
      ∃ (E : Submodule ℂ (ComponentSpace Component)) (_ : FiniteDimensional ℂ E),
        (1 - ξ) * (b ^ 3 * (β ^ 3 - α ^ 3) / (3 * Real.pi)) * K ^ 3 ≤
          (Module.finrank ℂ E : ℝ) ∧
        ∀ A > 0, ∃ I : E →ₗᵢ[ℂ] x.H.E,
          (∀ u, QG.Canonical.BodyPlacement.Supported x (I u)
            (fun n k _ => n = 1 ∧ ∀ j, frequency c (k j) ∈ Set.Ioo (α * K / A) (β * K / A))) ∧
          (∀ (N : ℕ) t, |t| ≤ τ → ∀ (u : E) (i : Component),
            ‖PressureFillingSemiclassical.exteriorProjection b
              (spatialRead x (A * c.length) (x.F.free ((A * c.length) * t) (I u)) i)‖ ≤
                C N * (K ^ N)⁻¹ * ‖I u‖) := by
  obtain ⟨r, a, a', δ, ε, d, _, hrb, _, _, _, _, _, hd, C, hC, hModes⟩ :=
    PressureFillingLocalizedHalf.localized_half_modes hb hα hαβ hξ
  refine ⟨(b - r) / 4, div_pos (sub_pos.mpr hrb) (by norm_num), C, hC, ?_⟩
  filter_upwards [hModes, eventually_ge_atTop (1 : ℝ)] with K hK hKlarge
  have hKpos := zero_lt_one.trans_le hKlarge
  obtain ⟨W⟩ := hK.1
  obtain ⟨E, hFin, hRank, D, hD, _, hSupport, hTail⟩ := hK.2 W
  have hSub := retained_le_screened hKpos (hα.trans hαβ).le hd W E D hD
  let J : E →ₗᵢ[ℂ] screened :=
    { toLinearMap := Submodule.inclusion hSub, norm_map' := fun _ => rfl }
  refine ⟨E, hFin, hRank, fun A hA => ?_⟩
  have hl : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  let I := (embed x (mul_pos hA hl)).comp J
  refine ⟨I, fun u => ?_, fun N t ht u i => ?_⟩
  · apply embed_band x hA hKpos (J u)
    exact (hSupport u).mono fun _ h => h.1
  · change ‖PressureFillingSemiclassical.exteriorProjection b
      (spatialRead x (A * c.length) (x.F.free ((A * c.length) * t)
        (embed x (mul_pos hA hl) (J u))) i)‖ ≤ _
    rw [spatialRead_free x (mul_pos hA hl) hh, I.norm_map]
    exact hTail N t ht u i

end QG.Scalar.Binding.PressureFillingOneParticle
