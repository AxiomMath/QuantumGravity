import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateFockMarker
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateDilationRead
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerPhysicalRead

/-! Both markers have rapid whole-configuration exterior at the same
physical chart length as the attained moving Bose filling. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Laboratory
open scoped Classical

namespace QG.Scalar.Binding.PrivateMarkerRead

open PrivateMarkerScale
open PrivateFockMarker (wave)
open PressureFillingDilation (momentumDilation)
open PressureFillingOccupationLocalization (test)
open private markerLength_pos from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerPhysical

variable {c : Constants} {a τ lower r : ℝ}

private theorem relative (c : Constants) (primary : Bool) (ha : 1 ≤ a)
    (hlower : 0 < lower) {ℓ : ℝ} (h : lower*a*c.length ≤ ℓ) :
    lower / (4 * Real.pi) ≤
      ((ℓ / stretch primary a) / (2 * Real.pi)) / (bank primary a * c.length) := by
  have ha' := zero_lt_one.trans_le ha
  have hc := markerLength_pos c
  have hs := stretch_pos primary ha'
  have hA := bank_pos primary ha'
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bank_mul_stretch_bounds primary ha).2 hlower.le) hc.le
  rw [le_div_iff₀ (mul_pos hA hc), le_div_iff₀ (by positivity), le_div_iff₀ hs]
  calc
    _ = (lower * (bank primary a * stretch primary a) * c.length) / 2 := by
      field_simp [Real.pi_ne_zero]
      norm_num
    _ ≤ ℓ := by linarith only [he,h]

private theorem exterior_order (primary : Bool) (ha : 1 ≤ a) (N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    C * bank primary a ^ (-((2*N : ℕ) : ℝ)) ≤ C / a^N := by
  have ha' := zero_lt_one.trans_le ha
  have hA := bank_pos primary ha'
  rw [Real.rpow_neg hA.le, Real.rpow_natCast, ← div_eq_mul_inv, pow_mul]
  apply div_le_div_of_nonneg_left hC (by positivity)
  apply pow_le_pow_left₀ ha'.le
  calc
    a = a ^ (1:ℝ) := (Real.rpow_one a).symm
    _ ≤ (a ^ (4/5:ℝ))^2 := by
      rw [← Real.rpow_mul_natCast ha'.le]
      exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg ha'.le _) (bank_ge primary ha) _

/-- The vector, its literal sector representative, and the common
exterior bound are simultaneous, uniformly over longer charts. -/
structure Marker (x : Realized c) (primary : Bool) (a τ lower r δ : ℝ) where
  valid : SymmetricSector (wave c primary a τ)
  mass : (sectorInner (wave c primary a τ) (wave c primary a τ)).re = 1
  support : ∀ k σ, wave c primary a τ k σ ≠ 0 →
    σ = (fun _ => sc) ∧ ‖Body.momentum c k‖ ≤ a ^ (-1+τ) ∧
    ∀ i, if primary then Body.marker a true (frequency c (k i)) ≠ 0
         else Body.secondMarker a (frequency c (k i))
  vector : x.H.E
  unit : ‖vector‖ = 1
  sector : x.F.wave 3 vector =ᵐ[volume] wave c primary a τ
  off : ∀ j, j ≠ 3 → x.F.wave j vector =ᵐ[volume] 0
  exterior : ∀ {ℓ : ℝ} (hℓ : 0 < ℓ), lower * a * c.length ≤ ℓ →
    ‖test x hℓ r 3 vector‖ ≤ δ

/-- Either triple can be read at any prescribed inverse power on all
attained charts at this stage, without a new choice of its wave. -/
theorem eventually_marker (x : Realized c) (primary : Bool) (hτ : 0 < τ) (hτ' : τ ≤ 1/8)
    (hlower : 0 < lower) (hr : 0 < r) (N : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ a : ℝ in atTop,
      Nonempty (Marker x primary a τ lower r (C / a^N)) := by
  have hd : 0 < lower / (4 * Real.pi) := by positivity
  obtain ⟨C, hC, hTail⟩ := oneDateMarker_physical_test_rapid x hτ hτ' hr hd (2*N)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), (bank_atTop primary).eventually hTail,
    PrivateFockMarker.eventually_unit x primary hτ',
    PrivateFockMarker.eventually_support c primary hτ hτ'] with a ha hTail hUnit hLeg
  obtain ⟨hValid,hMass,u,hBank,hNorm,hOn,hOff⟩ := hUnit
  let s := stretch primary a
  have hs : 0 < s := stretch_pos primary (zero_lt_one.trans_le ha)
  refine ⟨⟨hValid,hMass,fun k σ h => ⟨PrivateFockMarker.scalar _ _ _ _ k σ h,hLeg k σ h⟩,
    momentumDilation x s⁻¹ u,hNorm,hOn,hOff,?_⟩⟩
  intro ℓ hℓ hLower
  have he : (ℓ / s) / s⁻¹ = ℓ := by field_simp [hs.ne']
  have hTest : test x hℓ r 3 (momentumDilation x s⁻¹ u) = test x (div_pos hℓ hs) r 3 u := by
    have ht {b : ℝ} (hb : 0 < b) (heq : b = ℓ) : test x hℓ r 3 = test x hb r 3 := by
      subst b
      rfl
    rw [ht (div_pos (div_pos hℓ hs) (inv_pos.mpr hs)) he,
      PrivateDilationRead.test_dilation x (div_pos hℓ hs) (inv_pos.mpr hs)]
  rw [hTest]
  exact (hTail (div_pos hℓ hs) (relative c primary ha hlower hLower) u hBank).trans
    (exterior_order primary ha N hC)


end QG.Scalar.Binding.PrivateMarkerRead
