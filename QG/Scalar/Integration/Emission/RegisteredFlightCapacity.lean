import QG.Scalar.Integration.Emission.RegisteredContactCapacity
import QG.Scalar.Integration.ClockLines.RegisteredLineActive
import QG.Scalar.Integration.Shapes.RegisteredNativeCopies

/-! Uniform entry capacity and cutoff growth on the original stopped flights. -/

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PartnerPorts
open scoped Topology

namespace QG.Scalar.Integration.RegisteredEmission

open QG.Scalar.Microscopic (LivePartnerLayout)
open RegisteredClockBlocks (LineFlights)
open RawCopies (initialIndex)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (StageDesign)
open private mesh_half from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAdmission
open private meshReciprocal meshReciprocal_bounds from QG.Scalar.BlackHoles.Records.Histories.Mesh
open private eventually_rawOpeningEntry from QG.Scalar.Integration.Emission.RegisteredContactEntry

set_option autoImplicit false

/-- The original stopped price leaves the entry capacity margin at every late flight. -/
theorem eventually_flightEntryCapacity (k : ℕ) (D : StageDesign) :
    ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {σ : Schedule}
      (P : LineFlights x σ) (t : P.Live), t.val.1 = j → ∀ L : LivePartnerLayout σ t.val,
        let d := D.mesh L k
        t.val.2.1 ^ 2 + 1/16 * r t.val.1 ^ 2 ≤ d.rate * mass t.val (initialIndex d P.stopped) ^ 2 := by
  filter_upwards [eventually_rawOpeningEntry D.C (12/25) (by norm_num)] with j hj c x σ P t ht L d
  have hband : t.val.2.1 ∈ Icc (0.45 * r j) (2.1 * r j) := by
    rw [← ht]
    exact P.band t
  let lowCut : Mesh t.val := { d with
    x₀ := 12/25
    allowed := by
      obtain ⟨h₁, h₂, h₃, _, hrest⟩ := d.allowed
      exact ⟨h₁, h₂, h₃, ⟨by norm_num, by norm_num⟩, hrest⟩ }
  have hm : 12/25 * t.val.2.1 ≤ mass t.val (initialIndex d P.stopped) :=
    (hj t.val ht hband lowCut (P.stopped t.val) t.property.2.2.2.1 le_rfl le_rfl).2.1.1
  have hprice : 0.45 * r t.val.1 ≤ t.val.2.1 := (P.band t).1
  have hR : 0 < r t.val.1 := by unfold r; positivity
  have hpos : 0 ≤ t.val.2.1 := (by positivity : 0 ≤ 0.45 * r t.val.1).trans hprice
  have hrate : 6 ≤ d.rate := by
    change 6 ≤ 4 * Real.pi * (1 - meshReciprocal k)
    have hu := mul_le_mul_of_nonneg_right (mesh_half k) Real.pi_pos.le
    linarith only [hu, Real.pi_gt_three]
  calc
    _ ≤ 6 * (12/25 * t.val.2.1)^2 := by
      linarith only [pow_le_pow_left₀ (by positivity) hprice 2, sq_nonneg (r t.val.1)]
    _ ≤ _ := mul_le_mul hrate (pow_le_pow_left₀ (by positivity) hm 2)
      (sq_nonneg _) (by linarith only [hrate])

/-- The rounded cutoff grows at most as the dyadic scale to power two plus any positive exponent. -/
theorem eventually_flightEntryCutoffGrowth (k : ℕ) (D : StageDesign) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {σ : Schedule}
      (P : LineFlights x σ) (t : P.Live), t.val.1 = j → ∀ L : LivePartnerLayout σ t.val,
        (((initialIndex (D.mesh L k) P.stopped) + 1 : ℕ) : ℝ) ≤ r j ^ (2 + ε) := by
  have ha : 0 < meshReciprocal k / 2 := half_pos (meshReciprocal_bounds k).1
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlog := hr.eventually ((isLittleO_log_rpow_rpow_atTop 2 hε).bound
    (show 0 < Real.pi / 72 by positivity))
  filter_upwards [hr.eventually_ge_atTop 3, hlog, eventually_rawOpeningEntry D.C (meshReciprocal k / 2) ha]
    with j hj hsmall hentry c x σ P t ht L
  let d := D.mesh L k
  have hband : t.val.2.1 ∈ Icc (0.45 * r j) (2.1 * r j) := by
    rw [← ht]
    exact P.band t
  let R := r j
  let M := t.val.2.1
  have hR : 0 < R := by linarith
  have hR₁ : 1 ≤ R := by linarith
  have hM₁ : 1 ≤ M := by
    have h := hband.1
    change 0.45 * r j ≤ M at h
    linarith
  have hMupper : M ≤ 3 * R := by
    have h := hband.2
    change M ≤ 2.1 * r j at h
    linarith
  have hM₂ : M ≤ R ^ 2 := hMupper.trans (by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hj)])
  have hlM : Real.log M ≤ 2 * Real.log R := by
    have h := Real.log_le_log (lt_of_lt_of_le zero_lt_one hM₁) hM₂
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hdev := hentry t.val ht hband d (P.stopped t.val) t.property.2.2.2.1 le_rfl le_rfl
  have hgrid := QG.Scalar.Microscopic.StationaryUpperResidence.cutoff_count_le (s := t.val) _ hdev.1.1 hdev.2.1.2
  have hprod : M ^ 2 * length₂ t.val ≤ 36 * (R ^ 2 * Real.log R ^ 2) := calc
    _ ≤ (3 * R) ^ 2 * (2 * Real.log R) ^ 2 := by
      exact mul_le_mul (pow_le_pow_left₀ (by linarith) hMupper 2)
        (pow_le_pow_left₀ (Real.log_nonneg hM₁) hlM 2) (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring
  have hsmall' : Real.log R ^ 2 ≤ (Real.pi / 72) * R ^ ε := by
    change ‖Real.log R ^ (2 : ℝ)‖ ≤ (Real.pi / 72) * ‖R ^ ε‖ at hsmall
    simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg (Real.log R)),
      Real.norm_of_nonneg (Real.rpow_nonneg hR.le ε)] using hsmall
  have hcoeff : 36 * Real.log R ^ 2 / Real.pi ≤ R ^ ε / 2 := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith only [mul_le_mul_of_nonneg_left hsmall' (by norm_num : (0 : ℝ) ≤ 36)]
  have hlarge : 2 ≤ R ^ (2 + ε) := calc
    _ ≤ R ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR₁ (by linarith)
  calc
    _ ≤ 1 + M ^ 2 * length₂ t.val / Real.pi := hgrid
    _ ≤ 1 + 36 * (R ^ 2 * Real.log R ^ 2) / Real.pi :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hprod Real.pi_pos.le)
    _ = 1 + R ^ 2 * (36 * Real.log R ^ 2 / Real.pi) := by ring
    _ ≤ 1 + R ^ 2 * (R ^ ε / 2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hcoeff (sq_nonneg R))
    _ = 1 + R ^ (2 + ε) / 2 := by rw [← mul_div_assoc, ← Real.rpow_two R, ← Real.rpow_add hR]
    _ ≤ _ := by linarith

end QG.Scalar.Integration.RegisteredEmission
