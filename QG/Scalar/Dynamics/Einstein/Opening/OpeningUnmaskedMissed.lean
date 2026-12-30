import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadMissedRapid

/-! Rapid decay of unmasked low-radius opening shells. -/

noncomputable section

open Filter MeasureTheory
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Einstein

open Radiation
open private broad_high_zero_of_cap from QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadMissedRapid

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- Every low-radius dated shell has arbitrary inverse-power decay on the
displaced column before any spatial mask is applied. -/
theorem opening_unmasked_missed {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀} (Y : NewtonRows Z visible Ec δ a)
    {L : ℕ → ℝ} {g : ℕ → Amp} {v : ℕ → completedHilbert.E} (hL : Tendsto L atTop atTop)
    (hg : BroadCentre c L g) (h : BroadInputs (base c) L (fun _ => 1) L v) (p : ℝ) (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ i, r (Z.window.d+i) ≤ L n^(98/100:ℝ) →
      let U : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (g n)
      let S := Z.window.datedShell completedSectors (Y.U (2*L n^(201/200:ℝ))) i
      ‖S (U (v n))‖ ≤ L n^(-p) := by
  obtain ⟨K,hK,hCost⟩ := broad_dated_cap Y.windows (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2
  have hCut := h.cuts completedSectors rfl hL hg (δ := 1/100) (ξ := 1/200) (p := p+102)
    (by norm_num) (by norm_num) (by linarith)
  filter_upwards [hL.eventually_gt_atTop (1:ℝ), hCut, hL.eventually (broad_radius_price c K hK),
    hL.eventually (broad_dated_wide Y)] with n hl hCut hRadius hWide
  intro i hi U S
  obtain ⟨u,hDist,_,_,_,hu⟩ := hCut
  change completedHilbert.E at u
  let l := L n
  let D := 2*l^(201/200:ℝ)
  let b := l^(1/100:ℝ)/l
  have hl₀ : 0 < l := zero_lt_one.trans hl
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hCap : l^(1/200:ℝ)*1/l < b := by
    change l^(1/200:ℝ)*1/l < l^(1/100:ℝ)/l
    rw [mul_one]
    exact div_lt_div_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt hl (by norm_num)) hl₀
  have hu₀ : BroadHighCap (base c) b 0 u := broad_high_zero_of_cap hCap hu
  have hs : 1 ≤ r (Z.window.d+i) := one_le_pow₀ (by norm_num)
  have hEdge := (hRadius (R := 1) hs hi (Z.window.stage i).1 (Z.window.stage i).2 le_rfl).1
  have hS₀ : S u = 0 := by
    apply norm_le_zero_iff.mp
    simpa only [zero_div, Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0), mul_zero, zero_mul] using
      hCost hD (show (0:ℝ) ≤ 0 from le_rfl) i hEdge hu₀
  have hiWide : r (Z.window.d+i) ≤ l^32 := hi.trans (by
    rw [← Real.rpow_natCast l 32]
    exact Real.rpow_le_rpow_of_exponent_le hl.le (by norm_num))
  have hS : ‖S‖ ≤ l^100 := hWide hD le_rfl i hiWide
  have hEq : S (U (v n)) = S (U (v n) - u) := by
    rw [map_sub S, hS₀, sub_zero]
  have hHundred : l^(100:ℝ) = l^100 := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast l 100
  rw [hEq]
  calc
    _ ≤ l^100 * ‖U (v n) - u‖ := S.le_of_opNorm_le hS _
    _ ≤ l^100 * (l^(-(p+102))*l) := mul_le_mul_of_nonneg_left hDist (by positivity)
    _ = l^(100:ℝ) * (l^(-(p+102))*l^(1:ℝ)) := by rw [hHundred, Real.rpow_one]
    _ = l^(-p-1) := by rw [← Real.rpow_add hl₀, ← Real.rpow_add hl₀]; congr 1; ring
    _ ≤ l^(-p) := Real.rpow_le_rpow_of_exponent_le hl.le (by linarith)

end QG.Scalar.Dynamics.Einstein
