import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabCut
import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabHigh
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadMissedRapid

/-! Rapid decay on the actual low-radius masked rows. -/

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

private theorem orbit_lab_cuts {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {L R D : ℕ → ℝ} {v : ℕ → x.H.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y) (h : BroadInputs x L R D v)
    {δ ξ p : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) (hp : 0 < p) :
    ∀ᶠ n in atTop, ∃ u : x.H.E,
      ‖pulseLabFrame x S (L n) (L n • toAmp c (y n)) (v n) - u‖ ≤ (L n)^(-p)*D n ∧
      ‖u‖ ≤ D n ∧ RareReturnLegCap x ((L n)^(-(57/100) : ℝ)) u ∧
      boundedEnergy x ((L n)^(201/200 : ℝ)) u ∧
      BroadHighCap x ((L n)^δ / L n) ((L n)^ξ * R n / L n) u := by
  have hp' := add_pos hp one_pos
  filter_upwards [hL.eventually_ge_atTop 3, hy.high S hF hL h hδ hξ hp',
    hy.cut S hF hL h (p+1) hp'] with n hn high cut
  obtain ⟨u, hu, _, huHigh⟩ := high
  obtain ⟨w, hw, hwD, hwLeg, hwEnergy⟩ := cut
  have hl : 0 < L n := by linarith
  have hu' : ‖pulseLabFrame x S (L n) (L n • toAmp c (y n)) (v n) - x.F.scaling (L n) u‖ ≤
      (L n)^(-(p+1))*D n := by
    change ‖x.F.scaling (L n) (S.displacement (L n • toAmp c (y n)) (v n)) - x.F.scaling (L n) u‖ ≤ _
    rwa [← map_sub, LinearIsometryEquiv.norm_map]
  obtain ⟨z, hz, hz'⟩ :=
    broadHigh_inter S hF hu' hw (huHigh.scale hl) hwD hwLeg hwEnergy
  refine ⟨z, hz.trans ?_, hz'⟩
  calc
    _ ≤ L n * ((L n)^(-(p+1))*D n) :=
      mul_le_mul_of_nonneg_right hn (mul_nonneg (Real.rpow_nonneg hl.le _)
        ((norm_nonneg _).trans hwD))
    _ = _ := by
      rw [← mul_assoc]
      conv_lhs => lhs; lhs; rw [← Real.rpow_one (L n)]
      rw [← Real.rpow_add hl, show (1:ℝ) + -(p+1) = -p by ring]

/-- A low-radius shell annihilates the cut incident column. The original
masked row therefore inherits arbitrary inverse-power accuracy. -/
theorem orbit_missed_rapid {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀} (Y : NewtonRows Z visible Ec δ a)
    {L : ℕ → ℝ} {y : ℕ → Amp} {v : ℕ → completedHilbert.E} (hL : Tendsto L atTop atTop)
    (hy : OrbitLabels c L y) (h : BroadInputs (base c) L (fun _ => 1) L v) (p : ℝ) (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ j i, r (Z.window.d+i) ≤ L n^(98/100:ℝ) →
      let U := pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
      let S := Z.window.datedShell completedSectors (Y.U (2*L n^(201/200:ℝ))) i
      let M := Y.mask j i
      ‖(M*S*M) (U (v n))‖ ≤ L n^(-p) := by
  obtain ⟨K,hK,hCost⟩ := broad_dated_cap Y.windows (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2
  have hCut := orbit_lab_cuts completedSectors rfl hL hy h (δ := 1/100) (ξ := 1/200) (p := p+102)
    (by norm_num) (by norm_num) (by linarith)
  filter_upwards [hL.eventually_gt_atTop (1:ℝ), hCut, hL.eventually (broad_radius_price c K hK),
    hL.eventually (broad_dated_wide Y)] with n hl hCut hRadius hWide
  intro j i hi U S M
  obtain ⟨u,hDist,_,_,_,hu⟩ := hCut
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
  let m (k : ℕ) (q : Shell k) : ℂ :=
    (newtonColourGlobal c W₀ Ec δ a (r j) (r (Z.window.d+i)) (Z.window.J i)).value k q
  have hMu : BroadHighCap (base c) b 0 (M u) := hu₀.mask m (Y.profiles j i)
  have hs : 1 ≤ r (Z.window.d+i) := one_le_pow₀ (by norm_num)
  have hEdge := (hRadius (R := 1) hs hi (Z.window.stage i).1 (Z.window.stage i).2 le_rfl).1
  have hS₀ : S (M u) = 0 := by
    apply norm_le_zero_iff.mp
    simpa only [zero_div, Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0), mul_zero, zero_mul] using
      hCost hD (show (0:ℝ) ≤ 0 from le_rfl) i hEdge hMu
  have hiWide : r (Z.window.d+i) ≤ l^32 := hi.trans (by
    rw [← Real.rpow_natCast l 32]
    exact Real.rpow_le_rpow_of_exponent_le hl.le (by norm_num))
  have hS : ‖S‖ ≤ l^100 := hWide hD le_rfl i hiWide
  have hEq : (M*S*M) (U (v n)) = M (S (M (U (v n) - u))) := by
    let x : completedHilbert.E := U (v n)
    let z : completedHilbert.E := u
    change M (S (M x)) = M (S (M (x-z)))
    have hz : S (M z) = 0 := hS₀
    rw [map_sub M, map_sub S, hz, sub_zero]
  have hHundred : l^(100:ℝ) = l^100 := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast l 100
  rw [hEq]
  calc
    _ ≤ ‖S (M (U (v n) - u))‖ := (Y.masks j i).contract _
    _ ≤ l^100 * ‖M (U (v n) - u)‖ := S.le_of_opNorm_le hS _
    _ ≤ l^100 * ‖U (v n) - u‖ := mul_le_mul_of_nonneg_left ((Y.masks j i).contract _) (by positivity)
    _ ≤ l^100 * (l^(-(p+102))*l) := mul_le_mul_of_nonneg_left hDist (by positivity)
    _ = l^(100:ℝ) * (l^(-(p+102))*l^(1:ℝ)) := by rw [hHundred, Real.rpow_one]
    _ = l^(-p-1) := by rw [← Real.rpow_add hl₀, ← Real.rpow_add hl₀]; congr 1; ring
    _ ≤ l^(-p) := Real.rpow_le_rpow_of_exponent_le hl.le (by linarith)

end QG.Scalar.Dynamics.Einstein
