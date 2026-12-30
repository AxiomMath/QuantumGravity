import QG.Scalar.Fields.Newton.Cubic.NewtonCubicColumns
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileActive

/-! The left occupation multiplier on the translated shell, still on the central physical
energy projection. `sp:II:dy:pure-cost`. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Scalar.Dynamics.Radiation QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting (Scheduled ramp profile)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {N : ℕ} {c : Constants} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

/-- The exact projected compression can be used before replacing the
left multiplier. The right polynomial and the translated shell are
priced in the same joint graph, with no energy cut between them. -/
theorem newton_cubic_left {j₀ : ℕ} {W : Windows} (hw : Scheduled W j₀ w)
    {V : ℝ → ℕ → Op completedHilbert} (hV : NewtonColourWindows C (ramp c) (profile c) w V)
    {b A : ℝ} (hb : 0 < b) (hA : 0 < A) :
    ∀ᶠ L : ℝ in atTop, ∀ {d}, b*L ≤ d → d ≤ A*L →
    ∀ {z i}, newtonProfileRegion w z L i →
    ∀ {M}, NewtonColourMask c M →
      let S := completedSectors
      let E := (S.fock c.hbar).energy
      let J := S.jointEnergy c.hbar 1
      let I := newtonJointToFree S c
      let X : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 10)
      ∀ (U : Unitary completedHilbert completedHilbert)
        (F : Module.End ℂ (movingEnergyCore E)) (P T : Module.End ℂ (movingEnergyCore J)),
        (∀ v, I (P v) = F (I v)) →
        (∀ v, ‖M (U v.val) - U (F v).val‖ ≤ 5*(L^8)⁻¹ * ‖movingCorePower E 46 v‖) →
        (∀ v, ∃ h : U v.val ∈ (idealColourEnergyPower S c).domain,
          newtonCubicShell C w i ⟨U v.val,h⟩ = U (T v).val) →
        movingCoreBound P 51 98 L → movingCoreBound T 46 51 (L^3) →
        ∀ v : movingEnergyCore J, ‖movingCorePower J 98 v‖ ≤ L →
          ‖X (M (w.datedShell S (V (2*d)) i (U (F (I v)).val)) -
            U ((P*T*P) v).val)‖ ≤ 5*(L^3)⁻¹ := by
  filter_upwards [newton_cubic_projected C w hw hV hb hA,eventually_ge_atTop (1:ℝ)]
    with L exactShell hL d hlo hhi z i hi M hM S E J I X U F P T hP hF hT hp ht v hv
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨h,heq⟩ := hT (P v)
  let u := T (P v)
  have hPrice : ‖movingCorePower E 46 (I u)‖ ≤ L^5 := by
    refine (newton_joint_to_free_power S c 46 u).trans ((ht (P v)).trans ?_)
    calc
      _ ≤ L^3*(L*L) := mul_le_mul_of_nonneg_left
        ((hp v).trans (mul_le_mul_of_nonneg_left hv hL₀.le)) (by positivity)
      _ = L^5 := by ring
  have hOut : (P u).val = (F (I u)).val := congrArg Subtype.val (hP u)
  have hIn : (F (I v)).val = (P v).val := congrArg Subtype.val (hP v).symm
  have hProj := exactShell d hlo hhi z i hi hM ⟨U (P v).val,h⟩
  change X (M (w.datedShell S (V (2*d)) i (U (P v).val))) = _ at hProj
  rw [map_sub,hIn,hProj,heq]
  change ‖X (M (U (I u).val)) - X (U (P u).val)‖ ≤ _
  rw [hOut,← map_sub]
  refine ((fromSpectral (base c).F.energy).contract measurableSet_Icc _).trans
    ((hF (I u)).trans ?_)
  exact (mul_le_mul_of_nonneg_left hPrice (by positivity : 0 ≤ 5*(L^8)⁻¹)).trans_eq
    (by field_simp)

/-- The left replacement and all earlier errors fit a single inverse
scale on the original clipped row, uniformly in the colour. -/
theorem newton_cubic_left_sum (c : Constants) :
    ∀ᶠ L : ℝ in atTop, ∀ (w : SplittingWindows N c) z (s : Finset ℕ),
      (∀ i ∈ s, newtonProfileRegion w z L i) →
      ∀ d : ℝ, let X : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 10)
      ∀ (u : completedHilbert.E) (x y : ℕ → completedHilbert.E),
      ‖X (u - ∑ i ∈ s, x i)‖ ≤ L^(-17/16:ℝ) →
      (∀ i ∈ s, ‖X (x i - y i)‖ ≤ 5*(L^3)⁻¹) →
      ‖X (u - ∑ i ∈ s, y i)‖ ≤ 2*L⁻¹ := by
  filter_upwards [newton_profile_cardinality (by norm_num : (0:ℝ) < 1),
    eventually_ge_atTop (5:ℝ)] with L card hL w z s active d X u x y h₁ h₂
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ := zero_lt_one.trans_le hL₁
  have hCard : (s.card:ℝ) ≤ L := by
    simpa only [Real.rpow_one] using card w.d s (fun i hi => (active i hi).2.2)
  have hRight : L^(-17/16:ℝ) ≤ L⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  rw [← sub_add_sub_cancel u (∑ i ∈ s, x i) (∑ i ∈ s, y i), map_add, two_mul]
  refine (norm_add_le ..).trans (add_le_add (h₁.trans hRight) ?_)
  rw [← Finset.sum_sub_distrib,map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h₂).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  calc
    _ ≤ L*(L*(L^3)⁻¹) := by gcongr
    _ = _ := by field_simp

end QG.Scalar.Fields
