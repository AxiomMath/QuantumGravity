import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadInstalledRestore

/-! Polynomial control of the installed generator on projected columns. -/

noncomputable section

open Set Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {N : ℕ}

/-- Band and grid support suffice for a polynomial estimate on the installed row. -/
theorem broad_installed_crude (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → TrialOnsets W →
    ∀ (s : Schedule) {first : ℕ} {near : ℕ → Op completedHilbert}, Position c first near →
    (∀ j, NewtonPositionTransfer c j (near j) 1) →
    let stage := fun i => W.stage (r i)
    ∀ᶠ l : ℝ in atTop, ∀ {d : ℝ}, l^(99/100:ℝ)/4 ≤ d → d ≤ 2*l →
      ∀ (t b : Bool) (k : ℕ), c.mass*r k ≤ 16*l →
        (t = true → d/8 ≤ c.mass*r k ∧ c.mass*r k ≤ 8*d) →
      ∀ {n : ℕ} {z : completedHilbert.E}, finiteCount (base c) n z →
        BroadSoftBand c W l d z → (t = true → BroadGrid c W Ec l d z) →
      ∀ {T : Bool → ℕ → Op completedHilbert} {B M : ℝ}
        {V : Unitary completedHilbert completedHilbert},
        FromRows c s visible first stage Y.K (Y.A t) near T B M V →
        ∀ {A : Set ℝ}, MeasurableSet A → newtonColourBand d 4 ⊆ A →
        ∀ D : Interval c s visible first stage (Y.K b) near (T b) (2*B) A,
          let y := newtonColourRaw c s visible first stage (Y.K b) (Y.A t b) near n z
          Graph D.generator.operator z y ∧ ‖y - Y.A t b n k z‖ ≤ l^40*‖z‖ := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let B₀ := 16/c.mass
  filter_upwards [broad_installed_restore c C, broad_middle_price c C] with j₀ hRestore hMiddle
  intro W η Z visible Ec δ a Y hδ ha hW s first near pos transfer stage
  have hLate := broad_meeting_late c
    ((hMiddle Z Y hδ ha hW).and (eventually_ge_atTop first)) (eventually_ge_atTop (0 : ℝ))
  have hPower : Tendsto (fun l : ℝ => l^3) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hRestore Z Y hδ ha hW s pos transfer, hLate, eventually_ge_atTop (4 : ℝ),
    hPower.eventually_ge_atTop (2*B₀^29)] with l hRestore hLate hl hRadiusGain
  intro d hd hd' t b k hk hkt n z hz band grid T B M V installed A hA hSub D y
  obtain ⟨hd₀, hDyad⟩ := hLate hd
  have hl₁ : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 4).trans hl
  have hl₀ := zero_lt_one.trans_le hl₁
  have hR : 1 ≤ l^3 := one_le_pow₀ hl₁
  let E : Spectrum completedHilbert := (base c).F.energy
  have hCeil : newtonColourBand d 3 ⊆ Iic (4*l) :=
    fun _ he => he.2.trans (by linarith only [hd₀, hd'])
  have hBand : E.P (newtonColourBand d 3) z = z := band.energy
  have hBound : boundedEnergy (base c) (4*l) z :=
    (congrArg (E.P (Iic (4*l))) hBand.symm).trans
      ((outer_projection_of_subset E measurableSet_Icc measurableSet_Iic hCeil z).trans hBand)
  have hCapPrice : 4*l ≤ l^(1/100:ℝ)*l^3/l := calc
    _ ≤ l*l := mul_le_mul_of_nonneg_right hl hl₀.le
    _ = l^3/l := by field_simp [hl₀.ne']
    _ ≤ _ := div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (pow_nonneg hl₀.le _)
        (Real.one_le_rpow hl₁ (by norm_num))) hl₀.le
  have hCap : BroadHighCap (base c) (l^(1/100:ℝ)/l) (l^(1/100:ℝ)*l^3/l) z :=
    broad_high_of_total (boundedEnergy_mono hCapPrice hBound)
  let ρ := l^32*‖z‖
  have hρ : 0 ≤ ρ := mul_nonneg (pow_nonneg hl₀.le _) (norm_nonneg _)
  have hPlaced : BroadPlaced Y s near t b l d ρ n z := by
    intro j hLo hHi _ _ _ e w u
    obtain ⟨hMiddle, hj⟩ := hDyad j hLo
    have hPlace := newton_hit_residual_placements c s j n d e
    have hw : finiteCount (base c) n w :=
      (DFunLike.congr_fun hPlace.2.1.symm.eq z).trans (congrArg (newtonHitPlacement c s j e d) hz)
    have hwNorm : ‖w‖ ≤ ‖z‖ :=
      ((newtonHitPlacement c s j e d).le_opNorm z).trans
        (mul_le_of_le_one_left (norm_nonneg _) hPlace.1)
    have huNorm : ‖u‖ ≤ (r j)^29*‖w‖ := hMiddle t b n w hw
    have hRadius : r j ≤ B₀*l := by
      have hUpper : r j ≤ (16*l)/c.mass :=
        (le_div_iff₀ hm).mpr (by linarith only [hHi, hd'])
      exact hUpper.trans_eq (by dsimp only [B₀]; ring)
    have hr₀ : 0 ≤ r j := by unfold r; positivity
    have hRadiusPrice : 2*(r j)^29 ≤ l^32 := calc
      _ ≤ 2*(B₀*l)^29 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀ hRadius _) (by norm_num)
      _ = (2*B₀^29)*l^29 := by rw [mul_pow, mul_assoc]
      _ ≤ l^3*l^29 := mul_le_mul_of_nonneg_right hRadiusGain (pow_nonneg hl₀.le _)
      _ = _ := (pow_add l 3 29).symm
    have hBound : (2*(r j)^29)*‖w‖ ≤ ρ :=
      mul_le_mul hRadiusPrice hwNorm (norm_nonneg _) (pow_nonneg hl₀.le _)
    have hNear (v : completedHilbert.E) : ‖near j v-v‖ ≤ 2*‖v‖ :=
      (norm_sub_le _ _).trans ((add_le_add (pos.contract j hj v) le_rfl).trans_eq (by ring))
    refine ⟨?_, ?_⟩
    · calc
        _ ≤ (r j)^29*(2*‖w‖) := mul_le_mul_of_nonneg_left (hNear w) (pow_nonneg hr₀ _)
        _ = (2*(r j)^29)*‖w‖ := by ring
        _ ≤ _ := hBound
    · calc
        _ ≤ 2*‖u‖ := hNear u
        _ ≤ 2*((r j)^29*‖w‖) := mul_le_mul_of_nonneg_left huNorm (by norm_num)
        _ = (2*(r j)^29)*‖w‖ := by ring
        _ ≤ _ := hBound
  obtain ⟨hGraph, hError⟩ := hRestore hd hd' hR t b k hk hkt hρ hz band grid hCap hPlaced
    installed hA hSub D
  refine ⟨hGraph, hError.trans ?_⟩
  have hPrune : broadPrune l (l^3) ≤ l^32 := by
    unfold broadPrune
    split
    · positivity
    · calc
        _ ≤ 1*(l^3)^(3/2:ℝ) := mul_le_mul_of_nonneg_right
          (Real.rpow_le_one_of_one_le_of_nonpos hl₁ (by norm_num)) (by positivity)
        _ ≤ (l^3)^2 := by
          simpa only [one_mul, Real.rpow_two] using
            Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (3/2:ℝ) ≤ 2)
        _ = l^6 := (pow_mul l 3 2).symm
        _ ≤ _ := pow_le_pow_right₀ hl₁ (by decide)
  have hAbsorb : (28 : ℝ) ≤ l^8 :=
    (by norm_num : (28 : ℝ) ≤ 4^8).trans (pow_le_pow_left₀ (by norm_num) hl 8)
  have hPrunePrice : 2*broadPrune l (l^3)*‖z‖ ≤ 2*l^32*‖z‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPrune (by norm_num)) (norm_nonneg _)
  calc
    _ ≤ 7*(2*ρ + 2*l^32*‖z‖) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hPrunePrice) (by norm_num)
    _ = (28*l^32)*‖z‖ := by dsimp only [ρ]; ring
    _ ≤ (l^8*l^32)*‖z‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAbsorb (pow_nonneg hl₀.le _)) (norm_nonneg _)
    _ = _ := by rw [show (40 : ℕ) = 8+32 by decide, pow_add]

end QG.Scalar.Dynamics.Radiation
