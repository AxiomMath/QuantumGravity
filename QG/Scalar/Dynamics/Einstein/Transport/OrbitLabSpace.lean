import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadLabPosition
import QG.Scalar.Dynamics.Einstein.Transport.OrbitHitMenu

/-! Laboratory position control on the actual local paths at unit strength. -/

noncomputable section

open Set Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Radiation
open QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows nearTest)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {N : ℕ}

/-- Compact control is tested separately at each dyad. There is a
single physical position for every order, sign, input and orbit time. -/
theorem orbit_lab_space (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → TrialOnsets W →
      ∀ {F : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z F →
      ∀ (g : Bump) (s : Schedule) (A : ℕ → Set RealFrameAmbient), (∀ j, TotallyBounded (A j)) →
      ∃ floor : ℕ → ℝ, ∀ space : ℕ → ℝ, floor ≤ space →
        ∀ p > (0:ℝ), ∃ q > (0:ℝ),
        ∀ {L : ℕ → ℝ} {x : ℕ → Amp},
        Tendsto L atTop atTop → BroadEntry c L (fun _ => 1) x →
        BroadFrequencyLarge W L x →
        ∀ {R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}, BroadInputs (base c) L R D v →
        ∀ᶠ n in atTop,
          let l := L n
          let u : completedHilbert.E :=
            pulseLabFrame (base c) completedSectors l (broadFrameLabel c L x n) (v n)
          ∀ d : ℝ, l^(99/100:ℝ) ≤ d → d ≤ l →
          (∀ j, d/8 ≤ c.mass*r j → c.mass*r j ≤ 8*d → ampLp (x n) ∈ A j) →
          ∀ (t i : Bool) (τ : ℝ), |τ| ≤ c.hbar⁻¹ →
          ∀ {m : ℕ} {z : completedHilbert.E}, finiteCount (base c) m z →
            ‖z - broadPositionPath F t i τ u‖ ≤ l^(-q)*D n →
            BroadPlaced Y s (nearTest c g space) t i l d (l^(-p)*D n) m z := by
  filter_upwards [broad_position_floor c C] with j₀ spatial
  intro W η Z visible Ec δ a Y hδ ha hW F rot g s A hA
  obtain ⟨G,hG,menu⟩ := orbit_hit_menu c A hA
  obtain ⟨floor,late⟩ := spatial Z Y hδ ha hW rot g s hG
  refine ⟨floor,fun space hs p hp => ?_⟩
  obtain ⟨k,q,hq,scale⟩ := broad_position_scale c hp
  obtain ⟨j₁,hj₁⟩ := eventually_atTop.mp ((late space hs k).and
    (broad_installed_position Y hδ ha F s G))
  refine ⟨q,hq,?_⟩
  intro L x hL hx hLarge R D v hv
  filter_upwards [hL.eventually (scale j₁),hL.eventually_ge_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99/100)).comp hL |>.eventually_ge_atTop
      (2*Z.window.C₁*1000),menu hL hx hLarge hv q hq,hv.1]
    with n price hl hd₀ hits hn
  intro l u d hd hd' hMem t i τ hτ m z hz hClose j hLo hHi hM hO hGrid e w out
  have hu : ‖u‖ ≤ D n :=
    ((pulseLabFrame (base c) completedSectors l (broadFrameLabel c L x n)).norm_map (v n)).trans_le hn.2.2
  have hD := (norm_nonneg u).trans hu
  have hLow : l^(99/100:ℝ)/8 ≤ c.mass*r j := by linarith only [hd,hLo]
  have hHigh : c.mass*r j ≤ 8*l := by linarith only [hd',hHi]
  obtain ⟨P,hP,hNear⟩ := hits j hLow hHigh (hMem j hLo hHi)
  change 1 ≤ l at hl
  obtain ⟨hj,hqk,hkp⟩ := price j
    (by linarith only [hLow,Real.rpow_nonneg (zero_le_one.trans hl) (99/100:ℝ)])
    (by linarith only [hHigh,hl])
  let B := if t then P else newtonHitPath F i P τ
  have hB : B = P ∨ ∃ a, |a| ≤ c.hbar⁻¹ ∧ B = newtonHitPath F i P a := by
    cases t
    · exact Or.inr ⟨τ,hτ,rfl⟩
    · exact Or.inl rfl
  obtain ⟨hy,hPy⟩ := broad_position_path F t i τ u P
  obtain ⟨test,applyTest⟩ := hj₁ j hj
  have hqD := mul_le_mul_of_nonneg_right hqk hD
  obtain ⟨hw,hout⟩ := applyTest test t i P hP B hB (hd₀.trans hd) (hy.trans_le hu)
    (hPy.trans_le (hNear.trans hqD)) (hClose.trans hqD) hz hM hO hGrid e
  have finalPrice := mul_le_mul_of_nonneg_right hkp hD
  refine ⟨?_,hout.trans finalPrice⟩
  exact (mul_le_mul_of_nonneg_left hw (pow_nonneg (by unfold r; positivity) 29)).trans
    ((by ring : (r j)^29*(20*((r j)^k)⁻¹*D n) = 20*(r j)^29*((r j)^k)⁻¹*D n).trans_le finalPrice)

end QG.Scalar.Dynamics.Einstein
