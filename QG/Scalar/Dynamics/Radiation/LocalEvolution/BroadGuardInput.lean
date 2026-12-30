import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadLabPosition
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadGuardScales

/-! Body, visible energy and square tests for the simultaneous laboratory support. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_energy)
open Canonical.RadialDelay (legEnergy)

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

open private radialDyad_strictMono from QG.Scalar.Integration.Operations.DyadicStageSelection

/-- Transfer a dyad threshold and an energy threshold together, before
choosing the input sequence and meeting dyads. -/
theorem broad_meeting_late (c : Constants) {P : ℕ → Prop} {T : ℝ → Prop}
    (hP : ∀ᶠ j in atTop, P j) (hT : ∀ᶠ d in atTop, T d) :
    ∀ᶠ l : ℝ in atTop, ∀ {d : ℝ}, l^(99/100:ℝ)/4 ≤ d →
      T d ∧ ∀ j, d/8 ≤ c.mass*r j → P j := by
  obtain ⟨j₁,hj₁⟩ := eventually_atTop.mp hP
  obtain ⟨d₁,hd₁⟩ := eventually_atTop.mp hT
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have top := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99/100)
  filter_upwards [top.eventually_ge_atTop (4*d₁),
    top.eventually_ge_atTop (32*(c.mass*r j₁))] with l hl hj
  intro d hd
  refine ⟨hd₁ d (by linarith only [hd,hl]),fun j hLo => hj₁ j ?_⟩
  apply radialDyad_strictMono.le_iff_le.mp
  apply (mul_le_mul_iff_right₀ hm).mp
  linarith only [hd,hj,hLo]

theorem BroadSoftBand.energy {l d : ℝ} {v : completedHilbert.E}
    (h : BroadSoftBand c W l d v) : (base c).F.energy.P (newtonColourBand d 3) v = v := by
  apply completedSectors.ext
  intro m
  filter_upwards [(broad_wave_energy c
    (show MeasurableSet (newtonColourBand d 3) from measurableSet_Icc)).2 v m,h m]
    with k hw hv
  by_cases he : (freeTotal c.hbar k).1 ∈ newtonColourBand d 3
  · exact hw.1 he
  · exact (hw.2 he).trans (not_ne_iff.mp fun hn => he (hv hn).1).symm

/-- The two input projections fix each finite cut of this support at
every meeting radius, as well as the unrestricted column. -/
theorem broad_soft_guards (c : Constants) {W : Windows} (hW : TrialOnsets W) (visible : ℕ) :
    let stage := fun l => W.stage (r l)
    ∀ᶠ l : ℝ in atTop, ∀ {d : ℝ}, l^(99/100:ℝ)/4 ≤ d → d ≤ 2*l →
      ∀ j, d/8 ≤ c.mass*r j → c.mass*r j ≤ 8*d →
      ∀ {v}, BroadSoftBand c W l d v →
        middle c visible stage j v = v ∧
        outerSubtractionProjection completedSectors c visible (r j) ((stage j:ℝ)^(-3/4:ℝ)) v = v := by
  intro stage
  filter_upwards [broad_meeting_late c (broad_visible_middle c visible stage)
      (eventually_gt_atTop (0:ℝ)),broad_guard_scales c hW 0,broad_body_band c]
    with l late scales body d hd hd' j hLo hHi v hv
  obtain ⟨hd₀,tests⟩ := late hd
  obtain ⟨_,hLeg,hBody⟩ := body hd hd' hLo hHi
  have hSq := (scales hd hd' hLo hHi).1
  suffices h : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
      Body.energy c k ∈ Icc (r j/16) (16*r j) ∧
      r j/32 ≤ rareReturn_outerVisibleEnergy c (((r j)^3)⁻¹) k ∧
      (∀ i, frequency c (k i) ≤ (Real.sqrt (r j))⁻¹) ∧
      (stage j:ℝ)^(-3/4:ℝ) < ∑ i, frequency c (k i)^2 from
    ⟨(tests j hLo h).2.1,(tests j hLo h).1⟩
  intro m
  filter_upwards [hv m] with k hk hne
  obtain ⟨he,hlegs,hhidden,hsq⟩ := hk hne
  obtain ⟨hE,hV,hPrice⟩ := hBody k (newton_colour_mono hd₀ (by norm_num : (3:ℝ) ≤ 4) he)
  refine ⟨hE,hPrice (hV hhidden),fun i => hLeg _ (hlegs i),hSq.trans_le ?_⟩
  exact (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 8)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hsq.le

end QG.Scalar.Dynamics.Radiation
