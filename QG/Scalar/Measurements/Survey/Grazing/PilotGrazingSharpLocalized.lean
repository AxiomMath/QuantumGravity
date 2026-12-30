import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOnPrior
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSharpRadial
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingEighthScale

/-! Recovery of both odd envelopes at the eighth-order ordinary energy tolerance. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set MeasureTheory ScalarModel ScalarModel.Null Boson Canonical
open Barriers (modes)
open QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel.Stations (frequency)
open Geometry.DifferenceProof (mapValid normCongr)
open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition
open private ordinary_carriers from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinary
open scoped SchwartzMap

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096

/-- For N = t³² the high pass gains 36 inverse powers of t after
a fixed price has been absorbed. The resulting radial amplification
covers 84 divisions. Half the required N⁻⁷ then remains available
for the tails in the two real field slots. -/
theorem pilotGrazingEighthLocalized (c : Constants) (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i)
    {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) {R α : ℝ} (hR : 1 ≤ R) (hα : 0 < α) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ L : ℝ,
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
    let K := κ i * frequency N i
    ∀ y p : Space3, ‖y‖ ≤ R → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    α*(N:ℝ)⁻¹ ≤ ‖grazingCross y p‖^2 →
    ∀ {T : Amp → Amp}, StationRotationMap T → ∀ {g : Amp}, Amplitude g →
    (∀ j : ModeIndex, j.type ≠ .odd → ∀ z : ℝ → ℂ, MemLp z 2 volume →
      pairAmp (BH.mode modes j z) g = 0) →
    ∀ v : Amp, Amplitude v → T g =ᵐ[volume] toAmp c v →
    ∀ H : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s i j, H s i j ∈ U) →
    let m := fun s => pilotGrazingSpectrum N 4 K y p (H s)
    let w := toEnergy c (m false + realMate (m true))
    normAmp (v - fun k => Geometry.radialMeshFibreProjection k (w k)) ≤ L*((Real.sqrt K)⁻¹)^8 →
      PilotGrazingLocalized c 6 V N K y p v := by
  obtain ⟨B,hB,t,ht,scale⟩ := pilotGrazingEighthScale κ hκ
  obtain ⟨U',hU',cut⟩ := pilotGrazingCutBound c hU 4 9
  obtain ⟨M,_,pass⟩ := pilotGrazingPassAt c 284
  obtain ⟨E,hE,radial⟩ := pilotGrazingRadialAt hU' R B M 320 (by decide)
  obtain ⟨W,hW,repair⟩ := pilotGrazingRepairAt hU' hE hR hα hB 84
  have bounded (a : ℕ × ℕ) :
      ∃ C : ℝ, ∀ f ∈ W, schwartzSeminormFamily ℝ Space3 ℂ a f ≤ C := by
    obtain ⟨C,hC⟩ := hW.bddAbove_image
      ((schwartz_withSeminorms ℝ Space3 ℂ).continuous_seminorm a).continuousOn
    exact ⟨C,fun f hf => hC ⟨f,hf,rfl⟩⟩
  choose S hS using bounded
  obtain ⟨V,hV,slots⟩ := pilotGrazingOrdinaryHalf c κ hκ 4 S
  refine ⟨V,hV,fun L => ?_⟩
  filter_upwards [scale L,cut,ht.eventually radial,ht.eventually (pilotGrazingRepairEnergy c hW 84 7 (by decide)),
    slots,ordinary_carriers κ hκ,eventually_gt_atTop (0:ℕ)] with N sizes crop test energy install carriers hN
  intro i hi K y p hy hp hp' cross T hT g hg odd v hv evol H hH m w near
  obtain ⟨ht₁,hn,three,site⟩ := sizes
  obtain ⟨lo,hi',decay⟩ := site i hi
  have hK : 0 < K := (sq_pos_of_pos (Nat.cast_pos.mpr hN)).trans_le (carriers i hi).1
  obtain ⟨G,hG,screen,high,valid,err⟩ :=
    (crop (carriers i hi).1 y p hp hp' H hH v hv).2
  have error := err.trans ((add_le_add_left near _).trans decay)
  let a := fun s => pilotGrazingSpectrum N 4 K y p (G s)
  let u := a false + realMate (a true)
  obtain ⟨P,hP,bound⟩ := pass ht₁ lo
  have hCut := Geometry.boundedReal_congr hP.1 (mapValid hT.1 hg)
    (amplitude_congr evol (mapValid hT.1 hg)) evol
  have hSmall : normAmp (P (T g) - u) ≤ M*((t N)⁻¹)^320 := by
    rw [normCongr (hCut.sub (EventuallyEq.rfl (f := u)))]
    exact bound v u hv valid high error
  have hPT := hP.comp hT
  have defect := test N hn lo hi' y p hy hp G hG screen (P (T g))
    (mapValid hPT.1 hg) (hPT.grazingWeakOdd hg odd) hSmall
  have step (s : Bool) := by
    obtain ⟨symm,trace,div,_⟩ := pilotGrazingSpectrum_radial hN 4 hK y p (G s) (screen s)
    exact repair ht₁ N hn lo hi' y p hy hp hp' cross (G s) (hG s) symm trace div (defect s)
  choose H' Z hFamily hOdd hDiff using step
  have hNear := energy N hn lo y p hp' G H' Z (fun s i j => (hFamily s i j).2)
    hDiff v hv (error.trans three)
  exact install i hi y p hp hp' v hv H' (fun s i j k => hS k _ (hFamily s i j).1) hOdd hNear

private theorem grazing_ninth_le_eighth (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i) (L : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
      let l := Real.sqrt (κ i * frequency N i)
      L*(l⁻¹)^9 ≤ |L| * (l⁻¹)^8 := by
  filter_upwards [ordinary_carriers κ hκ,eventually_gt_atTop (0:ℕ)] with N carriers hN
  intro i hi l
  have hl : 1 ≤ l :=
    Real.one_le_sqrt.mpr ((one_le_pow₀ (Nat.one_le_cast.mpr hN)).trans (carriers i hi).1)
  have hl₀ := inv_nonneg.mpr (zero_le_one.trans hl)
  exact mul_le_mul (le_abs_self L)
    (pow_le_pow_of_le_one hl₀ (inv_le_one_of_one_le₀ hl) (by decide))
    (pow_nonneg hl₀ _) (abs_nonneg _)

/-- Specialize to the earlier ninth-order estimate. -/
theorem pilotGrazingSharpLocalized (c : Constants) (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i)
    {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) {R α : ℝ} (hR : 1 ≤ R) (hα : 0 < α) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ L : ℝ,
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
    let K := κ i * frequency N i
    ∀ y p : Space3, ‖y‖ ≤ R → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    α*(N:ℝ)⁻¹ ≤ ‖grazingCross y p‖^2 →
    ∀ {T : Amp → Amp}, StationRotationMap T → ∀ {g : Amp}, Amplitude g →
    (∀ j : ModeIndex, j.type ≠ .odd → ∀ z : ℝ → ℂ, MemLp z 2 volume →
      pairAmp (BH.mode modes j z) g = 0) →
    ∀ v : Amp, Amplitude v → T g =ᵐ[volume] toAmp c v →
    ∀ H : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s i j, H s i j ∈ U) →
    let m := fun s => pilotGrazingSpectrum N 4 K y p (H s)
    let w := toEnergy c (m false + realMate (m true))
    normAmp (v - fun k => Geometry.radialMeshFibreProjection k (w k)) ≤ L*((Real.sqrt K)⁻¹)^9 →
      PilotGrazingLocalized c 6 V N K y p v := by
  obtain ⟨V,hV,bound⟩ := pilotGrazingEighthLocalized c κ hκ hU hR hα
  refine ⟨V,hV,fun L => ?_⟩
  filter_upwards [bound |L|,grazing_ninth_le_eighth κ hκ L] with N install compare
  intro i hi K y p hy hp hp' cross T hT g hg odd v hv evol H hH m w near
  exact install i hi y p hy hp hp' cross hT hg odd v hv evol H hH (near.trans (compare i hi))

end QG.Scalar.Measurements.Stations
