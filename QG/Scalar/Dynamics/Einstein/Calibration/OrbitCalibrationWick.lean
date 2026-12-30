import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCore

/-! The moving expansion of a measured seven-leg calibration row.
The scalar and ordinary direction come from the actual pairing. The
same polynomial acts behind either of the two left multipliers. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open private BandKernel.pairedPrice from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDyadPrice
open scoped Classical InnerProductSpace ComplexConjugate
set_option maxRecDepth 8192
open private high_raw_band_mono from QG.Scalar.Fields.Newton.Spin.HighRawStage
open private high_shell_continuous from QG.Scalar.Fields.Newton.Spin.HighPairedJet

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {j j' d : ℕ} {start D : ℝ}

local notation "S" => completedSectors
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

/-- The stage price is fixed before choosing the two scales and the
moving label. The auxiliary energy cap only bounds the spin coefficients. -/
theorem orbit_calibration_wick (P : BandKernel c j)
    (hAnn : unitBand j ⊆ trialPhysicalAnnulus c j' 1) :
    let M := ((j:ℝ)+1)^34
    ∃ D : ℕ → ℝ, (∀ p, 7 ≤ D p) ∧
      ∀ {L r : ℝ}, 1 ≤ L → 1 ≤ r → L/r ≤ M → (L/r)⁻¹ ≤ M →
      ∀ {f : ℝ → Amp}, (∀ s, Amplitude (f s)) →
        (∀ s m, Amplitude (weightAmp (labelWeight m) (f s))) →
        Continuous (fun s => ampLp (f s)) → (∀ s, Amplitude (toEnergy c (f s))) →
        (∀ s, normAmp (toEnergy c (f s))^2 ≤ 1) →
      ∃ A : ℕ → ℝ → EndJ,
        (∀ q, HighSpinBand S c q (D 0) (D 0) (A q)) ∧
        (∀ q > 7, ∀ s, A q s = 0) ∧ ∀ s,
          let t := orbitCalibrationValue P L r
          let V := (completedSectors.displacement (L • f s)).trans (completedSectors.scaling L)
          |t (f s)| ≤ D 0 ∧ A 0 s = (t (f s):ℂ) • 1 ∧
          (∃ g : Amp, NewtonJetLine S (f s) t g (A 1 s) (D 321) ∧
            ∀ p, normAmp (weightAmp (labelWeight p) g) ≤ D p) ∧
          ∀ G Z, OrbitSpinProjection c r j' (orbitCalibrationSpin P) G Z →
            ∀ v : Core, G (Z (V v.val)) =
              G (V ((∑ q ∈ Finset.range 8, ((L⁻¹:ℝ):ℂ)^q • A q s) v).val) := by
  intro M
  let U := orbitCalibrationSpin P
  have hm : 1 ≤ P.o+2 := by omega
  have hn : 1 ≤ P.i+2 := by omega
  have hN : P.o+2+(P.i+2) = 7 := by have := P.degree; omega
  have hSupp (a b) {z} (hz : P.K a b z ≠ 0) :
      (∀ i, z.1 i ∈ trialPhysicalAnnulus c j' 1) ∧ (∀ i, z.2 i ∈ trialPhysicalAnnulus c j' 1) :=
    ⟨fun i => hAnn ((P.support a b hz).1 i), fun i => hAnn ((P.support a b hz).2 i)⟩
  have hM : 1 ≤ M := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  let a := M/c.mass
  have ha : 0 < a := div_pos (zero_lt_one.trans_le hM) hMass
  obtain ⟨F,hF,first⟩ := high_spin_first S c j' hM
  obtain ⟨H,hH,sandwich⟩ := high_spin_moving_sandwich c j' (P.o+2) (P.i+2) ha
  choose d hd G hG get using fun l k => high_spin_coefficient S c j' l k hM
  let price := fun l k => G l k * (H*‖U‖)
  have hH₀ := zero_le_one.trans hH
  have hp (l k) : 0 ≤ price l k := mul_nonneg (hG l k) (mul_nonneg hH₀ (norm_nonneg _))
  obtain ⟨b,_,Y,_,collect⟩ := high_spin_degree S c (P.o+2) (P.i+2) d price hd hp
  let C := max (max 7 b) (max Y (2*(H*‖U‖)))
  let D := fun p => max C (F p * (H*‖U‖ + H*‖U‖))
  have hC (p) : C ≤ D p := le_max_left _ _
  have hD (p) : 7 ≤ D p := (le_max_left _ _).trans ((le_max_left _ _).trans (hC p))
  have hb : b ≤ D 0 := (le_max_right _ _).trans ((le_max_left _ _).trans (hC 0))
  have hY : Y ≤ D 0 := (le_max_left _ _).trans ((le_max_right _ _).trans (hC 0))
  have hValue : 2*(H*‖U‖) ≤ D 0 :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hC 0))
  refine ⟨D,hD,?_⟩
  intro L r hL hr hu₁ hu₂ f hf hw hc he hUpper
  have hL₀ := zero_lt_one.trans_le hL
  have hr₀ := zero_lt_one.trans_le hr
  have hu := div_pos hL₀ hr₀
  have hu₃ : 1 ≤ L/r*M := by
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ hu).mp hu₂
  let y := fun s => newtonShellLabel (f s) L r
  have hShell (s) := newton_shell_label_spec hL₀ hr₀ (hf s) (he s)
  have hy (s) : Amplitude (y s) := (hShell s).1
  have hE (s) : Amplitude (toEnergy c (y s)) := (hShell s).2.1
  have hBudget (s) : normAmp (toEnergy c (y s))^2 ≤ 4*c.mass*a := by
    rw [(hShell s).2.2,mul_assoc,show c.mass*a = M from mul_div_cancel₀ _ hMass.ne']
    exact (mul_le_of_le_one_right hu.le (hUpper s)).trans
      (hu₁.trans (le_mul_of_one_le_left (zero_le_one.trans hM) (by norm_num)))
  obtain ⟨A,hAc,hA,expand⟩ := sandwich hy (high_shell_continuous hf hc hu) hE hBudget U
  let T := fun l k => (get l k hu hu₁ hu₃ (A l k) (hAc l k)).choose
  have spec (l k : ℕ) := (get l k hu hu₁ hu₃ (A l k) (hAc l k)).choose_spec
  let Dq := fun q s => ∑ z ∈ newtonSpinDegree (P.o+2) (P.i+2) q, T z.1 z.2 s
  have hT (l k) : HighSpinBand S c (l+k) (d l k) (price l k) (T l k) := by
    refine ⟨(spec l k).1,fun s => ((spec l k).2 s).1,?_⟩
    intro s E hEq u hu₀ v hv
    obtain ⟨hCap,hNorm⟩ := ((spec l k).2 s).2.1 E hEq u hu₀ v hv
    have pay : G l k * ‖A l k s‖ ≤ price l k :=
      mul_le_mul_of_nonneg_left (hA l k s) (hG l k)
    exact ⟨hCap,hNorm.trans (by gcongr)⟩
  have hBand (q) : HighSpinBand S c q (D 0) (D 0) (Dq q) :=
    high_raw_band_mono (collect T hT q) hb hY
  refine ⟨Dq,hBand,?_,?_⟩
  · intro q hq s
    have hEmpty : newtonSpinDegree (P.o+2) (P.i+2) q = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hl,hk,hql⟩ := (newtonSpinDegree_mem _ _ _ _).mp hz
      omega
    simp only [Dq,hEmpty,Finset.sum_empty]
  intro s t V
  refine ⟨?_,?_,?_,?_⟩
  · have hZero := orbit_spin_zero_bound
      (newton_indicator_amp (trialPhysicalAnnulus_measurable c j' 1) (dilate_valid hu (hf s)))
      (A 0 0 s)
    rw [(expand s (dilate_valid hu (hf s)) (dilate_valid hu (hf s))).1] at hZero
    unfold t orbitCalibrationValue
    rw [newton_spin_centre c j' (width_pos j).le P.measurable P.bound P.radius hSupp hu (hf s)]
    exact hZero.trans ((mul_le_mul_of_nonneg_left (hA 0 0 s) (by norm_num)).trans hValue)
  · simp only [Dq,newtonSpinDegree_zero,Finset.sum_singleton]
    rw [show T 0 0 s = _ from ((spec 0 0).2 s).2.2.2 rfl (hf s)]
    dsimp only
    rw [(expand s (dilate_valid hu (hf s)) (dilate_valid hu (hf s))).1]
    exact congrArg (fun b : ℝ => (b:ℂ) • (1 : Module.End ℂ (movingEnergyCore J)))
      (newton_spin_centre c j' (width_pos j).le P.measurable P.bound P.radius hSupp hu (hf s)).symm
  · let B := fun l k => A l k s
    obtain ⟨g,hLine,hLabels⟩ := first hm hn hu hu₁ hu₂ B (f s) t (Dq 1 s)
      ((hBand 1).symmetric s) (by
        intro g z hg hz v hv
        simp only [Dq,newtonSpinDegree_one hm hn,Finset.sum_insert
          (by decide : (1,0) ∉ ({(0,1)} : Finset (ℕ × ℕ))), Finset.sum_singleton,
          LinearMap.add_apply, Submodule.coe_add, inner_add_right]
        exact ((congrArg₂ (· + ·) (((spec 1 0).2 s).2.2.1 hg hz v hv)
          (((spec 0 1).2 s).2.2.1 hg hz v hv))).trans (by simp only [Nat.add_zero, Nat.zero_add,
            pow_one, ← add_mul, ← mul_add, B])) (by
        intro g hg u
        exact (newton_spin_diagonal c j' (width_pos j).le P.measurable P.bound P.radius hSupp hu (hf s) hg u).trans
          (congrArg (fun z : ℂ => 2 * z.re) ((expand s (dilate_valid hu hg)
            (dilate_valid hu hg)).2 (u*(L/r)))))
    have hPrice (p) : F p * (‖B 1 0‖ + ‖B 0 1‖) ≤ D p :=
      (mul_le_mul_of_nonneg_left (add_le_add (hA 1 0 s) (hA 0 1 s)) (hF p)).trans (le_max_right _ _)
    exact ⟨g,hLine.mono (hPrice 321),fun p => (hLabels p).trans (hPrice p)⟩
  · intro G Z project
    have hOne : 1 ≤ D 0 := (by norm_num : (1:ℝ) ≤ 7).trans (hD 0)
    apply orbit_spin_project_core c V G Z _
      (high_spin_polynomial S c 7 hOne (zero_le_one.trans hOne) Dq hBand s _)
    rw [← hN]
    exact newton_spin_evaluation S c j' U hL₀ hr₀ (hf s) (hw s) G Z
      (fun l k => A l k s) (fun l k => T l k s) project
      (fun hf₁ hf₂ => (expand s (dilate_valid hu hf₁) (dilate_valid hu hf₂)).2 r⁻¹)
      (fun l k => ((spec l k).2 s).2.2.1)

end QG.Scalar.Dynamics.Einstein
