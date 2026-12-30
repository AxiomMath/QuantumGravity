import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellHardSupport
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellHardConversionWidth
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellHardConversionUniform
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionOutside

/-! The installed conversion on the same hard shell, with a fixed transfer width. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral QG.Canonical.BodyPlacement
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSpeciesBlocks QG.Scalar.Integration.RegisteredSpeciesCompression

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private impulse_housing_eq from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalSpin
open private conversion_energy_outside_commutes from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionHard
open private conversion_hardGroup_ignores conversion_maxTT_ignores from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionShell
open private speciesBand_ceiling from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPosition
open private impulse_shell_projection_norm from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseShell

private theorem shell_hard_conversion_energy_ignores (c : Constants) (T : ℝ) :
    SharpConversionIgnores (shellHardEnergyObservable c T) c T := by
  intro d n p x hp
  let e : Fin n ↪ Fin (d+n) := ⟨Fin.natAdd d, Fin.natAdd_injective n d⟩
  have hK : (Removal.join p x).1 ∘ e = x.1 := by
    funext i
    exact Fin.append_right _ _ i
  have hCover (i : Fin (d+n)) (hi : T < frequency c ((Removal.join p x).1 i)) : ∃ j, e j = i := by
    induction i using Fin.addCases with
    | left j =>
      have hj : T < frequency c (p.1 j) := by simpa only [Removal.join, Fin.append_left] using hi
      exact ((not_lt_of_ge (hp j)) hj).elim
    | right j => exact ⟨j, rfl⟩
  simpa only [shellHardEnergyObservable, hK] using
    shell_hard_energy_equiv c T e (Removal.join p x).1 hCover

variable {D : PairDyads} {c : Constants} {s : Schedule} {stage : ℕ → ℕ}
    {a : ℝ} {ha : 0 < a} {B : ℝ} {first : ℕ} {V : Unitary completedHilbert completedHilbert}

/-- The physical isolated-band position supplier and compressed generator
norm budget suffice. The cut and its floor are common to all high TT events. -/
theorem sharp_shift_shell_hard_conversion
    (A : ∀ j, Op (bandSpace c (speciesBand c j))) (hA : ∀ j, IsSelfAdjoint (A j))
    (h : Installed D c s stage ha (speciesLift c A) B first V) (hB : 0 < B)
    {bPos G M C C₀ θ θ' N : ℝ} (hbPos : 0 ≤ bPos) (hG : 0 ≤ G)
    (hC : 1 ≤ C) (hC₀ : 1 ≤ C₀) (hM : c.mass*(C+1) ≤ M)
    (hEnergy : SharpSpeciesPositionEnergy A first bPos)
    (hNorm : ∀ᶠ d : ℝ in atTop, ∀ j,
      ((rareReturn_outerDyadicSlab B j ∩ Iic (2 * (M*d))).Nonempty →
        ‖Kslab D c s stage ha (speciesLift c A) B first j‖ ≤ G * d ^ (1 / 16 : ℝ)) ∧
      ((rareReturn_outerDyadicBoundaryWindow B j ∩ Iic (2 * (M*d))).Nonempty →
        ‖Kfull D c s stage ha (speciesLift c A) B first j‖ ≤ G * d ^ (1 / 16 : ℝ) ∧
        ‖Kdiag D c s stage ha (speciesLift c A) B first j‖ ≤ G * d ^ (1 / 16 : ℝ)))
    (hθ : 0 < θ) (hθGap : θ < θ') (hθ' : θ' < 1/10000) (_ : 0 ≤ N) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop,
      ∀ v : completedHilbert.E, Supported (base c) v (fun _ k σ => ShiftHardShell c C C₀ d θ' k σ) →
      ∀ sign : Bool, ∃ y : completedHilbert.E,
        ‖y‖ ≤ ‖v‖ ∧ ‖(if sign then V else V.symm) v - y‖ ≤ K*d^(-N)*‖v‖ ∧
        Supported (base c) y (fun _ k σ => ShiftHardShell c C C₀ d θ k σ) ∧
        ∀ {I : Set ℝ}, MeasurableSet I →
          I ⊆ Ioi (max (c.length*(6*a)) ((r first)^(-(1/2) : ℝ))) →
          ∀ p : Prop, Supported (base c) v (fun _ k σ => ResponseMaxTTIn c I k σ ↔ p) →
            Supported (base c) y (fun _ k σ => ResponseMaxTTIn c I k σ ↔ p) := by
  let F := c.length*(6*a)
  let P := (r first)^(-(1/2) : ℝ)
  let E := (base c).F.energy
  let p := 1-(θ+θ')/2
  let q := (p+(1-θ))/2
  have hp : 1/3 < p := by dsimp only [p]; linarith
  have hIn : 1-θ' < p := by dsimp only [p]; linarith
  have hpq : p < q := by dsimp only [p, q]; linarith
  have hOut : q < 1-θ := by dsimp only [p, q]; linarith
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hM₀ : 0 < M := (mul_pos hm (by linarith)).trans_le hM
  have hF₀ : 0 ≤ F := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hb : 0 ≤ 2*bPos+c.mass*(3*F) := by positivity
  have hS : housingSectors (base c) = completedSectors := impulse_housing_eq _ _ rfl
  have hTail := shell_hard_conversion_uniform_outside h hB (speciesLift_self A hA)
    hb hG hM₀ hNorm hp hpq ⌈N⌉₊
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (40*C₀*max F P), hTail,
    shell_impulse_eventual_rpow_le (A := c.mass) (B := 1) hIn zero_lt_one,
    shell_impulse_eventual_rpow_le (A := 1) (B := c.mass) hOut hm] with d hd hdT hTail hInput hOutput
  simp only [one_mul] at hInput hOutput
  intro v hv sign
  let T := impulseHardThreshold C₀ d
  let X := impulseHardOutsideEnergy completedSectors c T
  let Q := X.P (Iic (c.mass*d^(1-θ)))
  let Z := if sign then V else V.symm
  have hT : max F P ≤ T := (le_div_iff₀ (by positivity [zero_lt_one.trans_le hC₀])).mpr (by
    calc max F P*(40*C₀) = 40*C₀*max F P := by ring
         _ ≤ d := hdT)
  have hFT := (le_max_left F P).trans hT
  have hPT := (le_max_right F P).trans hT
  have hvE : E.P (Iic (M*d)) v = v := by
    apply (shell_impulse_mask_fixed (x := base c) completedSectors rfl
      (E.P (Iic (M*d))) (fun _ k => c.mass*Body.energy c k ∈ Iic (M*d)) v
      (shell_impulse_total_mask (x := base c) measurableSet_Iic v)).mpr
    intro n
    refine (hv n).mono fun k hk σ hNZ => ?_
    exact (mul_le_mul_of_nonneg_left (shell_hard_total hd (hθ.trans hθGap).le (hk σ hNZ)).2 hm.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hM (zero_le_one.trans hd))
  have hvX : X.P (Iic (d^p)) v = v := by
    rw [show X = impulseHardOutsideEnergy (housingSectors (base c)) c T by rw [hS]; rfl]
    apply (shell_colour_outside_fixed (x := base c) measurableSet_Ioi measurableSet_Iic v).mpr
    exact fun n => (hv n).mono fun _ hk σ hNZ => (mul_le_mul_of_nonneg_left (hk σ hNZ).2.2 hm.le).trans hInput
  have hTransfer := sharp_conversion_compressed_transfer D c s stage ha (speciesLift c A) hB first T bPos
    (c.mass*(3*F)) (sharp_position_species_transfer A hPT hEnergy)
    (fun j _ => shell_hard_conversion_stage_transfer D ha (le_refl F) hFT (r j))
  have hBoth := hTail X (conversion_energy_outside_commutes c T) hTransfer v hvE hvX
  have hTail' : ‖Z v-X.P (Iic (d^q)) (Z v)‖ ≤ 1/d^(⌈N⌉₊ : ℕ)*‖v‖ := by
    cases sign
    · exact hBoth.2
    · exact hBoth.1
  have hRate : 1/d^(⌈N⌉₊ : ℕ) ≤ d^(-N) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (zero_le_one.trans hd)]
    exact Real.rpow_le_rpow_of_exponent_le hd (neg_le_neg (Nat.le_ceil N))
  have hError : ‖Z v-Q (Z v)‖ ≤ d^(-N)*‖v‖ := by
    rw [show ‖Z v-Q (Z v)‖ = ‖X.P (Ioi (c.mass*d^(1-θ))) (Z v)‖ by
      rw [shell_impulse_projection_error X measurableSet_Iic, compl_Iic]]
    rw [shell_impulse_projection_error X measurableSet_Iic, compl_Iic] at hTail'
    exact ((shell_impulse_projection_mono X measurableSet_Ioi measurableSet_Ioi
      (fun (e : ℝ) (he : c.mass*d^(1-θ) < e) => hOutput.trans_lt he) (Z v)).trans hTail').trans
        (mul_le_mul_of_nonneg_right hRate (norm_nonneg _))
  have hComm {Y : Type} [MeasurableSpace Y] (O : SpinShellObservable Y) {F' : Set Y}
      (hF' : MeasurableSet F') (J : ℝ) (hJ : F ≤ J)
      (hIgnore : SharpConversionIgnores O c J)
      (hPos : ∀ j ≥ first, Commute ((O.spectral completedSectors).P F') (speciesLift c A j)) :
      Function.Commute ((O.spectral (housingSectors (base c))).P F') Z := by
    rw [hS]
    obtain ⟨h₁,h₂⟩ := sharp_conversion_installed_spin_commutes h hB (speciesLift_self A hA) O hF' hPos
      (fun j _ => sharp_conversion_stage_commutes D ha hJ (r j) O hIgnore hF')
    cases sign
    · exact h₂
    · exact h₁
  have hKeep := shell_hard_projected (x := base c) (T := T) (θ := θ) rfl Z v
    (fun J hJ => hComm _ hJ T hFT (conversion_hardGroup_ignores c T)
      (fun j hj => sharp_position_species_hard_event hj A hPT hJ))
    (fun J hJ => hComm _ hJ T hFT (shell_hard_conversion_energy_ignores c T)
      (fun j hj => sharp_position_band_event (speciesBand_measurable c j) (A j) (shellHardEnergyObservable c T)
        (fun {n m l} e k σ _ hBand => by
          let j : Fin m ↪ Fin n := Function.Embedding.inl.trans e.toEmbedding
          apply shell_hard_energy_equiv c T j k
          intro i hi
          cases hi' : e.symm i with
          | inl k => exact ⟨k, (congrArg e hi').symm.trans (e.apply_symm_apply i)⟩
          | inr k =>
            have he : e (.inr k) = i := (congrArg e hi').symm.trans (e.apply_symm_apply i)
            exact (not_le_of_gt hi (he ▸ speciesBand_ceiling hj hPT (hBand k))).elim) hJ)) hv
  rw [hS] at hKeep
  refine ⟨Q (Z v), (impulse_shell_projection_norm _ measurableSet_Iic _).trans_eq (Z.norm_map v),
    by simpa only [one_mul] using hError, hKeep, ?_⟩
  intro I hI hAbove truth hvTT
  let O := impulseMaxTTObservable c I hI
  have hTT (J : Set Prop) (hJ : MeasurableSet J) :
      Function.Commute ((O.spectral (housingSectors (base c))).P J) Z :=
    hComm O hJ F le_rfl (conversion_maxTT_ignores c hI (fun _ he => (le_max_left F P).trans_lt (hAbove he)))
      (fun j hj => sharp_position_species_tt_event hj A (le_refl P) hI
        (fun _ he => (le_max_right F P).trans_lt (hAbove he)) hJ)
  have hSupp := shell_hard_projected_event (x := base c) (T := T) (b := c.mass*d^(1-θ))
    O Z (measurableSet_singleton truth) v hTT (fun n => (hvTT n).mono fun _ hk σ hNZ => propext (hk σ hNZ))
  rw [hS] at hSupp
  exact fun n => (hSupp n).mono fun _ hk σ hNZ => Iff.of_eq (hk σ hNZ)

end QG.Scalar.Dynamics.Radiation
