import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadJointSupport
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadPassage
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointEvolution
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadTransport
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadDates

/-! The uniform norm comparison from the derivative on the signed arc. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {c : Constants}

set_option quotPrecheck false in
local notation "Joint" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Joint
local notation "Auto" => Unitary completedHilbert completedHilbert

/-- The common joint core gives a uniform comparison at a finite
incident graph order after integrating over the signed interval. -/
theorem high_arc_price {L : ℕ → ℝ} {t : ℝ}
    {A : ℕ → ℝ → Module.End ℂ CoreJ} {U V : ℕ → ℝ → ℝ → Auto}
    (hL : Tendsto L atTop atTop) (hV : BroadJointFlow Joint L t (-1/c.hbar) A V)
    (hF : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ r s : ℕ → ℝ,
      (∀ n, r n ∈ uIcc 0 t) → (∀ n, s n ∈ uIcc 0 t) →
      BroadTransport (base c) (L ∘ φ) (fun n => V (φ n) (r n) (s n)))
    (hU : ∀ᶠ n in atTop, ∀ r v, U n r r v = v)
    (hd : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ q : ℕ → ℝ,
      (∀ n, q n ∈ uIcc 0 t) → ∀ (R D : ℕ → ℝ) (v z : ℕ → CoreJ),
      BroadInputs (base c) (L ∘ φ) R D (fun n => (z n).1) →
      (∀ᶠ n in atTop, V (φ n) 0 (q n) (v n).1 = (z n).1 ∧
        HasDerivAt (fun u => V (φ n) 0 u (v n).1)
          ((Complex.I * ((-1/c.hbar:ℝ):ℂ)) • (A (φ n) (q n) (z n)).1) (q n)) →
      ∀ ξ > (0 : ℝ), ∀ᶠ n in atTop, ∃ d : completedHilbert.E,
        HasDerivAt (fun u => U (φ n) u t (V (φ n) 0 u (v n).1)) d (q n) ∧
        ‖d‖ ≤ (L (φ n))^(-1+ξ:ℝ)*(R n)^(3/2:ℝ)*D n) :
    BroadComparison (base c) L (fun n => U n 0 t) (fun n => V n 0 t) := by
  have hExit : BroadTransport (base c) L (fun n => V n 0 t) :=
    hF id tendsto_id (fun _ => 0) (fun _ => t) (fun _ => left_mem_uIcc) (fun _ => right_mem_uIcc)
  apply broad_comparison_joint hL hExit
  intro φ hφ R D v hInput _ hDomain ξ hξ
  let w (n : ℕ) : CoreJ := ⟨(v n).1, (broad_joint_core_iff completedSectors c (v n).1).mpr
    ⟨(v n).2, (Submodule.mem_iInf _).mpr (hDomain n)⟩⟩
  let f (n : ℕ) (u : ℝ) := U (φ n) u t (V (φ n) 0 u (w n).1)
  let price (n : ℕ) := (L (φ n))^(-1+ξ:ℝ)*(R n)^(3/2:ℝ)*D n
  have hScale := hL.comp hφ
  have hHalf := half_pos hξ
  have step (q : ℕ → ℝ) (hq : ∀ n, q n ∈ uIcc 0 t) :
      ∀ᶠ n in atTop, HasDerivAt (f n) (deriv (f n) (q n)) (q n) ∧
        ‖deriv (f n) (q n)‖ ≤ price n := by
    let track (n : ℕ) (z : CoreJ) := V (φ n) 0 (q n) (w n).1 = z.1 ∧
      HasDerivAt (fun u => V (φ n) 0 u (w n).1)
        ((Complex.I * ((-1/c.hbar:ℝ):ℂ)) • (A (φ n) (q n) z).1) (q n)
    have hTrack : ∀ᶠ n in atTop, ∃ z, track n z :=
      (hφ.eventually hV.orbit).mono fun n hn => hn.2.2 0 (q n) (hq n) (w n)
    choose! z hz using fun n (hn : ∃ z, track n z) => hn
    have hTrack := hTrack.mono hz
    have hTransport := hInput.transport hScale
      (hF φ hφ (fun _ => 0) q (fun _ => left_mem_uIcc) hq) hHalf
    let D' (n : ℕ) := (L (φ n))^(ξ/2)*D n
    have hInputs : BroadInputs (base c) (L ∘ φ) R D' (fun n => (z n).1) := by
      refine ⟨(hTransport.1.and hTrack).mono ?_, fun m => ((hTransport.2 m).and hTrack).mono ?_⟩
      · intro n ⟨hBound, hDate⟩
        refine ⟨hBound.1, hBound.2.1, ?_⟩
        exact (congrArg (fun x : completedHilbert.E => ‖x‖ ≤ D' n) hDate.1).mp hBound.2.2
      · intro n ⟨hBound, hDate⟩
        exact (congrArg (fun x : completedHilbert.E =>
          (base c).F.energy.graphBound m x (2 * D' n * R n^m)) hDate.1).mp hBound
    filter_upwards [hd φ hφ q hq R D' w z hInputs hTrack (ξ/2) hHalf,
      hScale.eventually_gt_atTop 0] with n hBound hPos
    change 0 < L (φ n) at hPos
    obtain ⟨d, hDerivative, hNorm⟩ := hBound
    have hDerivative' : HasDerivAt (f n) d (q n) := hDerivative
    rw [hDerivative'.deriv]
    refine ⟨hDerivative', hNorm.trans_eq ?_⟩
    dsimp only [D', price]
    calc
      _ = ((L (φ n))^(-1+ξ/2:ℝ)*(L (φ n))^(ξ/2))*(R n)^(3/2:ℝ)*D n := by ring
      _ = _ := by rw [← Real.rpow_add hPos, show -1+ξ/2+ξ/2 = -1+ξ by ring]
  have hDerivatives := broad_dates_all (t := t)
    (p := fun n q => HasDerivAt (f n) (deriv (f n) q) q)
    (fun q hq => (step q hq).mono fun _ hn => hn.1)
  have hIntegrated := broad_dates_bound (H := completedHilbert)
    (r := fun _ => t) (s := fun _ => 0) (fun _ => right_mem_uIcc) (fun _ => left_mem_uIcc)
    hDerivatives (fun _ => (1 : Op completedHilbert)) (M := price)
    (fun q hq => (step q hq).mono fun _ hn => hn.2)
  have hGain := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/100)).comp hScale).eventually_ge_atTop |t|
  filter_upwards [hIntegrated, hφ.eventually hU, hφ.eventually hV.orbit,
    hScale.eventually_gt_atTop 0, hInput.1, hGain]
    with n hIntegrated hIdentity hOrbit hPos hIn hGain
  change 0 < L (φ n) at hPos
  change ‖f n 0 - f n t‖ ≤ |t| * price n at hIntegrated
  dsimp only [f] at hIntegrated
  rw [hOrbit.1 0, hIdentity t] at hIntegrated
  have hPrice₀ : 0 ≤ price n := mul_nonneg (mul_nonneg (Real.rpow_nonneg hPos.le _)
    (Real.rpow_nonneg (zero_le_one.trans hIn.1) _)) ((norm_nonneg _).trans hIn.2.2)
  calc
    _ ≤ |t| * price n := hIntegrated
    _ ≤ (L (φ n))^(7/100:ℝ) * price n := mul_le_mul_of_nonneg_right hGain hPrice₀
    _ = _ := by
      dsimp only [price]
      rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hPos,
        show (7/100:ℝ)+(-1+ξ) = -93/100+ξ by ring]

end QG.Scalar.Fields
