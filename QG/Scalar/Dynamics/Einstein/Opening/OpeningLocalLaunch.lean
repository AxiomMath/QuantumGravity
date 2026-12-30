import QG.Scalar.Dynamics.Einstein.Opening.OpeningLocalTurn
import QG.Scalar.Dynamics.Einstein.Opening.OpeningPlaneTests
import QG.Scalar.Dynamics.Einstein.Opening.OpeningCountLoad
import QG.Scalar.Dynamics.Einstein.Opening.OpeningJointBand
import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcRotation

/-! Local turn on the full joint column along a finite-plane opening rotation. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Geometry QG.Spectral
open Canonical.RadialDelay (Bump Windows)
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Laboratory
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c} {visible : ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert}

local notation "windowStage" => (fun k : ℕ => W.stage (r k))

/-- The local turn estimate holds on the untruncated incident column
along the opening rotation on a fixed finite plane. -/
theorem opening_local_launch (rotation : NewtonLocalRotation Z D) (g : Bump) (s : Schedule)
    (hidden : ∀ i, Hidden c visible (K i) 1)
    (acts : ∀ i l, visible ≤ l → ∀ m, ActsOnHidden c (outerHiddenBand_measurable c l) m (K i m l))
    (spectators : ∀ i, NewtonRaySpectators c visible (K i))
    (rows : NewtonRaySum Z H) :
    ∃ space₀ : ℕ → ℝ, ∀ space : ℕ → ℝ, space₀ ≤ space →
      ∀ (first : ℕ) {T : Bool → ℕ → Op completedHilbert}
        {U₀ : Unitary completedHilbert completedHilbert} {B : ℝ},
        FromRows c s visible first windowStage K H (nearTest c g space) T 1 B U₀ → 0 < B →
        (∀ i, Raw c visible first windowStage (K i) (H i) 1) →
        (∀ i, ∀ᶠ d : ℝ in atTop,
          NewtonColourRawForm c s visible first windowStage (K i) (H i) (nearTest c g space) d) →
      ∀ {m : ℕ} (z : Fin m → Label) {L b : ℕ → ℝ} {u : ℕ → Label} {f : ℕ → Amp},
        Tendsto L atTop atTop → ∀ hp : ∀ n, 0 < L n, Tendsto b atTop (𝓝 0) →
        (∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n) →
        ∀ ρ > (0 : ℝ), (∀ n, openingRadius W ρ (L n) < b n) →
        (∀ᶠ n in atTop, 1 ≤ (W.stage (L n*(b n)^2/(16*c.mass)) : ℝ)^(23/32 : ℝ) * (b n)^2) →
        MiddleInput b f → OpeningRotation (lateShear c) hp b u (fun n => toEnergy c (f n)) →
        ∀ v : ℕ → completedHilbert.E, JointColumn (completedSectors.jointEnergy c.hbar 1) L v →
        (∀ n, ‖v n‖ ≤ 1) →
        ∀ᶠ n in atTop,
          let w := completedSectors.scaling (L n) (completedSectors.displacement (L n • f n) (v n))
          let R : Unitary completedHilbert completedHilbert := Z.inner.map
          ‖R w - U₀ w‖ ≤ 2 * L n^(-9/10 : ℝ) := by
  obtain ⟨space₀, turn⟩ := opening_local_turn rotation g s hidden acts spectators rows
  refine ⟨space₀, ?_⟩
  intro space hSpace first T U₀ B installed hB raw form m z L b u f hL hp hb hu ρ hρ hRadius
    hStage hInput hRotation v hv hvNorm
  let R : Unitary completedHilbert completedHilbert := Z.inner.map
  have hbPos (n : ℕ) : 0 < b n := (hu n).2.2
  have hZero : subpower atTop L (fun _ => 0) 0 := by
    intro ε hε
    filter_upwards [hL.eventually_ge_atTop (1 : ℝ)] with n hn
    simpa only [abs_zero, zero_add] using Real.rpow_nonneg (zero_le_one.trans hn) ε
  have hFloor : ∀ᶠ n in atTop, (L n)^(-1/10000 : ℝ) ≤ (b n/2)^2 := by
    filter_upwards [opening_floor_prices W hρ hL hZero] with n h
    exact (h (hRadius n)).2.1
  have hSlow : ∀ᶠ n in atTop, L n^(-1/100 : ℝ) ≤ (b n)^2 := by
    filter_upwards [hFloor, hL.eventually_ge_atTop (1 : ℝ)] with n hFloor hLn
    exact (Real.rpow_le_rpow_of_exponent_le hLn (by norm_num)).trans
      (hFloor.trans (by nlinarith only [sq_nonneg (b n)]))
  obtain ⟨J, hJ, hCount⟩ := hInput.count_load c hL hb hbPos hSlow
  let Q (l a : ℝ) (f : Amp) : Prop :=
    l^(-1/100 : ℝ) ≤ a →
    ∀ {A : ℝ}, l^(-1/100 : ℝ) ≤ A → A ≤ 1 →
    Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
    normAmp (weightAmp (labelWeight 65) f) ≤ l^(1/8 : ℝ) →
    (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + l^(-1/100 : ℝ) ≤ A →
    let d := l * normAmp (toEnergy c f)^2
    l^(99/100 : ℝ) ≤ d → d ≤ l → A*l^2 ≤ J*openingSubtractionLoad c W d →
    ∀ {v : completedHilbert.E}, (completedSectors.jointEnergy c.hbar 1).P (Iic (l^(1/8 : ℝ))) v = v →
    ‖v‖ ≤ 1 → (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (l^(1/8 : ℝ)) →
    let w := completedSectors.scaling l (completedSectors.displacement (l • f) v)
    ‖R w - U₀ w‖ ≤ l^(-9/10 : ℝ)
  have hTurn := hRotation.plane_tests z hL hb hu Q (turn space hSpace first installed hB raw form hJ)
  have hMeeting := hRotation.meeting z hb hu
  obtain ⟨M, hM, hSize⟩ := hInput.size 65
  have hLabel : ∀ᶠ n in atTop, normAmp (weightAmp (labelWeight 65) (f n)) ≤ L n^(1/8 : ℝ) := by
    filter_upwards [hSize, hb.eventually_le_const zero_lt_one,
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).comp hL).eventually_ge_atTop M]
      with n hSize hbOne hLarge
    exact (hSize.trans (mul_le_of_le_one_right hM hbOne)).trans hLarge
  let E := completedSectors.jointEnergy c.hbar 1
  let vCut (n : ℕ) := E.P (Iic (L n^(1/8 : ℝ))) (v n)
  obtain ⟨hBandColumn, hBand⟩ := hv.opening_band (completedSectors.joint_nonnegative c.quantum zero_le_one) hL
  obtain ⟨P, hPrice, hGraph⟩ := hBandColumn.price hL 16
  have hMass : 0 < c.mass := reached_prefix_mass_pos
  filter_upwards [hTurn, hMeeting, hCount, hFloor, hStage, hLabel, hBand, hGraph,
    hPrice (1/8) (by norm_num), hb.eventually_le_const (by norm_num : (0 : ℝ) < 1/2),
    hL.eventually_ge_atTop (2 : ℝ)]
    with n applyTurn hNear count hFloor hStage hLabel hBand hGraph hPrice hbHalf hTwo w
  have hLn : 1 ≤ L n := one_le_two.trans hTwo
  let δ := L n * (b n)^2
  let d := L n * normAmp (toEnergy c (f n))^2
  change |d - δ| ≤ δ/1000 at hNear
  obtain ⟨hNearLo, hNearHi⟩ := abs_le.mp hNear
  have hδ : 0 ≤ δ := mul_nonneg (hp n).le (sq_nonneg _)
  have hHalfD : δ/2 ≤ d := by linarith only [hNearLo, hδ]
  have hNominal : δ ≤ L n/4 := by
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hbPos n).le hbHalf 2) (hp n).le).trans_eq
      (by ring)
  have hdHi : d ≤ L n := by linarith only [hNearHi, hNominal, (hp n).le]
  have hBsq : L n^(-1/100 : ℝ) ≤ (b n/2)^2 :=
    (Real.rpow_le_rpow_of_exponent_le hLn (by norm_num)).trans hFloor
  have hBfloor : L n^(-1/100 : ℝ) ≤ b n :=
    hBsq.trans (by nlinarith only [sq_nonneg (b n),
      mul_le_mul_of_nonneg_left hbHalf (hbPos n).le])
  have hdLo : L n^(99/100 : ℝ) ≤ d := calc
    _ = L n * L n^(-1/100 : ℝ) := by
      rw [show (99/100 : ℝ) = -1/100 + 1 by norm_num, Real.rpow_add_one (hp n).ne']
      exact mul_comm _ _
    _ ≤ L n * (b n/2)^2 := mul_le_mul_of_nonneg_left hBsq (hp n).le
    _ ≤ δ/2 := by
      dsimp only [δ]
      nlinarith only [mul_nonneg (hp n).le (sq_nonneg (b n))]
    _ ≤ d := hHalfD
  have hStageArg : L n*(b n)^2/(16*c.mass) ≤ d/(8*c.mass) := calc
    _ = (δ/2)/(8*c.mass) := by dsimp only [δ]; rw [div_div]; ring
    _ ≤ _ := div_le_div_of_nonneg_right hHalfD (by positivity)
  have hStageLoad : 1 ≤ (W.stage (d/(8*c.mass)) : ℝ)^(23/32 : ℝ) * (b n)^2 :=
    hStage.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast W.increasing hStageArg) (by norm_num))
      (sq_nonneg _))
  obtain ⟨A, hALo, hAHi, hMean, hCeil⟩ :=
    count (hInput.valid n) (hInput.weighted n 1)
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) one_le_two)
  have hLoad : A*(L n)^2 ≤ J*openingSubtractionLoad c W d :=
    (Nat.le_ceil _).trans ((le_add_of_nonneg_right zero_le_one).trans (hCeil d hHalfD hStageLoad))
  obtain ⟨hFixed, hCutNorm, _, _, _, _, hCutError⟩ := hBand
  have hCutGraph : E.graphBound 16 (vCut n) (L n^(1/8 : ℝ)) := by
    obtain ⟨y, hy, hyN⟩ := hGraph.2
    refine ⟨y, hy, hyN.trans ?_⟩
    simpa only [abs_of_nonneg hGraph.1, zero_add] using hPrice
  let U := (completedSectors.displacement (L n • f n)).trans (completedSectors.scaling (L n))
  let w' := U (vCut n)
  have hCompare : ‖R w' - U₀ w'‖ ≤ L n^(-9/10 : ℝ) :=
    applyTurn hBfloor hALo hAHi (hInput.valid n) (hInput.weighted n) hLabel
      hMean hdLo hdHi hLoad hFixed (hCutNorm.trans (hvNorm n)) hCutGraph
  have hDiff : ‖w - w'‖ ≤ (L n^8)⁻¹ := by
    change ‖U (v n) - U (vCut n)‖ ≤ _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact hCutError
  have hLeft : ‖R w - R w'‖ ≤ (L n^8)⁻¹ := by rw [← map_sub, LinearIsometryEquiv.norm_map]; exact hDiff
  have hRight : ‖U₀ w' - U₀ w‖ ≤ (L n^8)⁻¹ := by
    rw [norm_sub_rev, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hDiff
  have hTailPrice : 2 * (L n^8)⁻¹ ≤ L n^(-9/10 : ℝ) := calc
    _ ≤ L n * (L n^8)⁻¹ := mul_le_mul_of_nonneg_right hTwo (by positivity)
    _ = L n^(-7 : ℝ) := by
      rw [show (-7 : ℝ) = -(8:ℝ)+1 by norm_num, Real.rpow_add_one (hp n).ne',
        Real.rpow_neg (hp n).le, ← Real.rpow_natCast (L n) 8]
      norm_num [mul_comm]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hLn (by norm_num)
  change ‖R w - U₀ w‖ ≤ _
  calc
    _ ≤ (‖R w - R w'‖ + ‖R w' - U₀ w'‖) + ‖U₀ w' - U₀ w‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ (U₀ w') _).trans
        (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (R w') _) le_rfl)
    _ ≤ ((L n^8)⁻¹ + L n^(-9/10 : ℝ)) + (L n^8)⁻¹ :=
      add_le_add (add_le_add hLeft hCompare) hRight
    _ ≤ _ := by linarith only [hTailPrice]

end QG.Scalar.Dynamics.Einstein
