import QG.Scalar.Laboratory.Communication.Controllers.TrajectoryBounds
import QG.Scalar.Laboratory.Communication.Offers.PilotOffer
import QG.Scalar.Laboratory.Communication.Offers.FlagCosts
import QG.Scalar.Laboratory.Communication.Offers.PilotDeficit
import QG.Scalar.Laboratory.Communication.Offers.PilotDeficitSum
import QG.Scalar.Laboratory.Communication.Offers.ScaledCentre
import QG.Scalar.Laboratory.Communication.Controllers.Demodulation

/-! The outgoing physical centre error retaining both actual flags. -/

noncomputable section

open Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory.PresetTable

open ScalarModel Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Program centres pilotShift)
open private flaggedColumn_square_sum from QG.Scalar.Laboratory.Communication.Offers.FlagMass

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ} {ε : ℝ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H} {s : Preset}
  {U : StockBand E.modes j ε} {m : ℕ} {F : Canonical.Spares.Frame U.D m}
  {C : Circle U.D (physicalS j) ε (means E install s) (gates E install s) (slots E install s)}
  {G : ℝ → Unitary x.H x.H} {M R κ : ℝ}
  {I : QG.Scalar.Laboratory.InstalledDialModes F U.r} {T : Columns x.H (Clock U.r → ℕ)} {d R₀ : ℝ}

local notation "S" => physicalS j
local notation "e" => R * (3 / M) * 5 + κ
local notation "γ" => Real.sqrt (90 / (n : ℝ)^28)

/-- The squared centre error of each retained flag at every pair of active
physical dates. Both flags enter the aggregate estimate with their actual
masses, including the returned flag of an empty record input. -/
theorem centre_post_datedPilot_le (h : PilotTrajectoryControl C G M R κ) (P : Trajectory C)
    (hSharp : SignedBank.SharpStock I T d R₀ U.modes) (σ τ : State x.H)
    (hVacant : ∀ i, σ.vec i ∈ range (U.D.V 0)) {V : Set (Op x.H)} {η : ℝ}
    (hCentre : PhysicalCentreEstimates U P s τ
      (fun i => pilotShift E.modes (means E install s) (σ.vec i)) V η)
    (hη : 0 < η) (hηMax : η ≤ 1 / 2) (hWeight : 1 - η ≤ C.weight U.r)
    (t a : Icc (-S) (4 * S)) (hFix : ∀ i, G (t / S) (σ.vec i) = σ.vec i)
    {β : Type} {enabled : Bool} {write : β → Iso x.H x.H} {Q : β → Option β → Op x.H}
    (hOffer : PilotOffer U.D (means E install s) S t enabled write Q) (l : β)
    (hMem : ∀ b : Bool, Q l (if b then none else some l) ∈ V)
    (hContract : ∀ b : Bool, ‖Q l (if b then none else some l)‖ ≤ 1)
    (hMass : ∀ v, ‖Q l none v‖ ^ 2 + ‖Q l (some l) v‖ ^ 2 = ‖v‖ ^ 2)
    (b : Bool) :
    let f := if b then none else some l
    centreColumnError (fun i => lowWait U centres (a - t)
      (Q l f (lowWait U centres (t + S) (τ.vec i))))
      (fun i => uncompressedClockSum C T s a
        (x.F.D (datedPilotLabel E.modes (means E install s) (a / S))
          (G (a / S) ((G (t / S)).symm (idealPilotRow enabled (write l) l (σ.vec i) f))))) ≤
      ENNReal.ofReal (512 * (η + 2 * (2 * e + γ)^2)) := by
  let flag (b' : Bool) : Option β := if b' then none else some l
  let ideal (p : Bool × ℕ) := idealPilotRow enabled (write l) l (σ.vec p.2) (flag p.1)
  let target (p : Bool × ℕ) := x.F.D (datedPilotLabel E.modes (means E install s) (a / S))
    (G (a / S) ((G (t / S)).symm (ideal p)))
  let actual (p : Bool × ℕ) := lowWait U centres (a - t)
    (Q l (flag p.1) (lowWait U centres (t + S) (τ.vec p.2)))
  let fibre (p : Bool × ℕ) (θ : ℝ) := P.U θ a ((P.U θ t).symm
    (Q l (flag p.1) (P.U θ t (pilotShift E.modes (means E install s) (σ.vec p.2)))))
  let lifted (p : Bool × ℕ) := liftPacket U.modes C s a (fibre p)
  let scale := 2 * e + γ
  let radius (p : Bool × ℕ) := scale * ‖σ.vec p.2‖
  have hScale : 0 ≤ scale := by
    dsimp only [scale]
    positivity [h.motion_pos, h.cutoff_pos, h.allowance_nonneg]
  have hw : 0 < C.weight U.r := by linarith
  have hIdealNorm (p : Bool × ℕ) : ‖ideal p‖ = ‖σ.vec p.2‖ ∨ ideal p = 0 := by
    obtain ⟨b', i⟩ := p
    cases b' <;> cases enabled <;> simp [ideal, flag, idealPilotRow, (write l).norm_map]
  have hDef (p : Bool × ℕ) : ‖uncompressedClockSum C T s a (target p) - lifted p‖ ^ 2 +
        4 * ‖lifted p‖ ^ 2 ≤ (2 + 2 / (C.weight U.r)^2) * ‖target p‖ ^ 2 +
          10 * (radius p)^2 / (C.weight U.r)^2 := by
    obtain ⟨hCont, hBound⟩ := pilot_post_trajectory_bounds h P t a (σ.vec p.2) (hVacant p.2)
      (hFix p.2) (Q l (flag p.1)) (hContract p.1) (ideal p)
      (hOffer.vacant l (flag p.1) _ (hVacant p.2)) (hIdealNorm p)
      (hOffer.error l (flag p.1) _ (hVacant p.2))
    exact liftPacket_reflected_deficit P E.hS hSharp hw s a (target p) hCont
      (mul_nonneg hScale (norm_nonneg _)) hBound
  have hActualMass : (∑' p, ENNReal.ofReal (‖actual p‖ ^ 2)) = 1 := by
    apply flaggedColumn_square_sum τ
    intro i
    simp only [actual, flag, ite_true, Bool.false_eq_true, ite_false,
      QG.Scalar.Laboratory.labLowWait_norm, hMass]
  have hTargetMass : (∑' p, ENNReal.ofReal (‖target p‖ ^ 2)) = 1 := by
    simpa only [target, LinearIsometryEquiv.norm_map, ideal, flag] using
      idealPilotRow_two_flag_square_sum σ enabled (write l) l
  have hδ : (Real.sqrt 2 * scale)^2 = 2 * scale^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hRadius : (∑' p, ENNReal.ofReal ((radius p)^2)) ≤
      ENNReal.ofReal ((Real.sqrt 2 * scale)^2) := by
    rw [hδ]
    simp only [radius, mul_pow, ENNReal.ofReal_mul (sq_nonneg scale), ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_prod', tsum_fintype, Fintype.sum_bool]
    simp only [state_square_sum, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    norm_num [mul_comm]
  have hClose : (∑' p, ENNReal.ofReal (‖actual p - lifted p‖ ^ 2)) ≤ ENNReal.ofReal (4 * η^2) :=
    (centreColumnError_two_flags_le actual lifted
      (hCentre.post (Q l (flag true)) (hMem true) t t.property a a.property)
      (hCentre.post (Q l (flag false)) (hMem false) t t.property a a.property)).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg η]))
  let uncompressed (p : Bool × ℕ) := uncompressedClockSum C T s a (target p)
  have hTotal := pilotDeficit_sum_le actual target lifted uncompressed radius hη hηMax hWeight
    hDef hActualMass hTargetMass hRadius hClose
  rw [hδ] at hTotal
  exact (centreColumnError_flag_le_total actual uncompressed b).trans hTotal

end QG.Scalar.Measurements.Laboratory.PresetTable
