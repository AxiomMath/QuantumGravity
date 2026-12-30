import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingGate
import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingPilot
import QG.Scalar.Laboratory.Communication.WorkingSpace.NormalizeWorking
import QG.Scalar.Laboratory.Communication.Apertures.BandLoss

/-! Normalize the working reset after applying the phased spectator. -/

noncomputable section

open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.Timing
open ScalarModel.Lab (Means Ordinary Step)

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem centreColumnError_comp_le (M : x.H.E → x.H.E)
    (hM : ∀ v w, ‖M v - M w‖ ≤ ‖v - w‖) (u v : ℕ → x.H.E) :
    centreColumnError (M ∘ u) (M ∘ v) ≤ centreColumnError u v := by
  unfold centreColumnError
  exact ENNReal.tsum_le_tsum fun i =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hM (u i) (v i)) 2)

private theorem centreColumnError_four_mul (u v w : ℕ → x.H.E) {B : ℝ} (hB : 0 ≤ B)
    (h₁ : centreColumnError u v ≤ ENNReal.ofReal B)
    (h₂ : centreColumnError v w ≤ ENNReal.ofReal B) :
    centreColumnError u w ≤ ENNReal.ofReal (4 * B) := by
  refine (centreColumnError_le u v w).trans ((mul_le_mul_right (add_le_add h₁ h₂) _).trans_eq ?_)
  rw [← ENNReal.ofReal_add hB hB, ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

variable {w : Field x} {ι : Type} {A : OscFrame w ι}

private theorem workingSpectator_phase_error (D : Ordinary A)
    (R : Op D.rem) (hR : ‖R‖ ≤ 1) (z : ℂ) (hz : ‖z‖ = 1) (Jg : Unitary x.H x.H)
    (X raw target : ℕ → x.H.E) {B : ℝ} (hB : 0 ≤ B)
    (h₁ : centreColumnError X (fun i => z • Jg (workingSpectator D.toColumns R (raw i))) ≤
      ENNReal.ofReal B) (h₂ : centreColumnError raw target ≤ ENNReal.ofReal B) :
    centreColumnError X (fun i => z • Jg (workingSpectator D.toColumns R (target i))) ≤
      ENNReal.ofReal (4 * B) := by
  let W := workingSpectator D.toColumns R
  let M (v : x.H.E) := z • Jg (W v)
  have hW : ‖W‖ ≤ 1 := (workingSpectator_norm_le _ _).trans hR
  have hM (v w : x.H.E) : ‖M v - M w‖ ≤ ‖v - w‖ := by
    simp only [M, ← smul_sub, norm_smul, hz, one_mul, ← map_sub, Jg.norm_map]
    simpa only [one_mul] using W.le_of_opNorm_le hW (v - w)
  exact centreColumnError_four_mul X (M ∘ raw) (M ∘ target) hB h₁
    ((centreColumnError_comp_le M hM raw target).trans h₂)

variable [Fintype ι] {D : Ordinary A} {S ε : ℝ} {y : Means ι} {g : List (Step ι)}
  {slots : List (ℝ × ℝ)}

private theorem workingSpectator_datedGate_apply
    (shear : Shear c) (K : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = shear.boundary K basis)
    (C : Circle D S ε y g slots) (R : Op D.rem) (Jg : Unitary x.H x.H)
    (hJg : QG.Scalar.Laboratory.LabWorkingGauge A Jg)
    (hUse : uses C (StageParity.drive D S)) (hSep : ∀ k : Fin g.length, QG.Scalar.Laboratory.labStepSeparated (g.get k))
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ v, G (-1) v = v)
    (a : ℝ) (v : x.H.E) :
    let W := workingSpectator D.toColumns R
    let V := x.F.D (datedPilotLabel A y (a / S))
    W (V (G (a / S) v)) = V (G (a / S) (W v)) := by
  intro W V
  have hPilot (u : x.H.E) : W (V u) = V (W u) :=
    DFunLike.congr_fun (workingSpectator_commute_datedPilot shear K basis hx D hJg R y (a / S)).eq u
  have hGate (u : x.H.E) : W (G (a / S) u) = G (a / S) (W u) :=
    DFunLike.congr_fun (workingSpectator_commute_gateDerivative C R hUse hSep hG hInit (a / S)).eq u
  rw [hPilot, hGate]

/-- The phased spectator of the input reset admits a normalized zero-column
reset, with one error bound on the reset and one on the incoming centre list. -/
theorem exists_workingReset_centre
    (shear : Shear c) (K : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = shear.boundary K basis)
    (C : Circle D S ε y g slots) (R : Op D.rem) (hR : ‖R‖ ≤ 1)
    (z : ℂ) (hz : ‖z‖ = 1) (Jg : Unitary x.H x.H) (hJg : QG.Scalar.Laboratory.LabWorkingGauge A Jg)
    (hUse : uses C (StageParity.drive D S)) (hSep : ∀ k : Fin g.length, QG.Scalar.Laboratory.labStepSeparated (g.get k))
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ v, G (-1) v = v) (a : ℝ)
    (τ : State x.H) (hτ : ∀ i, τ.vec i ∈ Set.range (D.V 0))
    (X raw : ℕ → x.H.E) (hX : (∑' i, ENNReal.ofReal (‖X i‖ ^ 2)) = 1)
    {B : ℝ} (hB : 0 ≤ B) (hSmall : 4 * B < 1)
    (hFirst : centreColumnError X (fun i => z • Jg (workingSpectator D.toColumns R (raw i))) ≤
      ENNReal.ofReal B)
    (hSecond : centreColumnError raw
      (fun i => x.F.D (datedPilotLabel A y (a / S)) (G (a / S) (τ.vec i))) ≤ ENNReal.ofReal B) :
    let W := workingSpectator D.toColumns R
    let V := x.F.D (datedPilotLabel A y (a / S))
    ∃ σ : State x.H, (∀ i, σ.vec i ∈ Set.range (D.V 0)) ∧
      centreColumnError (fun i => z • W (τ.vec i)) σ.vec ≤ ENNReal.ofReal (4 * B) ∧
      centreColumnError X (fun i => Jg (V (G (a / S) (σ.vec i)))) ≤ ENNReal.ofReal (16 * B) := by
  intro W V
  let T : Unitary x.H x.H := ((G (a / S)).trans V).trans Jg
  let u (i : ℕ) := z • W (τ.vec i)
  have hu (i : ℕ) : u i ∈ Set.range (D.V 0) := by
    obtain ⟨r, hr⟩ := hτ i
    refine ⟨z • R r, ?_⟩
    change D.V 0 (z • R r) = z • workingSpectator D.toColumns R (τ.vec i)
    rw [← hr, workingSpectator_apply, map_smul]
  have hMass : (∑' i, ENNReal.ofReal (‖u i‖ ^ 2)) ≤ 1 := by
    have hTrace : (∑' i, ENNReal.ofReal (‖τ.vec i‖ ^ 2)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) τ.trace_one.summable,
        τ.trace_one.tsum_eq, ENNReal.ofReal_one]
    rw [← hTrace]
    apply ENNReal.tsum_le_tsum
    intro i
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    change ‖z • W (τ.vec i)‖ ≤ _
    rw [norm_smul, hz, one_mul]
    exact (W.le_of_opNorm_le ((workingSpectator_norm_le _ _).trans hR) _).trans_eq (one_mul _)
  have hFactor (i : ℕ) : z • Jg (W (V (G (a / S) (τ.vec i)))) = T (u i) := by
    rw [workingSpectator_datedGate_apply shear K basis hx C R Jg hJg hUse hSep hG hInit a (τ.vec i)]
    simp only [T, u, V, W, LinearIsometryEquiv.trans_apply, map_smul]
  have hApprox : centreColumnError X (fun i => T (u i)) ≤ ENNReal.ofReal (4 * B) := by
    have h := workingSpectator_phase_error D R hR z hz Jg X raw
      (fun i => V (G (a / S) (τ.vec i))) hB hFirst hSecond
    change centreColumnError X (fun i => z • Jg (W (V (G (a / S) (τ.vec i))))) ≤ _ at h
    simpa only [hFactor] using h
  have hFour : 0 ≤ 4 * B := by positivity
  obtain ⟨σ, hσ, hClose⟩ := normalizeWorking_columns D.toColumns u hu hMass X hX T hFour hSmall hApprox
  refine ⟨σ, hσ, hClose, ?_⟩
  have hTransport : centreColumnError (fun i => T (u i)) (fun i => T (σ.vec i)) ≤
      ENNReal.ofReal (4 * B) := by
    simp only [centreColumnError, ← map_sub, T.norm_map]
    exact hClose
  have h := centreColumnError_four_mul X (fun i => T (u i)) (fun i => T (σ.vec i))
    hFour hApprox hTransport
  have hBudget : 4 * (4 * B) = 16 * B := by ring
  rw [hBudget] at h
  exact h

end QG.Scalar.Measurements.Laboratory
