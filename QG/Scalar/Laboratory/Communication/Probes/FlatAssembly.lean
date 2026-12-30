import QG.Scalar.Laboratory.Communication.Probes.FlatTime
import QG.Scalar.Laboratory.Communication.Probes.FlatCore
import QG.Scalar.Laboratory.Communication.Probes.FlatCost
import QG.Scalar.Laboratory.Communication.Probes.WickPrice

/-! Uniform flat-frame prices from the coherent-vector entries and the Wick estimates. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open Canonical.AppliedStress (fifth weight)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c}

theorem flat_of_entries (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hF : x.F = S.fock c.hbar)
    (V : Label → x.H.E) (T : ℝ → Label → Label → fifth x →ₗ[ℂ] x.H.E)
    (hVc : Continuous V)
    (hTc : ∀ v, Continuous (fun p : ℝ × Label × Label => T p.1 p.2.1 p.2.2 v))
    {Y : fifth x → ℝ → Label → x.H.E}
    (hPair : ∀ s z w (v u : fifth x), ⟪v.val, T s z w u⟫_ℂ = ⟪Y v s z, Y u s w⟫_ℂ)
    (R : Smoothing) (hW : WickPrice a S b R)
    (entry : ∀ (ρ : ℝ) (hρ : 0 < ρ) r j (W : ℕ → Op x.H), WickEntries a S b R ρ r j W →
      ∀ n (u v : fifth x) (f g : Amp), Amplitude f → Amplitude g →
        x.J.symm u.val = S.expVec f → x.J.symm v.val = S.expVec g →
        ∀ y, Graph (x.F.energy.power 3) (x.J.symm v.val) y →
          ⟪u.val, labSplitPairCut V T hVc hTc R hρ Matrix.PosDef.one n r 0 j v⟫_ℂ =
            labSplitOrdinaryForm S c R 1 0 j ρ r n (S.expVec f) (S.expVec g) + ⟪S.expVec f, W n y⟫_ℂ) :
    FlatTimePrice V T hVc hTc R := by
  obtain ⟨B, hB, hwidth⟩ := hW
  choose M hM hWick using hwidth
  let residualPrice (ρ : ℝ) : ℝ := if hρ : 0 < ρ then M ρ hρ else 0
  have hResidual (ρ : ℝ) (hρ : 0 < ρ) : 0 ≤ residualPrice ρ := by
    simpa only [residualPrice, dite_eq_left hρ] using hM ρ hρ
  refine ⟨|32 * labSplitOrdinaryJointPrice c R 1| + 32 * B,
    fun ρ => |32 * labSplitOrdinaryJointPrice c R ρ| + residualPrice ρ,
    fun ρ => |labSplitOrdinaryEnergyPrice c R ρ| + residualPrice ρ,
    add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) hB),
    fun ρ hρ => add_nonneg (abs_nonneg _) (hResidual ρ hρ),
    fun ρ hρ => add_nonneg (abs_nonneg _) (hResidual ρ hρ), ?_⟩
  intro ρ hρ r j
  obtain ⟨W, hEntries, hBound, hLimit⟩ := hWick ρ hρ r j
  let C := fun n => labSplitPairCut V T hVc hTc R hρ
    (Matrix.PosDef.one : (1 : Mat3).PosDef) n r 0 j
  have hSymm (n : ℕ) (u v : fifth x) : ⟪u.val, C n v⟫_ℂ = ⟪C n u, v.val⟫_ℂ :=
    labSplitPairCut_symmetric V T hVc hTc R hρ Matrix.PosDef.one hPair n r 0 j u v
  have hIdentity := flat_core S hF R hρ r j C W hSymm (entry ρ hρ r j W hEntries)
  simpa only [residualPrice, dite_eq_left hρ, C] using
    flat_cost S hF R hρ r j C W hIdentity hB (hM ρ hρ) hBound hLimit

end QG.Scalar.Measurements.Laboratory
