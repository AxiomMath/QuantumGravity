import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourEnergy
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount

/-! Weighted row bounds for the local Newton colour generators. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open Scattering.RadialRegistration (base)
open private colour_weight_bb from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourEnergy
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false

/-- The registered common and subtracted rows before the interval projection. -/
def newtonColourSeries (c : Constants) (s : Schedule) (visible first : ℕ)
    (stage : ℕ → ℕ) (K : ℕ → ℕ → Op completedHilbert)
    (near T : ℕ → Op completedHilbert) (n : ℕ) (v : completedHilbert.E) : completedHilbert.E :=
  (∑' j, if visible ≤ j then commonTerm c visible stage K n j v else 0) +
    ∑' j, if first ≤ j then
      subtractedTerm c s visible stage near (middle c visible stage) T j v
    else 0

/-- The two signed weighted row bounds on the comparable energy interval. -/
def NewtonColourRows (c : Constants) (s : Schedule) (visible first : ℕ)
    (stage : ℕ → ℕ) (K : ℕ → ℕ → Op completedHilbert)
    (near T : ℕ → Op completedHilbert) (d : ℝ) : Prop :=
  ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    let W : Op completedHilbert := (base c).F.energy.bounded (newtonColourWeight d σ)
    ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      (base c).F.energy.P (Icc (d/4) (4*d)) v = v →
        |(⟪W v, W (newtonColourSeries c s visible first stage K near T n v)⟫_ℂ).im| ≤
          c.hbar * d / 2000 * ‖W v‖^2

set_option maxHeartbeats 1300000 in
/-- A weighted row bound controls the generator form on every measurable
interval contained in the comparable energy interval. -/
theorem NewtonColourRows.form {c : Constants} {s : Schedule} {visible first : ℕ}
    {stage : ℕ → ℕ} {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
    {C d : ℝ} {A : Set ℝ} (h : NewtonColourRows c s visible first stage K near T d)
    (hd : 0 < d) (D : Interval c s visible first stage K near T C A) (hA : MeasurableSet A)
    (hSub : A ⊆ Icc (d/4) (4*d)) : NewtonColourForm c D.generator d := by
  intro σ hσ W v hv y hy
  obtain ⟨n, e, hvE, hvN⟩ := hv
  let E : Spectrum completedHilbert := (base c).F.energy
  let u := E.P A v
  let r := newtonColourSeries c s visible first stage K near T n u
  have huN : finiteCount (base c) n u := outer_energy_project_finiteCount hA hvN
  have huE : E.P (Icc (d/4) (4*d)) u = u :=
    outer_projection_of_subset E hA measurableSet_Icc hSub v
  have hySeries : Graph D.generator.operator v (E.P A r) :=
    D.series ⌈e⌉₊ n v (boundedEnergy_mono (Nat.le_ceil e) hvE) hvN
  have hComm (z : completedHilbert.E) : W (E.P A z) = E.P A (W z) := by
    change E.bounded (newtonColourWeight d σ) (E.P A z) =
      E.P A (E.bounded (newtonColourWeight d σ) z)
    have hW := colour_weight_bb hd σ
    rw [← boundedInd E hA, boundedMul E hW (indBB hA), boundedMul E (indBB hA) hW, mul_comm]
  have hPair : ⟪W v, W y⟫_ℂ = ⟪W u, W r⟫_ℂ := calc
    ⟪W v, W y⟫_ℂ = ⟪W v, E.P A (W r)⟫_ℂ := by rw [graphUnique hy hySeries, hComm r]
    _ = ⟪(E.P A).adjoint (W v), W r⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left (E.P A) (W r) (W v)).symm
    _ = ⟪W u, W r⟫_ℂ := by
      rw [(E.symm A hA).adjoint_eq, ← hComm v]
      rfl
  have huNorm : ‖W u‖ ≤ ‖W v‖ := by
    change ‖W (E.P A v)‖ ≤ ‖W v‖
    rw [hComm v]
    exact (fromSpectral E).toEvents.contract hA _
  have hRate : 0 ≤ c.hbar * d / 2000 := by
    have hc := c.quantum
    positivity
  rw [hPair]
  exact (h σ hσ n u huN huE).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) huNorm 2) hRate)

end QG.Scalar.Laboratory
