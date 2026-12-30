import QG.Scalar.Integration.Splitting.RegisteredConversionGate
import QG.Scalar.Integration.Splitting.RegisteredConversionFloor

/-! The two orientations of the outer conversion row and their finite physical readback. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace QG.Scalar.Integration.RegisteredConversionRow

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open RegisteredConversionGate RegisteredConversionWindow RegisteredSplitting
open Scattering.RadialRegistration (base)
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private outer_energy_multiplier_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterCountGuards

set_option autoImplicit false

private abbrev physicalEnergy (c : Constants) : Spectrum completedHilbert := (base c).F.energy

/-- The original interior sandwich with the position factor on both sides of the
supplied conversion generator. -/
def sandwich (c : Constants) (stage : ℕ → ℕ) (j : ℕ) (L K : Op completedHilbert) :
    Op completedHilbert :=
  let P := gate c (r j) ((stage j : ℝ) ^ (-(3 / 4) : ℝ))
  P * L * K * L * P

/-- The half sum of the two original energy window placements at one dyad. -/
def row (c : Constants) (s : Schedule) (stage : ℕ → ℕ) (j : ℕ) (L K : Op completedHilbert) :
    Op completedHilbert :=
  let E : Spectrum completedHilbert := physicalEnergy c
  let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
  let W := E.bounded (wide c j)
  let T := sandwich c stage j L K
  (1 / 2 : ℂ) • (N * T * W + W * T * N)

theorem row_apply (c : Constants) (s : Schedule) (stage : ℕ → ℕ) (j : ℕ)
    (L K : Op completedHilbert) (v : completedHilbert.E) :
    let E : Spectrum completedHilbert := physicalEnergy c
    let T := sandwich c stage j L K
    row c s stage j L K v = (1 / 2 : ℂ) •
      (E.bounded (fun e => narrow c s j e * narrow c s j e) (T (E.bounded (wide c j) v)) +
        E.bounded (wide c j) (T (E.bounded (fun e => narrow c s j e * narrow c s j e) v))) := rfl

theorem sandwich_star (c : Constants) (stage : ℕ → ℕ) (j : ℕ) (L K : Op completedHilbert) :
    star (sandwich c stage j L K) = sandwich c stage j (star L) (star K) := by
  have hP := (gate_project c (r j) ((stage j : ℝ) ^ (-(3 / 4) : ℝ))).1.star_eq
  simp only [sandwich, star_mul, hP, mul_assoc]

/-- Taking the adjoint exchanges the two window placements and reverses the
supplied operators inside the same gate. -/
theorem row_star (c : Constants) (s : Schedule) (stage : ℕ → ℕ) (j : ℕ)
    (L K : Op completedHilbert) :
    star (row c s stage j L K) = row c s stage j (star L) (star K) := by
  let E : Spectrum completedHilbert := physicalEnergy c
  let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
  let W := E.bounded (wide c j)
  let T := sandwich c stage j L K
  have hN : star N = N := by
    change N.adjoint = N
    rw [show N.adjoint = E.bounded (star (fun e => narrow c s j e * narrow c s j e)) from
      boundedAdj E (bbMul (narrow_borel c s j) (narrow_borel c s j))]
    congr 1
    funext e
    change star (narrow c s j e * narrow c s j e) = _
    simp [narrow]
  have hW : star W = W := by
    change W.adjoint = W
    rw [show W.adjoint = E.bounded (star (wide c j)) from boundedAdj E (wide_borel c j)]
    congr 1
    funext e
    exact Complex.conj_ofReal _
  have hHalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  change star ((1 / 2 : ℂ) • (N * T * W + W * T * N)) =
    (1 / 2 : ℂ) • (N * sandwich c stage j (star L) (star K) * W +
      W * sandwich c stage j (star L) (star K) * N)
  rw [← sandwich_star c stage j]
  change _ = (1 / 2 : ℂ) • (N * star T * W + W * star T * N)
  simp only [star_smul, star_add, star_mul, hN, hW, hHalf, mul_assoc]
  rw [add_comm]

/-- Both signed versions of the row are self-adjoint when the two physical
interior operators are self-adjoint. -/
theorem signedRow_selfAdjoint (c : Constants) (s : Schedule) (stage : ℕ → ℕ) (j : ℕ)
    (L K : Op completedHilbert) (hL : IsSelfAdjoint L) (hK : IsSelfAdjoint K) (σ : ℝ) :
    IsSelfAdjoint ((σ : ℂ) • row c s stage j L K) := by
  rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, row_star,
    hL.star_eq, hK.star_eq]

private theorem row_zero_of_rightGate (c : Constants) (s : Schedule) (stage : ℕ → ℕ) (j : ℕ)
    (L K : Op completedHilbert) (v : completedHilbert.E)
    (hWide : gate c (r j) ((stage j : ℝ) ^ (-(3 / 4) : ℝ))
      ((physicalEnergy c).bounded (wide c j) v) = 0)
    (hNarrow : gate c (r j) ((stage j : ℝ) ^ (-(3 / 4) : ℝ))
      ((physicalEnergy c).bounded (fun e => narrow c s j e * narrow c s j e) v) = 0) :
    row c s stage j L K v = 0 := by
  let P := gate c (r j) ((stage j : ℝ) ^ (-(3 / 4) : ℝ))
  have hApply (u : completedHilbert.E) : sandwich c stage j L K u = P (L (K (L (P u)))) := rfl
  rw [row_apply]
  simp only [hApply, P, hWide, hNarrow, map_zero, add_zero, smul_zero]

theorem row_zero_of_finiteCount {c : Constants} (s : Schedule) (stage : ℕ → ℕ) (j : ℕ)
    (L K : Op completedHilbert) {v : completedHilbert.E} (hv : finiteCount (base c) 4 v) :
    row c s stage j L K v = 0 := by
  apply row_zero_of_rightGate
  · exact gate_zero_of_finiteCount _ _
      (outer_energy_multiplier_finiteCount (x := base c) (wide_borel c j) hv)
  · exact gate_zero_of_finiteCount _ _
      (outer_energy_multiplier_finiteCount (x := base c)
        (bbMul (narrow_borel c s j) (narrow_borel c s j)) hv)

theorem row_zero_of_highLegs {c : Constants} (s : Schedule) (stage : ℕ → ℕ) (j : ℕ)
    (L K : Op completedHilbert) {v : completedHilbert.E} (hv : HighLegs c v) :
    row c s stage j L K v = 0 := by
  have hB : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hPrice := Real.rpow_nonneg (Nat.cast_nonneg (stage j)) (-(3 / 4) : ℝ)
  apply row_zero_of_rightGate
  · exact gate_zero_of_highLegs hB hPrice (hv.energyMultiplier (wide_borel c j))
  · exact gate_zero_of_highLegs hB hPrice
      (hv.energyMultiplier (bbMul (narrow_borel c s j) (narrow_borel c s j)))

theorem row_zero_of_boundedEnergy {c : Constants} (s : Schedule) (stage : ℕ → ℕ) (j : ℕ)
    (L K : Op completedHilbert) {d : ℝ} (hd : d < c.mass * r j / 4)
    {v : completedHilbert.E} (hv : boundedEnergy (base c) d v) :
    row c s stage j L K v = 0 := by
  have hFloor := floor_of_le (c := c) (j := j) le_rfl s
  rw [row_apply]
  have hZero := rareReturn_outer_conversion_kernel (physicalEnergy c)
    (narrow_borel c s j) (wide_borel c j) (sandwich c stage j L K)
    hd (fun e he => (hFloor e he).1) (fun e he => (hFloor e he).2) hv
  rw [hZero, smul_zero]

private theorem boundedEnergy_energyProjection {c : Constants} {A : Set ℝ} (hA : MeasurableSet A)
    {d : ℝ} {v : completedHilbert.E} (hv : boundedEnergy (base c) d v) :
    boundedEnergy (base c) d ((physicalEnergy c).P A v) := by
  let E : Spectrum completedHilbert := physicalEnergy c
  change E.P (Iic d) v = v at hv
  change (E.P (Iic d) * E.P A) v = E.P A v
  rw [← E.inter _ _ measurableSet_Iic hA, inter_comm, E.inter _ _ hA measurableSet_Iic,
    mul_apply_eq_comp, hv]

/-- The actual finite energy and count graph readback of the bounded rows. -/
def Readback (c : Constants) (s : Schedule) (stage : ℕ → ℕ) (L K : ℕ → Op completedHilbert)
    (G : Spectrum completedHilbert) (A : Set ℝ) (rows : ℕ → Finset ℕ) : Prop :=
  ∀ (d n : ℕ) (v : completedHilbert.E),
    boundedEnergy (base c) (d : ℝ) v → finiteCount (base c) n v →
    let E : Spectrum completedHilbert := physicalEnergy c
    Graph G.operator v (E.P A (∑ j ∈ rows d, row c s stage j (L j) (K j) (E.P A v)))

/-- All three zero graph tests follow on the joint finite core from the same
finite compression, with both copies of its actual interval projection. -/
theorem finiteKernels (c : Constants) (s : Schedule) (stage : ℕ → ℕ) (L K : ℕ → Op completedHilbert)
    (G : Spectrum completedHilbert) {A : Set ℝ} (hA : MeasurableSet A) (rows : ℕ → Finset ℕ)
    (hRead : Readback c s stage L K G A rows)
    (d n : ℕ) {v : completedHilbert.E}
    (hd : boundedEnergy (base c) (d : ℝ) v) (hn : finiteCount (base c) n v) :
    (finiteCount (base c) 4 v → Graph G.operator v 0) ∧
    (HighLegs c v → Graph G.operator v 0) ∧
    (∀ {D a : ℝ}, D < a → (∀ j ∈ rows d, a ≤ c.mass * r j / 4) →
      boundedEnergy (base c) D v → Graph G.operator v 0) := by
  let E : Spectrum completedHilbert := physicalEnergy c
  have hGraph (hRow : ∀ j ∈ rows d, row c s stage j (L j) (K j) (E.P A v) = 0) :
      Graph G.operator v 0 := by
    have h := hRead d n v hd hn
    change Graph G.operator v (E.P A (∑ j ∈ rows d, row c s stage j (L j) (K j) (E.P A v))) at h
    rw [Finset.sum_eq_zero hRow, map_zero] at h
    exact h
  refine ⟨?_, fun h => hGraph (fun j _ =>
    row_zero_of_highLegs s stage j (L j) (K j) (h.energyProjection hA)),
    fun hDa hFloor hSmall => hGraph (fun j hj =>
      row_zero_of_boundedEnergy s stage j (L j) (K j) (hDa.trans_le (hFloor j hj))
        (boundedEnergy_energyProjection (c := c) hA hSmall))⟩
  intro h
  exact hGraph (fun j _ => row_zero_of_finiteCount s stage j (L j) (K j)
    (outer_energy_project_finiteCount (x := base c) hA h))

end QG.Scalar.Integration.RegisteredConversionRow
