import QG.Scalar.Integration.Splitting.RegisteredColourCompression
import QG.Scalar.Integration.Splitting.RegisteredRowMotion

/-! The two finite colour sums transport the signed graph on the physical core. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open RegisteredConversionWindow (narrow wide narrow_borel wide_borel)
open Scattering.RadialRegistration (base)
open private action_scalar from QG.Scalar.Integration.Splitting.RegisteredSplittingPhases
open private energy_multiplier_motion signed_sum_motion signed_compression_motion from
  QG.Scalar.Integration.Splitting.RegisteredRowMotion

set_option autoImplicit false

variable {c : Constants}

private theorem signed_sandwich_motion {H : Hilbert} {R : H.E → H.E} {P K Q : Op H}
    (hP : Function.Commute P R) (hK : Function.Commute (Complex.I • K : Op H) R)
    (hQ : Function.Commute Q R) :
    Function.Commute (Complex.I • (P * K * Q) : Op H) R := by
  rw [show Complex.I • (P * K * Q) = P * (Complex.I • K) * Q by
    rw [mul_smul_comm, smul_mul_assoc]]
  exact (hP.comp_left hK).comp_left hQ

private theorem signed_add_motion (M : RadialMotion) {K L : Op completedHilbert}
    (hK : Function.Commute (Complex.I • K : Op completedHilbert) (M.act (base c)))
    (hL : Function.Commute (Complex.I • L : Op completedHilbert) (M.act (base c))) :
    Function.Commute (Complex.I • (K + L) : Op completedHilbert) (M.act (base c)) := by
  let A : Op (base c).H := K
  let B : Op (base c).H := L
  change Function.Commute (Complex.I • (A + B) : Op (base c).H) (M.act (base c))
  intro v
  simp only [smul_add, add_apply, M.act_add]
  exact congrArg₂ (· + ·) (hK v) (hL v)

private theorem signed_polarized_motion (M : RadialMotion) {N W T : Op completedHilbert}
    (hN : Function.Commute N (M.act (base c))) (hW : Function.Commute W (M.act (base c)))
    (hT : Function.Commute (Complex.I • T : Op completedHilbert) (M.act (base c))) :
    Function.Commute (Complex.I • ((1 / 2 : ℂ) • (N * T * W + W * T * N)) : Op completedHilbert)
      (M.act (base c)) := by
  rw [smul_comm Complex.I (1 / 2 : ℂ)]
  let R : completedHilbert.E → completedHilbert.E := M.act (base c)
  let S : Op completedHilbert := Complex.I • (N * T * W + W * T * N)
  have hS : Function.Commute S R :=
    signed_add_motion M (signed_sandwich_motion hN hT hW) (signed_sandwich_motion hW hT hN)
  have hHalf (v : completedHilbert.E) : R ((1 / 2 : ℂ) • v) = (1 / 2 : ℂ) • R v := by
    have hScalar : M.scalar (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      simpa using M.scalar_real (1 / 2)
    exact (action_scalar (x := base c) M (1 / 2) v).trans (congrArg (· • R v) hScalar)
  change Function.Commute ((1 / 2 : ℂ) • S : Op completedHilbert) R
  intro v
  exact (congrArg ((1 / 2 : ℂ) • ·) (hS v)).trans (hHalf (S v)).symm

/-- On the jointly finite core, the signed graph of the actual interval-compressed colour
follows from motion of its common and subtracted terms at their respective starting indices. -/
theorem ColourCompressionReadback.signed_graph_motion (s : Schedule) {G : Spectrum completedHilbert}
    {A : Set ℝ} (hA : MeasurableSet A) {visible first : ℕ} {stage : ℕ → ℕ}
    {common subtracted : ℕ → Finset ℕ} {K : ℕ → ℕ → Op completedHilbert}
    {near middle T : ℕ → Op completedHilbert}
    (hRead : ColourCompressionReadback c G A visible stage common subtracted r
      (fun j => (stage j : ℝ) ^ (-(3 / 4) : ℝ)) K near middle T (narrow c s) (wide c))
    (M : RadialMotion)
    (hCommon : ∀ d j, j ∈ common d → visible ≤ j)
    (hSubtracted : ∀ d j, j ∈ subtracted d → first ≤ j)
    (hD : ∀ j ≥ visible, Function.Commute
      (outerVisibleCarrierProjection completedSectors c visible j stage) (M.act (base c)))
    (hP : ∀ j ≥ first, Function.Commute
      (outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ) ^ (-(3 / 4) : ℝ)))
      (M.act (base c)))
    (hNear : ∀ j ≥ first, Function.Commute (near j) (M.act (base c)))
    (hMiddle : ∀ j ≥ first, Function.Commute (middle j) (M.act (base c)))
    (hK : ∀ n j, visible ≤ j → Function.Commute
      (Complex.I • K n j : Op completedHilbert) (M.act (base c)))
    (hT : ∀ j ≥ first, Function.Commute (Complex.I • T j : Op completedHilbert) (M.act (base c)))
    (d n : ℕ) (v w : completedHilbert.E) (hv : boundedEnergy (base c) d v)
    (hn : finiteCount (base c) n v) (hw : Graph G.operator v w) :
    ∃ w', Graph G.operator (M.act (base c) v) w' ∧ Complex.I • w' = M.act (base c) (Complex.I • w) := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let D j := outerVisibleCarrierProjection completedSectors c visible j stage
  let P j := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ) ^ (-(3 / 4) : ℝ))
  let N j := E.bounded (fun e => narrow c s j e * narrow c s j e)
  let W j := E.bounded (wide c j)
  let R j := (P j * near j * middle j) * T j * (middle j * near j * P j)
  let C j := D j * K n j * D j
  let S j := (1 / 2 : ℂ) • (N j * R j * W j + W j * R j * N j)
  let F : Op completedHilbert := E.P A * ((∑ j ∈ common d, C j) + ∑ j ∈ subtracted d, S j) * E.P A
  have hGraph (u : completedHilbert.E) (hu : boundedEnergy (base c) d u) (hc : finiteCount (base c) n u) :
      Graph G.operator u (F u) := by
    simpa only [F, C, S, N, W, R, D, P, mul_apply_eq_comp, add_apply, sum_apply, smul_apply] using
      hRead d n u hu hc
  have hC j (hj : j ∈ common d) :
      Function.Commute (Complex.I • C j : Op completedHilbert) (M.act (base c)) := by
    have hStart := hCommon d j hj
    exact signed_sandwich_motion (hD j hStart) (hK n j hStart) (hD j hStart)
  have hS j (hj : j ∈ subtracted d) :
      Function.Commute (Complex.I • S j : Op completedHilbert) (M.act (base c)) := by
    have hStart := hSubtracted d j hj
    have hN : Function.Commute (N j) (M.act (base c)) := by
      apply energy_multiplier_motion M (bbMul (narrow_borel c s j) (narrow_borel c s j))
      intro e
      change ((Complex.re ((s.χ j (e / c.mass) : ℂ) * (s.χ j (e / c.mass) : ℂ))) : ℂ) =
        (s.χ j (e / c.mass) : ℂ) * (s.χ j (e / c.mass) : ℂ)
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    have hW : Function.Commute (W j) (M.act (base c)) :=
      energy_multiplier_motion M (wide_borel c j) (fun e => by simp only [wide, Complex.ofReal_re])
    have hLeft : Function.Commute (P j * near j * middle j : Op completedHilbert) (M.act (base c)) :=
      ((hP j hStart).comp_left (hNear j hStart)).comp_left (hMiddle j hStart)
    have hRight : Function.Commute (middle j * near j * P j : Op completedHilbert) (M.act (base c)) :=
      ((hMiddle j hStart).comp_left (hNear j hStart)).comp_left (hP j hStart)
    have hR : Function.Commute (Complex.I • R j : Op completedHilbert) (M.act (base c)) :=
      signed_sandwich_motion hLeft (hT j hStart) hRight
    exact signed_polarized_motion M hN hW hR
  have hF : Function.Commute (Complex.I • F : Op completedHilbert) (M.act (base c)) :=
    signed_compression_motion M hA _ (signed_add_motion M
      (signed_sum_motion M (common d) C hC) (signed_sum_motion M (subtracted d) S hS))
  have he : F v = w :=
    (graphValue (hGraph v hv hn) hw.choose).symm.trans (graphValue hw hw.choose)
  refine ⟨F (M.act (base c) v), hGraph _ (M.energy hv) (M.count hn), ?_⟩
  exact (hF v).trans (congrArg (fun y => M.act (base c) (Complex.I • y)) he)

end QG.Scalar.Integration.RegisteredSplitting
