import QG.Scalar.Laboratory.Communication.Probes.PhysicalSymbol
import QG.Scalar.Laboratory.Communication.Probes.ProbePlane
import QG.Boson.Removal.Spin
import QG.Scalar.Fields.Returns.Closing.RareReturnSupportedShear

/-! Specialize a supported shear representative to the deterministic
time probe. All slots are in physical momentum measure on a single
cut, before taking any limit. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {H : Hilbert}

open ProbeTerm
open private firstLeg_mem_bound from QG.Boson.PlaneSquare
open private integral_firstLeg from QG.Boson.Removal.Spin

abbrev PlaneFamily := ℕ → Space3 → Spins 3 → MomentumPair → ℂ

/-- The factor three comes from the quadratic difference of the
cubic shear. The factor −1/ℏ is in the field combination. -/
def shearPlane (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (R : Smoothing) : PlaneFamily :=
  fun n r i p =>
    let f := amplitude c.hbar (labSplitAxes c 1 (labSplitBump R n r) 0)
    3 * firstLeg (i 0) (fun k => K k i) (frameRep (shift f)) p

theorem represents_shearPlane (A : Shear c) {C : ℝ} {K : Shell 3 → Spins 3 → ℂ}
    (hK : ∀ i, Measurable fun k => K k i)
    (hB : ∀ k i j, ‖K k i‖ ≤ C * shellMajorant A.cut.first (k j))
    (hEval : ∀ u v w : realFrameSpace, A.A u v w =
      (∑ i : Spins 3, ∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => K k i)
        (frameRep u) (frameRep v) (frameRep w) p).re)
    (R : Smoothing) (n : ℕ) (r : Space3) :
    Represents (timeForm A (labSplitBump R n r)) (shearPlane c K R n r) := by
  let d := shift (amplitude c.hbar (labSplitAxes c 1 (labSplitBump R n r) 0))
  constructor
  · intro i
    have hL := firstLeg_mem_bound (i 0) (hK i)
      ((shellMajorant_mem A.cut.first).const_mul C) (fun k => hB k i 1)
      (frameRep_real d).1
    exact hL.1.const_mul 3
  · intro u v
    change (A.form d).B u v = _
    rw [A.form_B, hEval, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_firstLeg, ← Complex.re_ofReal_mul, ← integral_const_mul]
    congr 2
    funext p
    simp only [shearPlane, d, Complex.ofReal_ofNat, mul_assoc]

end QG.Scalar.Measurements.Laboratory
