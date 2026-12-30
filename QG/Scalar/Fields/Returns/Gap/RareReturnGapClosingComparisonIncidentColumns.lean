import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonIdentity
import QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

/-! The reached and free incident columns in the same displaced frame. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private flight_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor

variable {c : Constants} {x : Realized c}

/-- The ordinary displacement removed from the free incident column is
exactly the freely transported opening displacement at the signed date. -/
theorem rareReturn_closing_incident_free_cancel (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (t b : ℝ) {g : Amp} (hg : Amplitude g) (u : x.H.E) :
    let q := freeFlight t g
    S.displacement (-((b : ℂ) • q))
      (x.F.free t (S.displacement ((b : ℂ) • g) u)) = x.F.free t u := by
  intro q
  have hbg := amplitude_smul (b : ℂ) hg
  have hbq := amplitude_smul (b : ℂ) (freeFlight_valid t hg)
  rw [hF, S.free_displacement c.quantum t hbg, flight_smul]
  simpa only [q, neg_neg] using
    S.displacement_inv (amplitude_neg hbq) ((S.fock c.hbar).free t u)

/-- The exact first kick uses a single ordinary displacement, followed in
the centered frame by the actual scalar, quadratic-strength drift, and
linear-strength quadratic. -/
theorem rareReturn_closing_incident_opening_split (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) {g : Amp} (hg : Amplitude g) (b : ℝ) :
    let τ := -1 / c.hbar
    let P := A.form (shift g)
    let a := wave τ (b^3 * P.r)
    let k := S.M (b^2 • P.drift τ) (P.quadraticPart.action S B (τ*b) S.vac)
    A.W S B ((b : ℂ) • g) S.vac = a • S.displacement ((b : ℂ) • g) k := by
  intro τ P a k
  have hScalar : (A.form (shift ((b : ℂ) • g))).r = b^3 * P.r := by
    rw [shift_smul b hg]
    exact (A.moment_coeff b (shift g) 0 0).2.2
  rw [A.W_apply]
  change S.displacement ((b : ℂ) • g) ((A.form (shift ((b : ℂ) • g))).action S B τ S.vac) = _
  rw [WickForm.action_split, hScalar, A.wick_drift_smul hg, A.wick_quadratic_smul S B hg, map_smul]

/-- The two incident columns have the identical centered opening input
and scalar. The reached column conjugates the registered map by the
ordinary displacement at each date. The free column is its exact free
flight in the same comoving frame. -/
theorem rareReturn_closing_incident_centered_columns (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (L t b : ℝ) {g : Amp} (hg : Amplitude g) :
    let q := freeFlight t g
    let τ := -1 / c.hbar
    let P := A.form (shift g)
    let a := wave τ (b^3 * P.r)
    let k := S.M (b^2 • P.drift τ) (P.quadraticPart.action S B (τ*b) S.vac)
    let U := x.J.trans x.energyMap
    let D := (x.F.scaling L).symm
    let W := A.W S B ((b : ℂ) • g) S.vac
    let G₀ (v : x.H.E) := S.displacement (-((b : ℂ) • g)) (U (S.displacement ((b : ℂ) • g) v))
    let G₁ (v : x.H.E) := S.displacement (-((b : ℂ) • q)) (U.symm (S.displacement ((b : ℂ) • q) v))
    D (S.displacement (-((b : ℂ) • q)) (U.symm (x.F.free t (U W)))) =
      a • D (G₁ (x.F.free t (G₀ k))) ∧
    D (S.displacement (-((b : ℂ) • q)) (x.F.free t W)) =
      a • D (x.F.free t k) := by
  intro q τ P a k U D W G₀ G₁
  have hW : W = a • S.displacement ((b : ℂ) • g) k :=
    rareReturn_closing_incident_opening_split A S B hg b
  have hq := amplitude_smul (b : ℂ) (freeFlight_valid t hg)
  have hFree (v : x.H.E) :
      S.displacement ((b : ℂ) • q)
          (x.F.free t (S.displacement (-((b : ℂ) • g)) v)) = x.F.free t v := by
    have hLabel : freeFlight t (-((b : ℂ) • g)) = -((b : ℂ) • q) := by
      rw [← neg_smul, flight_smul, neg_smul]
    rw [hF, S.free_displacement c.quantum t (amplitude_neg (amplitude_smul (b : ℂ) hg)), hLabel]
    exact S.displacement_inv hq _
  constructor
  · rw [hW]
    simp only [map_smul, G₀, G₁, hFree]
  · rw [hW]
    simp only [map_smul]
    rw [rareReturn_closing_incident_free_cancel S hF t b hg k]

end QG.Scalar.Fields
