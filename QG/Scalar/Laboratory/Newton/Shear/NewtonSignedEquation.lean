import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedRow
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedRate

/-! One exponential price for the actual signed displacement equation
throughout a positive energy interval. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {U : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c U)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
    (S : Sectors x.H)

/-- The same dyads and first variations give the equation and each
unpropagated row. The rate is read at that dyad's actual stage. -/
def NewtonSignedEquation (rate : ℕ → ℝ) (C L : ℝ) (f : ℝ → Amp) (u : ℝ) : Prop :=
  let h := toEnergy c (f u)
  let e := normAmp h ^ 2
  let B := newtonSignedValue d P (f u) L
  ∃ (I : Finset ℕ) (D : ℕ → Amp),
    (∀ i, i ∈ I ↔ L*e/4 ≤ c.mass*a*scale i ∧ c.mass*a*scale i ≤ 4*(L*e)) ∧
    HasDerivAt (fun s => ampLp (weightAmp (labelWeight 1) (L • f s)))
      (ampLp (weightAmp (labelWeight 1) (newtonSignedVelocity c (f u) L I D))) u ∧
    (‖flux h‖ < e + ∑ i ∈ I, B i → ∀ i ∈ I,
      NewtonSignedRow c S (P.rows d i) L (C * (1 + |rate (d.windows.stage (scale i))|))
        (B i) (f u) (D i))

/-- One price works before choosing the trajectory, the date, the
incident vector and the linear columns. The exponential absorbs
the projected third terms and the sum over all active dyads. -/
theorem newton_signed_equation {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) d.windows first)
    {lo hi C : ℝ} (hlo : 0 < lo) (hC : 0 ≤ C) (t : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∃ M ≥ (0:ℝ), Real.exp (|t| * M + 1) ≤ L^(1/64:ℝ) ∧
      ∀ {f : ℝ → Amp} {u : ℝ}, normAmp (toEnergy c (f u))^2 ∈ Icc lo hi →
        NewtonSignedEquation d P S rate C L f u →
        ∀ D : ℝ, NewtonSignedVariation d P S D L 320 M
          ((1 + L^(1/(16*320):ℝ))^(320:ℝ) * Real.exp (|t| * M + 1)) f u := by
  have ha := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) A.a_pos
  have hh := inv_pos.mpr c.quantum
  filter_upwards [newton_signed_rate windows (B := hi) ha hlo (add_nonneg hC hh.le) t,
    newton_signed_rows c S] with L price collect
  obtain ⟨M,hM,ht,bounds⟩ := price
  refine ⟨5*M,by positivity,ht,?_⟩
  intro f u hEnergy equation D I hI hNear hFlux
  obtain ⟨I',g,hList,hd,row⟩ := equation
  have eq : I' = I := Finset.ext fun i => (hList i).trans (hNear i).symm
  subst I'
  have rows := row hFlux
  let μ (i : ℕ) := C * (1 + |rate (d.windows.stage (scale i))|)
  have hRate (i : ℕ) (hi : i ∈ I) : μ i + c.hbar⁻¹ ≤ M := by
    obtain ⟨left,right⟩ := (hNear i).mp hi
    refine le_trans ?_ (bounds _ hEnergy i left right)
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right hh.le
      (le_add_of_nonneg_right (abs_nonneg _)))
  refine ⟨g,fun i hi => ⟨(rows i hi).1,(rows i hi).2.1,(rows i hi).2.2.1⟩,hd,?_⟩
  intro v y hv hy hN l hl
  exact collect hM (Real.exp_pos _) ht hI hRate rows v y hv hy hN l (fun i hi => (hl i hi).2)

end QG.Scalar.Laboratory
