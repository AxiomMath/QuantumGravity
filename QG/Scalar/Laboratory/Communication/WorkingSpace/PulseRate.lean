import QG.Scalar.Laboratory.Communication.WorkingSpace.PulseGraph
import QG.Scalar.Laboratory.Communication.WorkingSpace.PulseDifference
import QG.Scalar.Laboratory.Communication.Controllers.ControllerOrders

/-! The installed and ordinary pulse columns are compared in the
comoving frame. The bound is summable over the original low input. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson OccupationSeries

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w₀ : Field x} {n : ℕ}
  {ι κ : Type} [Fintype ι] [Fintype κ]
  {q p : ι → Amp} {q' p' : ℕ → ι → Amp} {f : Amp} {f' : ℕ → Amp}

private theorem pilot_difference (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (w : Field x) (hf : ReferenceLabel f' f) :
    ∃ ζ : ℕ → ℝ, RapidError ζ ∧ ∀ᶠ j : ℕ in atTop,
      RowDifference (S.jointEnergy c.hbar 1) ((S.scaling (physicalS j)).trans x.J) 1 (ζ j)
        (unitaryOp (w.W (dilate (physicalS j) (f' j)))) (unitaryOp (S.displacement f)) := by
  obtain ⟨ζ, hζ, hW⟩ := eventually_weyl_differences x A S B hx w
  refine ⟨ζ, hζ, ?_⟩
  filter_upwards [hf.budget 5, hW] with j h hj
  have hn := h.2.2.2.2.trans (show (physicalS j)⁻¹ ≤ 2 * (physicalS j)⁻¹ from
    le_mul_of_one_le_left (by unfold physicalS; positivity) (by norm_num))
  simpa only [add_zero, one_pow, mul_one] using
    (hj.2 0 le_rfl (f' j) f h.1 hf.1 h.2.1 hf.2.1
      (by simpa only [add_zero, mul_one] using h.2.2.2.1)
      (by simpa only [add_zero, mul_one] using hn)).2

/-- Any choice of physical oscillator columns implementing these exact
labels works, even if selected after the ordinary reference columns. -/
theorem eventually_pulseDifference (E₀ : Equipment w₀ 1 n) (w : Field x)
    (hJ : x.J E₀.B.vac = x.o)
    (hq : ∀ i, ReferenceLabel (fun j => q' j i) (q i))
    (hp : ∀ i, ReferenceLabel (fun j => p' j i) (p i))
    (hf : ReferenceLabel f' f) (a : κ → ι → ℕ) (z : κ → ℂ) :
    ∃ R : ℕ → ℝ, RapidError R ∧ ∀ᶠ j : ℕ in atTop,
      ∀ D' D : Columns x.H (ι → ℕ),
      PhysicalLadders w j (q' j) (p' j) D' → FreeLadders w q p D →
      ∀ b : ι → ℕ, ‖pulseColumn D' a z (w.W (dilate (physicalS j) (f' j))) x.o b -
        x.J (E₀.B.scaling (physicalS j)
          (pulseColumn D a z (E₀.B.displacement f) x.o b))‖ ≤ R j * decay b := by
  let S := E₀.B
  let k := compareDepth ι
  let m := max k (priceDepth ι 1)
  have h₁ : 1 ≤ m := (le_max_left 1 _).trans (le_max_left k _)
  have h₅ : 5 ≤ 2*m+3 := by omega
  have hF : 2*k+3 ≤ 2*m+3 := by unfold m; omega
  have hD : 2*priceDepth ι 1+3 ≤ 2*m+3 := by unfold m; omega
  obtain ⟨r, hField⟩ := eventually_fieldPrices E₀.a S E₀.b E₀.hx w k
  obtain ⟨d, hDamp⟩ := eventually_damped E₀.a S E₀.b E₀.hx w ι 1
  obtain ⟨u, hUnit⟩ := eventually_unitPrices E₀.a S E₀.b E₀.hx w ι 1
  obtain ⟨δ, hδ, hDiff⟩ := eventually_unitDifferences E₀.a S E₀.b E₀.hx w ι
  obtain ⟨ζ, hζ, hPilot⟩ := pilot_difference E₀.a S E₀.b E₀.hx w hf
  let d₁ := differenceDegree ι
  let d₀ := unitDegree ι 1
  have hMat := ((hδ.mul_left (PolynomialPrice.const 2)).mul_right
    (dampingCost_polynomial ι r (matrixDampingOrder ι d₁))).sqrt.mul_left
      (PolynomialPrice.const (pulseWeight a z d₁))
  have hW := ((hζ.mul_left (PolynomialPrice.const (pulseWeight a z d₀))).mul_right
    (PolynomialPrice.monomial u)).mul_right (PolynomialPrice.monomial d)
  refine ⟨_, hMat.add hW, ?_⟩
  filter_upwards [hField, hDamp, hUnit, hDiff, hPilot,
    eventually_axisBudget (a := q') hq (2*m+3), eventually_axisBudget (a := p') hp (2*m+3),
    eventually_ge_atTop 1] with j hPrices hDamped hUnits hCompare hZ hQ hP hj D' D hL' hL b
  have hBase : 1 ≤ (j : ℝ)^r := one_le_pow₀ (by exact_mod_cast hj)
  have hL₀ : 1 ≤ physicalS j := one_le_pow₀ (by norm_num)
  let U := (S.scaling (physicalS j)).trans x.J
  have hVac : U x.o = x.o := by
    have ho : x.o = S.vac := by
      have h := x.Q.vacuum
      change x.o = x.θ.boundary.fock.o at h
      rw [E₀.hx] at h
      exact h
    change x.J (S.scaling (physicalS j) x.o) = x.o
    conv_lhs => rw [ho, S.scaling_vac (zero_lt_one.trans_le hL₀)]
    exact hJ
  have hMatrix := (hCompare.2 (hQ.1.lower h₅) (hP.1.lower h₅) (hQ.2.1.lower h₅)
    (hP.2.1.lower h₅) hQ.2.2 hP.2.2 D' D hL').2 hL
  obtain ⟨y, hy, he⟩ := (hDamped (hQ.2.1.lower hD) (hP.2.1.lower hD) D).2 hL x.o 1
    (E₀.vacuum_joint_orders _)
  rw [mul_one] at hy
  have hRight := (hUnits (hQ.2.1.lower h₅) (hP.2.1.lower h₅) D).2 hL
  have h := pulseColumn_difference_le_decay D' D U (physicalSpectrum_nonnegative x S)
    (S.joint_nonnegative c.quantum zero_le_one) hL'.2 hL.2 d₁ hBase hCompare.1
    (le_max_right 1 _) (hPrices (hQ.1.lower hF)).1 (hPrices (hP.1.lower hF)).1
    (hPrices (hQ.2.1.lower hF)).2 (hPrices (hP.2.1.lower hF)).2
    (fun _ _ hv => physicalSpectrum_scaling_graphBound x S hL₀ hv) hMatrix
    (E₀.vacuum_joint_orders _) (by positivity) hRight hy he a z _ _ hZ b
  rw [hVac] at h
  exact h

end QG.Scalar.Measurements.Laboratory
