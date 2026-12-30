import QG.Scalar.Dynamics.Einstein.Opening.OpeningUnitRow
import QG.Scalar.Dynamics.Einstein.Opening.OpeningValues
import QG.Scalar.Fields.Newton.Cubic.NewtonNearPrice
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity

/-! `sp:II:relative`. At T = L e, remove the far shells and apply both lower-edge prices on
the original incident column. The error in the scalar is relative to e even when the
direction varies. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay QG.Spectral
open Canonical.CellRegion (scale)
open QG.Scalar.Laboratory (newtonSignedValue newton_lower_label)
open Geometry.Dirichlet (amplitude_norm_of_X)
open private trialShellBounds_operator_congr from QG.Scalar.Fields.Transfers.MovingOrderedWaitRegisteredWait

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
    (D : TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass))

/-- The five-row graph before rounding. The scalar is chosen before
the graph input and all the support tests. -/
theorem opening_unit_trial (ha : a ≤ openingScaleCap c)
    (hP : P.controls) (hC : 0 < C₀) (hb : Tendsto (fun j => (b j : ℝ)) atTop atTop)
    (hℓ : Tendsto ℓ atTop atTop) (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    (hCost : ∀ᶠ r in atTop, newtonWickCost c a (fun j => b j) ℓ (d.windows.stage r) ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > (0:ℝ), ∀ᶠ T : ℝ in atTop,
      ∀ {L : ℝ}, 0 < L → ∀ {g : Amp}, Amplitude g → X 2 (toEnergy c g) →
        xNorm 2 (toEnergy c g) ≤ ρ → L * normAmp (toEnergy c g)^2 = T →
        let f := newtonShellLabel g L T
        Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
        X 2 (toEnergy c f) → normAmp (toEnergy c f)^2 = 1 →
        normAmp (weightAmp (labelWeight 17) f) ≤ T^(1/1024:ℝ) →
        ∃ t : ℝ, |t-1| ≤ ε ∧ ∀ {v : x.H.E} {N : ℝ}, (S.fock c.hbar).energy.graphBound 16 v N →
          let u := S.scaling T (S.displacement (T • f) v)
          (∃ y, ‖u-y‖ ≤ (T^12)⁻¹*N ∧
            ∀ n, ∀ᵐ k ∂volume, S.wave n y k ≠ 0 →
              k ∉ windowSet c d.windows n ∧ ¬CellRegion.carrier c d.windows A.carrierStart k ∧ 5 ≤ n) →
          ∃ w, Graph D.operator u w ∧ ‖w - (T*t) • u‖ ≤ T^(1/128:ℝ)*N := by
  obtain ⟨ρ,hρ,values⟩ := opening_unit_values d P ha hP hC hb hℓ S hFree hε
  have D' : TrialShellBounds (S.fock c.hbar).energy (P.rows d) (c.mass*a)
      (24*(c.mass/4800)/c.mass) := hFree ▸ D
  have hOp : D'.operator = D.operator := trialShellBounds_operator_congr
    (congrArg (fun F : Fock x.H c.hbar => F.energy.operator) hFree.symm) D D'
  obtain ⟨K,hK,near⟩ := newton_near_shell (c := c) S D' one_pos
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [values, near, opening_unit_row d P hP hC hb S hFree hCost,
    newton_near_price (H := x.H) hK, eventually_ge_atTop (1:ℝ)] with T scalar fit row price hT
  intro L hL g hg hX hSize hEq f hf hw hy hUnit h₁₇
  have hY := (amplitude_norm_of_X hy).1
  have hLow := (newton_lower_label (by decide : 2 ≤ 17) hf (hw 17)).2.trans h₁₇
  have hHigh := h₁₇.trans (Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (1/1024:ℝ) ≤ 1/4))
  obtain ⟨I,hCard,hI,read⟩ := fit hf hw hY hHigh hUnit.ge
  let r := newtonSignedValue d P f T
  have hRows (i : ℕ) (hi : i ∈ I) := scalar hL hg hX hSize hEq hf hw hy hUnit i
    (by simpa only [hUnit,mul_one,scale] using (hI i).mp hi)
  let e := normAmp (toEnergy c f)^2
  refine ⟨e + ∑ i ∈ I, r i,?_,?_⟩
  · rw [show e = 1 from hUnit,add_sub_cancel_left]
    calc
      _ ≤ ∑ i ∈ I, |r i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ I, ε/5 := Finset.sum_le_sum fun i hi => (hRows i hi).1
      _ = (I.card : ℝ) * (ε/5) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ 5*(ε/5) := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)
      _ = ε := by ring
  intro v N hv u hCut
  obtain ⟨z,hz,hzN⟩ := hv
  have hN := (norm_nonneg z).trans hzN
  obtain ⟨y,_,hFreeCost,w,hwOp,hwErr⟩ := read hz
  rw [hOp] at hwOp
  have hLeft := hFreeCost.trans (mul_le_mul_of_nonneg_left hzN
    (add_nonneg zero_le_one (mul_nonneg hK (Real.sqrt_nonneg _))))
  have hRight : ‖w - (y + ∑ i ∈ I, P.rows d i u)‖ ≤ (T^3)⁻¹*N :=
    hwErr.trans (mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_right₀ hT (by decide)))
      hzN (norm_nonneg _) (by positivity))
  refine ⟨w,hwOp,price I hCard e r u w y (fun i => P.rows d i u)
    hN hN (Real.sqrt_nonneg _) (le_mul_of_one_le_left hN (Real.one_le_rpow hT (by norm_num)))
    hLow hLeft hRight ?_⟩
  intro i hi
  exact row hf hw hY hUnit hHigh hLow i ((hI i).mp hi) ⟨z,hz,hzN⟩ hCut (hRows i hi).2

end QG.Scalar.Dynamics.Einstein
