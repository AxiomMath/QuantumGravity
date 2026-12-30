import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegMomentum
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveSpinSupport
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialTransfer

/-! Energy transfer on the physical occupation slices of a Cartesian Wick row. -/

noncomputable section
open Filter MeasureTheory Set QG.Recognition
open scoped InnerProductSpace Classical

namespace QG.Scalar.Scattering
open ScalarModel
open private trialAnnularChangedLegMap compressRow
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegRow
open private trialChangedLegEnergy from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegFree

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)

private abbrev ChangedSpectators (s d : ℕ) := ((Shell d × Spins d) × Shell s) × Spins s

private def trialChangedLegEnergyEvent (c : Constants) (s d j : ℕ) (b : ℝ) :
    Set (ChangedSpectators s d × Shell j) :=
  {z | (freeTotal c.hbar (Fin.append (Fin.append z.1.1.2 z.2) z.1.1.1.1)).1 ≤ b}

private theorem trialAnnularChangedLegInput_energy_ae (s d j : ℕ) (b : ℝ) (v : x.H.E) :
    let τ := trialAnnularSpectators V d
    let f := fun u : x.H.E => trialAnnularChangedLegMap s d hV j
      (trialAnnularFockLabelledInput x.F hV (s+j) d u)
    ∀ᵐ z ∂(trialChangedLegSpectators τ s).prod (volume : Measure (Shell j)),
      f (x.F.energy.P (Iic b) v) z = if z ∈ trialChangedLegEnergyEvent c s d j b then f v z else 0 := by
  rw [x.F.totalEnergy _ measurableSet_Iic]
  exact trialAnnularChangedLegInput_charge_ae x hV (measurable_fst measurableSet_Iic) s d j v

variable {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ}
variable (hR : 0 ≤ R) (hmK : ∀ a b, Measurable (K a b)) (hC : ∀ a b z, ‖K a b z‖ ≤ C)
variable (hK : ∀ a b {z}, K a b z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

set_option maxHeartbeats 750000 in
/-- The upper energy transfer of one occupation slice is bounded by the
energy of its outgoing changed legs, independently of its spectators. -/
theorem trialAnnularCartesianSlice_transfer (s d : ℕ) (r : ℝ)
    {E : ChangedSpectators s d → ℝ} (hE : Measurable E) (t : ℝ) :
    TrialTransferUp x.F.energy (trialAnnularFockSlice x.F hV (m+1) (n+2) s d r
      (trialAnnularChangedLegRow s d (m+1) (n+2) hV
        (spatialTrialActiveSpinRow c (trialChangedLegSpectators (trialAnnularSpectators V d) s)
          hE hR hmK hC hK t))) (c.hbar * ((m+1 : ℕ) : ℝ) * R) := by
  intro b
  let w₀ := c.hbar * ((m+1 : ℕ) : ℝ) * R
  let Qin := x.F.energy.P (Iic b)
  let Qout := x.F.energy.P (Iic (b+w₀))
  let τ := trialChangedLegSpectators (trialAnnularSpectators V d) s
  let A (j : ℕ) := (trialAnnularChangedLegMap s d hV j).comp
    (trialAnnularFockLabelledInput x.F hV (s+j) d)
  let T := spatialTrialActiveSpinRow c τ hE hR hmK hC hK t
  let V₀ := (A (m+1)).adjoint.comp (T.comp (A (n+2)))
  have hQ : Qout.adjoint = Qout := x.F.energy.symm _ measurableSet_Iic
  have h : Qout * V₀ * Qin = V₀ * Qin := by
    ext v : 1
    change Qout (V₀ (Qin v)) = V₀ (Qin v)
    apply ext_inner_left ℂ
    intro w
    have hqw : ⟪w, Qout (V₀ (Qin v))⟫_ℂ = ⟪Qout w, V₀ (Qin v)⟫_ℂ := by
      simpa only [hQ] using Qout.adjoint_inner_right w (V₀ (Qin v))
    rw [hqw]
    change ⟪Qout w, (A (m+1)).adjoint (T (A (n+2) (Qin v)))⟫_ℂ =
      ⟪w, (A (m+1)).adjoint (T (A (n+2) (Qin v)))⟫_ℂ
    rw [(A (m+1)).adjoint_inner_right, (A (m+1)).adjoint_inner_right, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    have hIn : ∀ᵐ z ∂τ.prod (volume : Measure (Shell (n+2))),
        z ∉ trialChangedLegEnergyEvent c s d (n+2) b → A (n+2) (Qin v) z = 0 := by
      filter_upwards [trialAnnularChangedLegInput_energy_ae x hV s d (n+2) b v] with z hz hn
      exact hz.trans (ite_eq_right hn)
    have hIO (u : ChangedSpectators s d) (k : Shell (m+1)) (l : Shell (n+2)) a e :
        K a e (k,l) ≠ 0 → (u,l) ∈ trialChangedLegEnergyEvent c s d (n+2) b →
          (u,k) ∈ trialChangedLegEnergyEvent c s d (m+1) (b+w₀) := by
      intro hk hl
      change (freeTotal c.hbar (Fin.append (Fin.append u.1.2 l) u.1.1.1)).1 ≤ b at hl
      change (freeTotal c.hbar (Fin.append (Fin.append u.1.2 k) u.1.1.1)).1 ≤ b+w₀
      rw [trialChangedLegEnergy] at hl ⊢
      have hsum : (∑ i, ‖k i‖) ≤ ((m+1 : ℕ) : ℝ) * R := by
        simpa using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hK a e hk).1 i)
      have hnonneg : 0 ≤ ∑ i, ‖l i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
      calc
        _ ≤ c.hbar * (((∑ i, ‖u.1.1.1 i‖) + ∑ i, ‖u.1.2 i‖) + ∑ i, ‖l i‖) + w₀ := by
          dsimp [w₀]
          nlinarith [mul_le_mul_of_nonneg_left hsum c.quantum.le,
            mul_nonneg c.quantum.le hnonneg]
        _ ≤ _ := add_le_add_left hl w₀
    have hOut := spatialTrialActiveSpinRow_support_ae c τ hE hR hmK hC hK t
      (A (n+2) (Qin v)) hIn hIO
    filter_upwards [hOut, trialAnnularChangedLegInput_energy_ae x hV s d (m+1) (b+w₀) w] with z hz hw
    change ⟪A (m+1) (Qout w) z, T (A (n+2) (Qin v)) z⟫_ℂ =
      ⟪A (m+1) w z, T (A (n+2) (Qin v)) z⟫_ℂ
    change A (m+1) (Qout w) z = if z ∈ trialChangedLegEnergyEvent c s d (m+1) (b+w₀)
      then A (m+1) w z else 0 at hw
    by_cases hmem : z ∈ trialChangedLegEnergyEvent c s d (m+1) (b+w₀)
    · rw [hw, ite_eq_left hmem]
    · rw [hz hmem, inner_zero_right, inner_zero_right]
  have hSlice : trialAnnularFockSlice x.F hV (m+1) (n+2) s d r
      (trialAnnularChangedLegRow s d (m+1) (n+2) hV T) =
      (trialDividedLadderFactor r (m+1) (n+2) s : ℂ) • V₀ := by
    simp only [trialAnnularFockSlice, trialAnnularChangedLegRow, compressRow, V₀, A,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  rw [hSlice]
  change Qout * _ * Qin = _ * Qin
  rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, h]

end QG.Scalar.Scattering
