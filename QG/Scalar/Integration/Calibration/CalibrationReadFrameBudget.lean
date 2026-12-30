import QG.Scalar.Integration.Calibration.CalibrationGraphDomains
import QG.Scalar.Integration.Calibration.SelectedCarrierPowerBudget

/-! The explicit energy-graph cost of the two cut Weyls and fitted map. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Recognition Canonical.BH.Calibration QG.Spectral
open QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian
open private densityColumns densityColumns_norm from QG.Scalar.Integration.Calibration.CalibrationStaticGraph

/-- The two weighted labels that enter the fixed-order cut Weyl estimate. -/
def cutWeylGraphCost (m : ℕ) (a b : ℝ) (f : Amp) : ℝ :=
  a * normAmp (weightAmp (labelWeight (m + 1)) f) +
    b * normAmp (weightAmp (labelWeight 0) f)

private theorem cutWeylGraphCost_nonneg (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (f : Amp) :
    0 ≤ cutWeylGraphCost m a b f :=
  add_nonneg (mul_nonneg ha (Real.sqrt_nonneg _)) (mul_nonneg hb (Real.sqrt_nonneg _))

set_option maxHeartbeats 1000000 in
/-- Preserve one chosen integer power with the explicit fixed-order
commutator estimate on the physical cut Weyl. -/
theorem cutWeyl_power_graphBound {c : Constants} {H : Hilbert} (E : Shear c)
    (S : Sectors H) (B : WhiteBasis) (m : ℕ) (hm : 0 < m) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (labelWeight (m + 1)) f) → Amplitude (weightAmp (labelWeight 0) f) →
      ∀ {v u : H.E}, Graph ((S.fock c.hbar).energy.power m) v u →
        (S.fock c.hbar).energy.graphBound m (E.W S B f v)
          (Real.exp (cutWeylGraphCost m a b f) * ‖u‖) := by
  let A := (S.fock c.hbar).energy
  have hA : PowerScale S c.hbar A := S.energyScale c.quantum
  obtain ⟨s, hs, hw⟩ := hA.inverse
  obtain ⟨a, ha, b, hb, h⟩ := E.realizes_symbol S hs _ (Removal.graphInverse_self hA.nonnegative) hw m
  refine ⟨a, ha, b, hb, fun {f} hf hf₁ hf₀ {v u} hu => ?_⟩
  have hStone := (Fields.generators_spec E S B hf).1
  obtain ⟨T, _, Q, _, _, hQ, hg, _, hcomm⟩ :=
    Removal.extend_realization c.quantum hA.nonnegative (hA.core zero_le_one)
      (h f hf hf₁ hf₀) (Fields.cut_graph E S B hf hStone)
  obtain ⟨y, hy, hyNorm⟩ := Removal.propagate_inverse hA.nonnegative hStone
    (Fields.cut_line E S B hf) m hm T Q hg hcomm 1 u
  rw [← (Removal.graphInverse_iff hA.nonnegative m v u).mp hu, one_smul] at hy
  refine ⟨y, (Removal.graphInverse_iff hA.nonnegative m _ _).mpr hy, ?_⟩
  rw [abs_one, mul_one] at hyNorm
  exact hyNorm.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hQ) (norm_nonneg _))

/-- A bound on the shifted-power images of one unitary gives the actual
unshifted operator on the pulled-back normal-state columns. -/
theorem state_pulledOperator_lp_of_powerBound {H : Hilbert} {E : Spectrum H}
    (U : Unitary H H) (ρ : State H) {q C : ℝ} (hC : 0 ≤ C)
    (u : lp (fun _ : ℕ => H.E) 2) (hu : ∀ i, Graph (E.power q) (ρ.vec i) (u i))
    (hU : ∀ {v w : H.E}, Graph (E.power q) v w → E.graphBound 1 (U v) (C * ‖w‖)) :
    ∃ z : lp (fun _ : ℕ => H.E) 2,
      (∀ i, Graph E.operator (U (ρ.vec i)) (U (z i))) ∧ ‖z‖ ≤ 1 + C * ‖u‖ := by
  choose y hy hNorm using fun i => hU (hu i)
  have hSum : Summable (fun i => ‖y i‖ ^ 2) := by
    have hIntegral : Summable (fun i => ‖u i‖ ^ 2) := by
      simpa using (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (hIntegral.mul_left (C ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hNorm i) 2
  let w : lp (fun _ : ℕ => H.E) 2 :=
    ⟨fun i => U.symm (y i), memℓp_gen (by simpa [U.symm.norm_map] using hSum)⟩
  have hw : ‖w‖ ≤ C * ‖u‖ := by
    simpa only [sub_zero] using operatorRemainder_norm_le w (0 : lp (fun _ : ℕ => H.E) 2) u hC
      (fun i => by simpa [w, U.symm.norm_map] using hNorm i)
  refine ⟨w - densityColumns ρ, fun i => ?_, ?_⟩
  · have hImage : U ((w - densityColumns ρ) i) = y i - U (ρ.vec i) := by
      change U (U.symm (y i) - ρ.vec i) = _
      rw [map_sub, U.apply_symm_apply]
    rw [hImage]
    apply (powerOne E _ _).mp
    simpa only [sub_add_cancel] using hy i
  · exact (norm_sub_le _ _).trans (by rw [densityColumns_norm, add_comm]; gcongr)

set_option maxHeartbeats 1000000 in
/-- The fitted factor map fixes the input order once. Both physical Weyls
are then estimated at that same integer order. -/
theorem calibrationReadFrame_pulledGraphBudget {c : Constants} {x : Realized c}
    {factors : Factors x} (hAssigned : Assigned x factors)
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = E.boundary S B) :
    ∃ m : ℕ, 0 < m ∧ ∃ A > (0 : ℝ), ∃ a > (0 : ℝ), ∃ b > (0 : ℝ),
      ∀ (ρ : State x.H) (u : lp (fun _ : ℕ => x.H.E) 2),
        (∀ i, Graph (x.F.energy.power m) (ρ.vec i) (u i)) →
        ∀ {f s : Amp}, shift s = 0 → Amplitude s → Amplitude f →
        Amplitude (weightAmp (labelWeight (m + 1)) s) → Amplitude (weightAmp (labelWeight 0) s) →
        Amplitude (weightAmp (labelWeight (m + 1)) f) → Amplitude (weightAmp (labelWeight 0) f) →
        let U := calibrationReadFrame E S B f s
        ∃ z : lp (fun _ : ℕ => x.H.E) 2,
          (∀ i, Graph x.F.energy.operator (U (ρ.vec i)) (U (z i))) ∧
          ‖z‖ ≤ 1 + A * Real.exp (cutWeylGraphCost m a b s + cutWeylGraphCost m a b f) * ‖u‖ := by
  obtain ⟨q, A, _, hA, hAssigned₁⟩ := hAssigned.2.2.2.1 1 zero_le_one
  obtain ⟨j, hj⟩ := exists_nat_ge q
  let m := j + 1
  have hm : 0 < m := Nat.succ_pos j
  have hqm : q ≤ (m : ℝ) := hj.trans (Nat.cast_le.mpr (Nat.le_succ j))
  obtain ⟨a, ha, b, hb, hCut⟩ := cutWeyl_power_graphBound E S B m hm
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hCut' {f : Amp} (hf : Amplitude f) (hf₁ : Amplitude (weightAmp (labelWeight (m + 1)) f))
      (hf₀ : Amplitude (weightAmp (labelWeight 0) f)) {v u : x.H.E}
      (hu : Graph (x.F.energy.power m) v u) :
      x.F.energy.graphBound m (E.W S B f v) (Real.exp (cutWeylGraphCost m a b f) * ‖u‖) := by
    rw [hF] at hu ⊢
    exact hCut hf hf₁ hf₀ hu
  refine ⟨m, hm, A, hA, a, ha, b, hb, fun ρ u hu {f s} hshift hs hf hs₁ hs₀ hf₁ hf₀ => ?_⟩
  let U := calibrationReadFrame E S B f s
  have hRecenter : x.F.D s = E.W S B s := by
    ext v
    rw [E.W_apply, hshift, E.twist_zero, hF]
    rfl
  apply state_pulledOperator_lp_of_powerBound U ρ
    (mul_nonneg hA.le (Real.exp_nonneg _)) u hu
  intro v w hw
  obtain ⟨v₁, hv₁, h₁⟩ := hCut' hs hs₁ hs₀ hw
  obtain ⟨v₂, hv₂, h₂⟩ := hCut' hf hf₁ hf₀ hv₁
  obtain ⟨v₃, hv₃, h₃⟩ := powerMono (freeOrbit x.F c.quantum).positive hqm hv₂
  obtain ⟨v₄, hv₄, h₄⟩ := hAssigned₁ ⟨E.W S B f (E.W S B s v), hv₃.choose⟩
  rw [hv₃.choose_spec] at h₄
  refine ⟨v₄, ?_, ?_⟩
  · simpa only [U, calibrationReadFrame, hRecenter, LinearIsometryEquiv.trans_apply] using hv₄
  · calc
      _ ≤ A * ‖v₂‖ := h₄.trans (mul_le_mul_of_nonneg_left h₃ hA.le)
      _ ≤ A * (Real.exp (cutWeylGraphCost m a b f) *
          (Real.exp (cutWeylGraphCost m a b s) * ‖w‖)) :=
        mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left h₁ (Real.exp_nonneg _))) hA.le
      _ = _ := by rw [Real.exp_add]; ring

end QG.Scalar.Integration
