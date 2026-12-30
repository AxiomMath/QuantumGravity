import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsApply
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellCarrierColumns
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellConversion

/-! Columns and norm estimates for a signed step of the registered outer word. -/

noncomputable section

open Filter Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

def ShiftOuterFilling (c : Constants) (C D d ρ θ α β : ℝ) (v : completedHilbert.E) : Prop :=
  Supported (base c) v (fun _ k _ =>
    Body.energy c k ∈ Icc (d^(1-ρ)/C) (C*d^(1+ρ)) ∧
    (responseBandSums c (Icc (d^(-α)/D) (D*d^(-β))) k).1 ≤ d^(1-θ))

def ShiftOuterHard (c : Constants) (C C₀ d θ : ℝ) (v : completedHilbert.E) : Prop :=
  Supported (base c) v (fun _ k σ => ShiftHardShell c C C₀ d θ k σ)

def ShiftOuterTT (c : Constants) (H : ℝ) (v y : completedHilbert.E) : Prop :=
  ∀ {I : Set ℝ}, MeasurableSet I → I ⊆ Ioi H → ∀ p : Prop,
    Supported (base c) v (fun _ k σ => ResponseMaxTTIn c I k σ ↔ p) →
    Supported (base c) y (fun _ k σ => ResponseMaxTTIn c I k σ ↔ p)

def ShiftOuterStep (c : Constants) (H : ℝ) (U : completedHilbert.E → completedHilbert.E)
    (e : ℝ) (P Q : completedHilbert.E → Prop) : Prop :=
  ∀ v, P v → ∃ y, ‖y‖ ≤ ‖v‖ ∧ ‖U v-y‖ ≤ e*‖v‖ ∧ Q y ∧ ShiftOuterTT c H v y

namespace ShiftOuterStep

variable {c : Constants} {H H' e f : ℝ} {P Q R : completedHilbert.E → Prop}
  {U : completedHilbert.E → completedHilbert.E}

theorem threshold (h : ShiftOuterStep c H U e P Q) (hH : H ≤ H') :
    ShiftOuterStep c H' U e P Q := by
  intro v hv
  obtain ⟨y, hn, he, hy, ht⟩ := h v hv
  exact ⟨y, hn, he, hy, fun hI hSub p => ht hI (hSub.trans (Ioi_subset_Ioi hH)) p⟩

theorem from_stronger (h : ShiftOuterStep c H U e Q R) (hPQ : ∀ v, P v → Q v) :
    ShiftOuterStep c H U e P R :=
  fun v hv => h v (hPQ v hv)

theorem to_weaker (h : ShiftOuterStep c H U e P Q) (hQR : ∀ v, Q v → R v) :
    ShiftOuterStep c H U e P R := by
  intro v hv
  obtain ⟨y, hn, he, hy, ht⟩ := h v hv
  exact ⟨y, hn, he, hQR y hy, ht⟩

theorem error_mono (h : ShiftOuterStep c H U e P Q) (hEF : e ≤ f) :
    ShiftOuterStep c H U f P Q := by
  intro v hv
  obtain ⟨y, hn, he, hy, ht⟩ := h v hv
  exact ⟨y, hn, he.trans (mul_le_mul_of_nonneg_right hEF (norm_nonneg _)), hy, ht⟩

theorem of_fixed (h : ∀ v, P v → U v = v) : ShiftOuterStep c H U 0 P P := by
  intro v hv
  exact ⟨v, le_rfl, by rw [h v hv, sub_self, norm_zero, zero_mul], hv, fun _ _ _ hp => hp⟩

theorem trans {V : Unitary completedHilbert completedHilbert}
    (h : ShiftOuterStep c H U e P Q) (h' : ShiftOuterStep c H V f Q R) (hf : 0 ≤ f) :
    ShiftOuterStep c H (fun v => V (U v)) (e+f) P R := by
  intro v hv
  obtain ⟨y, hn, he, hy, ht⟩ := h v hv
  obtain ⟨z, hn', he', hz, ht'⟩ := h' y hy
  refine ⟨z, hn'.trans hn, ?_, hz, fun hI hSub p hp => ht' hI hSub p (ht hI hSub p hp)⟩
  calc
    ‖V (U v)-z‖ ≤ ‖V (U v)-V y‖+‖V y-z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖U v-y‖+‖V y-z‖ := by rw [← V.map_sub, V.norm_map]
    _ ≤ e*‖v‖+f*‖v‖ := add_le_add he (he'.trans (mul_le_mul_of_nonneg_left hn hf))
    _ = (e+f)*‖v‖ := (add_mul _ _ _).symm

theorem fixed_before {V : completedHilbert.E → completedHilbert.E}
    (h : ShiftOuterStep c H U e P Q) (hV : ∀ v, P v → V v = v) :
    ShiftOuterStep c H (fun v => U (V v)) e P Q := by
  intro v hv
  simp only [hV v hv]
  exact h v hv

theorem fixed_after {V : Unitary completedHilbert completedHilbert}
    (h : ShiftOuterStep c H U e P Q) (hV : ∀ v, Q v → V v = v) :
    ShiftOuterStep c H (fun v => V (U v)) e P Q := by
  simpa only [add_zero] using h.trans (of_fixed hV) le_rfl

end ShiftOuterStep

open private frequency_nonneg from QG.Scalar.Fields.Occupation.Rounding

private theorem outside_mono (c : Constants) {I J : Set ℝ} (hIJ : I ⊆ J) {n : ℕ} (k : Shell n) :
    (responseBandSums c J k).1 ≤ (responseBandSums c I k).1 := by
  simp only [responseBandSums]
  apply Finset.sum_le_sum
  intro i _
  by_cases hj : frequency c (k i) ∈ J
  · by_cases hi : frequency c (k i) ∈ I <;> simp [hj, hi, frequency_nonneg]
  · have hi : frequency c (k i) ∉ I := fun h => hj (hIJ h)
    simp [hi, hj]

theorem shiftOuterFilling_mono {c : Constants} {C C' D D' d ρ θ α β : ℝ}
    (hd : 0 < d) (hC : 0 < C) (hD : 0 < D) (hCC : C ≤ C') (hDD : D ≤ D')
    {v : completedHilbert.E} (h : ShiftOuterFilling c C D d ρ θ α β v) :
    ShiftOuterFilling c C' D' d ρ θ α β v := by
  intro n
  refine (h n).mono fun k hk σ hn => ?_
  obtain ⟨⟨hl, hu⟩, ho⟩ := hk σ hn
  have hBand : Icc (d^(-α)/D) (D*d^(-β)) ⊆ Icc (d^(-α)/D') (D'*d^(-β)) :=
    Icc_subset_Icc
      (div_le_div_of_nonneg_left (Real.rpow_nonneg hd.le _) hD hDD)
      (mul_le_mul_of_nonneg_right hDD (Real.rpow_nonneg hd.le _))
  exact ⟨⟨(div_le_div_of_nonneg_left (Real.rpow_nonneg hd.le _) hC hCC).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg hd.le _))⟩,
    (outside_mono c hBand k).trans ho⟩

theorem shiftOuterFilling_carrier {c : Constants} {C C₀ d ρ θ α β : ℝ}
    (hd : 1 ≤ d) (hC : 0 < C) (hα : α ≤ 247/1000) (hβ : 143/1000 ≤ β)
    {v : completedHilbert.E} (h : ShiftOuterFilling c C C d ρ θ α β v) :
    ShiftShellColumn c C C₀ d ρ θ v := by
  intro n
  refine (h n).mono fun k hk σ hn => Or.inl ⟨(hk σ hn).1, ?_⟩
  have hBand : Icc (d^(-α)/C) (C*d^(-β)) ⊆
      Icc (d^(-(247/1000 : ℝ))/C) (C*d^(-(143/1000 : ℝ))) :=
    Icc_subset_Icc
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hd (neg_le_neg hα)) hC.le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd (neg_le_neg hβ)) hC.le)
  exact (outside_mono c hBand k).trans (hk σ hn).2

theorem shiftOuterHard_carrier {c : Constants} {C C₀ d ρ θ : ℝ}
    {v : completedHilbert.E} (h : ShiftOuterHard c C C₀ d θ v) :
    ShiftShellColumn c C C₀ d ρ θ v :=
  fun n => (h n).mono fun _ hk σ hn => Or.inr (hk σ hn)

end QG.Scalar.Dynamics.Radiation
