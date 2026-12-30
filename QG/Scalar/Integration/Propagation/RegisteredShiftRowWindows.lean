import QG.Scalar.Integration.Propagation.RegisteredShiftBody
import QG.Scalar.Integration.Propagation.RegisteredShiftBodyWindow
import QG.Scalar.Integration.Propagation.RegisteredShiftBinding

/-! The calibrated section price and the original filling test hold on
the same closed span, including both signs of the internal projection.
The two dyadic conventions are covered by a single pair of constants. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredShift

open ScalarModel ScalarModel.BH Witness Boson Fields
open Canonical.BindingRanges (scale rowSpan)
open Canonical.BodyPlacement (Supported)
open Scattering.RadialRegistration (base)
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Binding.GlobalTableSpectrum (floor)
open QG.Scalar.Binding.GlobalRowSpans (SectionEnergyEnclosure energyWindow)
open QG.Scalar.Dynamics.Radiation.ShiftRows (bindingIndex)
open private cell_weight from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPreGraphOldBand

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {R₀ : ℝ}

private theorem row_energy {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {L : ℝ} {n m : ℕ} (h : SectionEnergyEnclosure p x L n) (hm : n ≤ m)
    {copy : Bool} {U : Set ℝ} {v : x.H.E} (hv : v ∈ rowSpan x p m copy U) :
    Supported x v (fun _ k _ => Body.energy c k ∈ energyWindow L m) := by
  intro d
  refine ae_all_iff.mpr fun σ => Scattering.fieldCut_span_support (x := x) σ _ ?_ hv
  rintro u ⟨l, g, hard, hOff, hWave⟩
  by_cases hd : d = l + 3
  · subst d
    filter_upwards [hWave] with k hk hne
    rw [hk] at hne
    exact h m hm copy hard l U g k σ hne
  · filter_upwards [hOff d hd] with k hk hne
    exact (hne (congrFun hk σ)).elim

private theorem binding_weight {m : ℕ} (hm : 1 ≤ m) :
    scale m ^ (5/3 : ℝ) ∈ Icc ((1/10 : ℝ) ^ (5/3 : ℝ) * r (bindingIndex m) ^ (5/3 : ℝ))
      ((4:ℝ) ^ (5/3 : ℝ) * r (bindingIndex m) ^ (5/3 : ℝ)) := by
  obtain ⟨lo, hi⟩ := scale_log_bounds hm
  have hr : 0 ≤ r (bindingIndex m) := by unfold r; positivity
  rw [← Real.mul_rpow (by norm_num : 0 ≤ (1/10:ℝ)) hr,
    ← Real.mul_rpow (by norm_num : 0 ≤ (4:ℝ)) hr]
  exact ⟨Real.rpow_le_rpow (by positivity)
    ((mul_le_of_le_one_left hr (by norm_num)).trans lo) (by norm_num),
    Real.rpow_le_rpow (hr.trans lo)
      (hi.trans (mul_le_mul_of_nonneg_right (by norm_num) hr)) (by norm_num)⟩

/-- All placed rows on the marked family, before taking the sum
defining the old column or applying either unilateral shift. -/
theorem row_windows (c : Constants) (hR : Real.exp 1 ≤ R₀) (top : ℝ)
    (order : ResponseRetainedRow ≃ ℕ) {w : ℝ → ℝ} (hw : subpower atTop id w 0) :
    ∀ᶠ C : ℝ in atTop, ∀ hC : 1 ≤ C, ∀ᶠ K : ℝ in atTop, ∀ᶠ B₀ : ℝ in atTop,
      ∀ᶠ n : ℕ in atTop,
      let R := rows c hC hR top order K w
      ∀ (P : Unitary completedHilbert completedHilbert),
        (∀ v, Supported (base c) v (fun d k σ => ¬ R.low d k σ) → P v = v) →
      ∀ {τ : ℝ} {S : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) radiusCalibration τ}
        (_T : QG.Scalar.Binding.PrivateBinding.Table S n),
        (∀ m ≥ floor n, ∀ copy v, v ∈ rowSpan (base c) radiusCalibration m copy univ →
          Supported (base c) (P v) (R.Window B₀ (bindingIndex m))) ∧
        ∀ a : Canonical.MovingProduct.Cell, floor n ≤ a.scaleIndex →
          ∀ v, v ∈ rowSpan (base c) radiusCalibration a.scaleIndex true univ →
            Supported (base c) (P v) (R.Window B₀ a.dyad) := by
  let L := radiusCalibration.κ ^ (-8/3 : ℝ)
  let l := (1/10:ℝ) ^ (5/3 : ℝ)
  let u := (4:ℝ) ^ (5/3 : ℝ)
  have hL : 0 < L := Real.rpow_pos_of_pos radiusCalibration.price.1 _
  have hl : 0 < l := by unfold l; positivity
  have hu : 0 < u := by unfold u; positivity
  filter_upwards [body_window c hl hu (by positivity : 0 < L * l / 4)
    (by positivity : 0 < 2 * L * u) hR top order hw] with C h₀ hC
  filter_upwards [h₀ hC] with K h₁
  filter_upwards [h₁] with B₀ h₂
  obtain ⟨M, hM⟩ := eventually_atTop.mp h₂
  filter_upwards [eventually_ge_atTop M] with n hn R P off τ S T
  have single (m : ℕ) (hm : floor n ≤ m) (j : ℕ)
      (price : scale m ^ (5/3 : ℝ) ∈ Icc (l * r j ^ (5/3 : ℝ)) (u * r j ^ (5/3 : ℝ)))
      (copy : Bool) (v : completedHilbert.E) (hv : v ∈ rowSpan (base c) radiusCalibration m copy univ) :
      Supported (base c) (P v) (R.Window B₀ j) := by
    have hnm := (le_max_right 1024 n).trans hm
    have hD := row_energy T.energy hnm hv
    have hBody := row_body (base c) radiusCalibration ((le_max_left 1024 n).trans hm) hv
    have both : Supported (base c) v (fun d k σ => ¬ R.low d k σ ∧ R.Window B₀ j d k σ) := by
      intro d
      filter_upwards [hD d, hBody d] with k hk ht σ hσ
      obtain ⟨lo, hi⟩ := hk σ hσ
      obtain ⟨rest, tt⟩ := ht σ hσ
      refine hM m (hn.trans hnm) j price ⟨?_, ?_⟩ rest tt
      · rw [div_mul_eq_mul_div, mul_assoc]
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left price.1 hL.le)
          (by norm_num)).trans lo
      · rw [mul_assoc (2 * L)]
        exact hi.trans (mul_le_mul_of_nonneg_left price.2 (by positivity))
    rw [off v (fun d => (both d).mono fun _ hk σ hσ => (hk σ hσ).1)]
    exact fun d => (both d).mono fun _ hk σ hσ => (hk σ hσ).2
  exact ⟨fun m hm => single m hm _ (binding_weight
      ((by decide : 1 ≤ 1024).trans ((le_max_left 1024 n).trans hm))),
    fun a ha => single a.scaleIndex ha a.dyad (cell_weight
      ((by decide : 10 ≤ 1024).trans ((le_max_left 1024 n).trans ha))) true⟩

end QG.Scalar.Integration.RegisteredShift
