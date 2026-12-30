import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentumWindow
import QG.Scalar.Fields.Flight.Columns.FlightFrameTranslatedSum

/-! All lower symbols and both correction rows use a common
compact momentum cutoff. A vanishing zeroth entry leaves the
full central coefficient of order at most l⁻². -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000


open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}


open QG.Scalar.Measurements.Stations

local notation "Phase" => Space3 × Space3

variable {m : ℕ}

def flightFrameWindowSeries (l : ℝ) (F : Fin (m+1) → Space3 → Space3 → ℂ)
    (z w : Phase) : ℂ :=
  ∑ r, (l⁻¹)^(2*r.val) • (flightFrameWindow (z.2+w.2) * F r (z.1+w.1) (z.2+w.2))

private theorem series_small {l : ℝ} (hl : 1 ≤ l) {a : Fin (m+1) → ℂ} (ha : a 0 = 0)
    {C : ℝ} (hC : C ≤ l) (h : ‖∑ r, (l⁻¹)^(2*(r.val-1)) • a r‖ ≤ C) :
    ‖∑ r, (l⁻¹)^(2*r.val) • a r‖ ≤ C*(l⁻¹)^2 ∧ C*(l⁻¹)^2 ≤ l⁻¹ := by
  have hl₀ := zero_lt_one.trans_le hl
  have he : (∑ r, (l⁻¹)^(2*r.val) • a r) =
      (l⁻¹)^2 • (∑ r, (l⁻¹)^(2*(r.val-1)) • a r) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r = 0
    · rw [hr,ha,smul_zero,smul_zero,smul_zero]
    have hpos : r.val ≠ 0 := fun h => hr (Fin.ext h)
    rw [smul_smul,← pow_add,show 2 + 2*(r.val-1) = 2*r.val by omega]
  rw [he,norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_comm]
  refine ⟨mul_le_mul_of_nonneg_right h (sq_nonneg _),?_⟩
  refine (mul_le_mul_of_nonneg_right hC (sq_nonneg _)).trans_eq ?_
  rw [pow_two,← mul_assoc,mul_inv_cancel₀ hl₀.ne',one_mul]

theorem flight_frame_window_series {ι : Type} [Fintype ι]
    {F : ι → Fin (m+1) → E → Space3 → Space3 → ℂ}
    {G : ι → Fin (m+1) → Space3 → ℂ}
    (h : ∀ i r, FlightFrameSeparable I (F i r) (G i r)) (hI : IsOpen I)
    {K : Set E} (hK : IsCompact K) (hKI : K ⊆ I) :
    ∃ T : ℕ → ℝ, (∀ n, 0 ≤ T n) ∧ ∀ᶠ l : ℝ in atTop,
      let H := fun t z i => flightFrameWindowSeries l (fun r => F i r t) z
      (∀ i n, ContinuousOn (fun p : E × Phase => iteratedFDeriv ℝ n (H p.1 p.2 i) 0)
        (K ×ˢ univ)) ∧
      ∀ t ∈ K, ∀ z i,
        (∀ d : ℝ, ∀ k : ℕ, PilotGrazingSymbolBounds l d k 0 0 T (H t z i)) ∧
        (F i 0 t z.1 z.2 = 0 → ‖H t z i 0‖ ≤ T 0*(l⁻¹)^2 ∧ T 0*(l⁻¹)^2 ≤ l⁻¹) := by
  obtain ⟨hχ,hcomp,hzero,_⟩ := flight_frame_window
  choose U hU hBound using fun i => flight_frame_translated_sum (h i) hI hK hKI hχ hcomp hzero
  let T := fun n => ∑ i, U i n
  have hT (n) : 0 ≤ T n := Finset.sum_nonneg fun i _ => hU i n
  have hUT (i n) : U i n ≤ T n :=
    Finset.single_le_sum (fun a _ => hU a n) (Finset.mem_univ i)
  refine ⟨T,hT,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (T 0)] with l hl hlT
  intro H
  have hpow (r : ℕ) : |(l⁻¹)^r| ≤ 1 := by
    have hl₀ := zero_le_one.trans hl
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl)
  have hEst (i) := hBound i (fun r => (l⁻¹)^(2*r.val)) (fun _ => hpow _)
  refine ⟨fun i => (hEst i).1,?_⟩
  intro t ht z i
  refine ⟨?_,?_⟩
  · intro d k
    obtain ⟨hs,h₀,h₁⟩ := (hEst i).2 t ht z l d k
    refine ⟨hs,fun n w hw => (h₀ n w hw).trans (hUT i n),?_⟩
    intro n w hw
    refine (h₁ n w hw).trans ?_
    simp only [Pi.zero_apply,pow_zero,one_mul]
    exact mul_le_mul_of_nonneg_right (hUT i n) (by positivity)
  intro h₀
  let a (r : Fin (m+1)) := flightFrameWindow z.2 * F i r t z.1 z.2
  have ht' := (hBound i (fun r => (l⁻¹)^(2*(r.val-1))) (fun _ => hpow _)).2 t ht z l 0 0
  have htail : ‖∑ r, (l⁻¹)^(2*(r.val-1)) • a r‖ ≤ T 0 := by
    simpa only [a,norm_iteratedFDeriv_zero,Prod.fst_zero,Prod.snd_zero,add_zero] using
      (ht'.2.1 0 0 (by simp)).trans (hUT i 0)
  simpa only [H,flightFrameWindowSeries,Prod.fst_zero,Prod.snd_zero,add_zero,a] using
    series_small hl (a := a) (by simp only [a,h₀,mul_zero]) hlT htail

end QG.Scalar.Fields
