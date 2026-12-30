import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparableTranslated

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

theorem flight_frame_translated_sum {ι : Type} [Fintype ι]
    {F : ι → E → Space3 → Space3 → ℂ} {G : ι → Space3 → ℂ}
    (h : ∀ i, FlightFrameSeparable I (F i) (G i)) (hI : IsOpen I)
    {K : Set E} (hK : IsCompact K) (hKI : K ⊆ I)
    {χ : Space3 → ℂ} (hχ : ContDiff ℝ ∞ χ) (hcomp : HasCompactSupport χ)
    (hzero : (0:Space3) ∉ tsupport χ) :
    ∃ T : ℕ → ℝ, (∀ n, 0 ≤ T n) ∧ ∀ (a : ι → ℝ), (∀ i, |a i| ≤ 1) →
    let H := fun t (z w : Phase) => ∑ i, a i • (χ (z.2+w.2) * F i t (z.1+w.1) (z.2+w.2))
    (∀ n, ContinuousOn (fun p : E × Phase => iteratedFDeriv ℝ n (H p.1 p.2) 0) (K ×ˢ univ)) ∧
    ∀ t ∈ K, ∀ z, ∀ l d : ℝ, ∀ k : ℕ,
      PilotGrazingSymbolBounds l d k 0 0 T (H t z) := by
  let S (i : ι) (t : E) (z w : Phase) :=
    χ (z.2 + w.2) * F i t (z.1 + w.1) (z.2 + w.2)
  have hEach (i : ι) :=
    (h i).translated hI hK hKI hχ hcomp hzero
  have hCont (i : ι) (n : ℕ) :
      ContinuousOn (fun p : E × Phase => iteratedFDeriv ℝ n (S i p.1 p.2) 0) (I ×ˢ univ) :=
    (hEach i).1 n
  choose B hB hSymbol using fun i => (hEach i).2
  let T (n : ℕ) := ∑ i, B i n
  have hT (n : ℕ) : 0 ≤ T n := Finset.sum_nonneg fun i _ => hB i n
  refine ⟨T, hT, ?_⟩
  intro a ha
  dsimp only
  have hSmooth (i : ι) (t : E) (ht : t ∈ K) (z : Phase) : ContDiff ℝ ∞ (S i t z) :=
    (hSymbol i t ht z 0 0 0).1
  have hTerm (i : ι) (t : E) (ht : t ∈ K) (z : Phase) :
      ContDiff ℝ ∞ (fun w => a i • S i t z w) :=
    (hSmooth i t ht z).const_smul (a i)
  have hDeriv (t : E) (ht : t ∈ K) (z : Phase) (n : ℕ) (w : Phase) :
      iteratedFDeriv ℝ n (fun u => ∑ i, a i • S i t z u) w =
        ∑ i, a i • iteratedFDeriv ℝ n (S i t z) w := by
    rw [iteratedFDeriv_fun_sum_apply (u := Finset.univ)
      (fun i _ => ((hTerm i t ht z).of_le (by simp)).contDiffAt)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change iteratedFDeriv ℝ n (a i • S i t z) w = _
    exact iteratedFDeriv_const_smul_apply ((hSmooth i t ht z).of_le (by simp)).contDiffAt
  have hBound (t : E) (ht : t ∈ K) (z : Phase) (n : ℕ) (w : Phase) :
      ‖iteratedFDeriv ℝ n (fun u => ∑ i, a i • S i t z u) w‖ ≤ T n := by
    rw [hDeriv t ht z n w]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans
      ((hSymbol i t ht z 0 ‖w.2‖ 0).2.1 n w le_rfl)
  refine ⟨fun n => ?_, fun t ht z l d k => ?_⟩
  · refine (continuousOn_finsetSum Finset.univ (fun i _ =>
      ((hCont i n).mono (prod_mono hKI Subset.rfl)).const_smul (a i))).congr ?_
    exact fun p hp => hDeriv p.1 hp.1 p.2 n 0
  · refine ⟨ContDiff.sum (s := Finset.univ) (fun i _ => hTerm i t ht z),
      fun n w _ => hBound t ht z n w, ?_⟩
    intro n w _
    refine (hBound t ht z n w).trans ?_
    simp only [Pi.zero_apply, pow_zero, one_mul, zero_add]
    exact le_mul_of_one_le_right (hT n) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg w)))

end QG.Scalar.Fields
