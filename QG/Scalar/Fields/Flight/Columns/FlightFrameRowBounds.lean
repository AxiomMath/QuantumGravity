import QG.Scalar.Fields.Flight.Columns.FlightFrameTranslatedSum

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Measurements.Stations
local notation "Phase" => Space3 × Space3

open private frame_jet_comp_contraction from QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparableBounds
open private euler_multilinear_norm_le_coordinates euler_spatialDerivative_ofFn
  from QG.Scalar.Fields.Energy.Traces.PhysicalTraceEulerSlices

theorem flight_frame_row_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I K : Set E} (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {ι : Type} [Fintype ι] {p : ι → E → Function3} {c : ι → ℝ} {a : ι → Space3 → ℂ}
    (hp : ∀ i, FlightFrameAtInfinity I (p i) (c i))
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hc : ∀ i, HasCompactSupport (a i)) :
    ∃ T : ℕ → ℝ, (∀ n, 0 ≤ T n) ∧ ∀ (b : ι → ℂ), (∀ i, ‖b i‖ ≤ 1) →
      ∀ t ∈ K, ∀ z : Phase, ∀ l d : ℝ, ∀ k : ℕ,
      PilotGrazingSymbolBounds l d k 0 0 T
        (fun w => ∑ i, (p i t (z.1+w.1) : ℂ) * (b i * a i (z.2+w.2))) := by
  classical
  choose A hA hCoord using fun (i : ι) (w : List Axis) => (hp i).bounds hI hK hKI w
  let X (i : ι) (n : ℕ) := ‖Complex.ofRealCLM‖ * ∑ w : Fin n → Axis, A i (List.ofFn w)
  have hX (i : ι) (n : ℕ) : 0 ≤ X i n :=
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun w _ => hA i (List.ofFn w))
  have hSpace (i : ι) (t : E) (ht : t ∈ K) : ContDiff ℝ ∞ (p i t) :=
    contDiffOn_univ.mp ((hp i).smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x hx => show (t,x) ∈ I ×ˢ univ from ⟨hKI ht, hx⟩))
  have hSpaceBound (i : ι) (t : E) (ht : t ∈ K) (n : ℕ) (x : Space3) :
      ‖iteratedFDeriv ℝ n (Complex.ofRealCLM ∘ p i t) x‖ ≤ X i n := by
    refine (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (hSpace i t ht).contDiffAt
      (by simp)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (euler_multilinear_norm_le_coordinates _).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [← euler_spatialDerivative_ofFn (hSpace i t ht)]
    exact hCoord i (List.ofFn w) t ht x
  have hAngular (i : ι) (n : ℕ) :
      ∃ B ≥ (0 : ℝ), ∀ k : Space3, ‖iteratedFDeriv ℝ n (a i) k‖ ≤ B := by
    let D := iteratedFDeriv ℝ n (a i)
    have hSupport : IsCompact (tsupport D) := (hc i).iteratedFDeriv n
    have hD : Continuous D := (ha i).continuous_iteratedFDeriv (by simp)
    obtain ⟨B, hB⟩ := hSupport.exists_bound_of_continuousOn hD.continuousOn
    refine ⟨max 0 B, le_max_left _ _, fun k => ?_⟩
    change ‖D k‖ ≤ max 0 B
    by_cases hk : k ∈ tsupport D
    · exact (hB k hk).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hk, norm_zero]
      exact le_max_left _ _
  choose B hB hAngularBound using hAngular
  let cost (i : ι) (n : ℕ) :=
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * X i j * B i (n-j)
  have hCost (i : ι) (n : ℕ) : 0 ≤ cost i n := by
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hX i j)) (hB i (n-j))
  let T (n : ℕ) := ∑ i, cost i n
  have hT (n : ℕ) : 0 ≤ T n := Finset.sum_nonneg fun i _ => hCost i n
  refine ⟨T, hT, ?_⟩
  intro b hb t ht z l d k
  let Lx := ContinuousLinearMap.fst ℝ Space3 Space3
  let Lk := ContinuousLinearMap.snd ℝ Space3 Space3
  let A₁ (i : ι) := Complex.ofRealCLM ∘ p i t
  let A₂ (i : ι) : Space3 → ℂ := b i • a i
  let f₁ (i : ι) : Phase → ℂ := A₁ i ∘ Lx
  let f₂ (i : ι) : Phase → ℂ := A₂ i ∘ Lk
  have h₁ (i : ι) : ContDiff ℝ ∞ (A₁ i) := Complex.ofRealCLM.contDiff.comp (hSpace i t ht)
  have h₂ (i : ι) : ContDiff ℝ ∞ (A₂ i) := (ha i).const_smul (b i)
  have h₂Bound (i : ι) (n : ℕ) (x : Space3) : ‖iteratedFDeriv ℝ n (A₂ i) x‖ ≤ B i n := by
    change ‖iteratedFDeriv ℝ n (b i • a i) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply (((ha i).of_le (by simp)).contDiffAt), norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb i)).trans (hAngularBound i n x)
  have h₁Phase (i : ι) : ContDiff ℝ ∞ (f₁ i) := (h₁ i).comp_continuousLinearMap
  have h₂Phase (i : ι) : ContDiff ℝ ∞ (f₂ i) := (h₂ i).comp_continuousLinearMap
  have hf₁ (i : ι) (n : ℕ) (w : Phase) : ‖iteratedFDeriv ℝ n (f₁ i) w‖ ≤ X i n :=
    (frame_jet_comp_contraction Lx (ContinuousLinearMap.norm_fst_le ..) isOpen_univ
      (h₁ i).contDiffOn (mem_univ (Lx w)) n).trans (hSpaceBound i t ht n w.1)
  have hf₂ (i : ι) (n : ℕ) (w : Phase) : ‖iteratedFDeriv ℝ n (f₂ i) w‖ ≤ B i n :=
    (frame_jet_comp_contraction Lk (ContinuousLinearMap.norm_snd_le ..) isOpen_univ
      (h₂ i).contDiffOn (mem_univ (Lk w)) n).trans (h₂Bound i n w.2)
  have hProd (i : ι) (n : ℕ) (w : Phase) :
      ‖iteratedFDeriv ℝ n (fun v => f₁ i v * f₂ i v) w‖ ≤ cost i n := by
    refine (norm_iteratedFDeriv_mul_le (h₁Phase i) (h₂Phase i) w (by simp)).trans
      (Finset.sum_le_sum fun j _ => ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hf₁ i j w) (Nat.cast_nonneg _))
      (hf₂ i (n-j) w) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hX i j))
  let F (w : Phase) := ∑ i, f₁ i w * f₂ i w
  have hF : ContDiff ℝ ∞ F :=
    ContDiff.sum (s := Finset.univ) fun i _ => (h₁Phase i).mul (h₂Phase i)
  have hBound (n : ℕ) (w : Phase) : ‖iteratedFDeriv ℝ n F w‖ ≤ T n := by
    change ‖iteratedFDeriv ℝ n (fun v => ∑ i, f₁ i v * f₂ i v) w‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply (u := Finset.univ)
      (fun i _ => (((h₁Phase i).mul (h₂Phase i)).of_le (by simp)).contDiffAt)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hProd i n w)
  have hTranslated (n : ℕ) (w : Phase) :
      ‖iteratedFDeriv ℝ n (fun v : Phase => F (z + v)) w‖ ≤ T n := by
    rw [iteratedFDeriv_comp_add_left]
    exact hBound n (z+w)
  change PilotGrazingSymbolBounds l d k 0 0 T (fun w : Phase => F (z + w))
  refine ⟨hF.comp (contDiff_const.add contDiff_id), fun n w _ => hTranslated n w, ?_⟩
  intro n w _
  refine (hTranslated n w).trans ?_
  simp only [Pi.zero_apply, pow_zero, one_mul, zero_add]
  exact le_mul_of_one_le_right (hT n) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg w)))

end QG.Scalar.Fields
