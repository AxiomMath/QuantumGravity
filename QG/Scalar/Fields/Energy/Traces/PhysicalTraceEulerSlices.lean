import QG.Scalar.Fields.Energy.Traces.PhysicalTraceEulerDecay

/-! The actual velocity and configuration derivatives have the Euler decay hypotheses. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Geometry (partialD_smooth)
open QG.ScalarModel.BH (decay)
open private sliceProfile from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private euler_bracket_pos from QG.Scalar.Fields.Energy.Traces.PhysicalTraceEulerDecay
open private velocity_contDiff_orders position_contDiff_orders
  from QG.Scalar.Geometry.ForwardRates.SpectralLoadPairing

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem euler_spatialDerivative_ofFn {f : Function3} (hf : ContDiff ℝ ∞ f)
    {n : ℕ} (w : Fin n → Axis) (x : Space3) :
    spatialDerivative f (List.ofFn w) x = iteratedFDeriv ℝ n f x (axis ∘ w) := by
  induction n generalizing x with
  | zero => simp [spatialDerivative]
  | succ n ih =>
    rw [List.ofFn_succ]
    change partialD (spatialDerivative f (List.ofFn (fun i => w i.succ))) (w 0) x = _
    rw [funext fun y => ih (fun i => w i.succ) y]
    have hfinite : ContDiff ℝ (n + 1 : ℕ) f := hf.of_le (by simp)
    have hd := hfinite.differentiable_iteratedFDeriv (m := n) (by exact_mod_cast Nat.lt_succ_self n)
    change fderiv ℝ (fun y => iteratedFDeriv ℝ n f y (fun i => axis (w i.succ))) x (axis (w 0)) = _
    simpa only [Function.comp_apply, Fin.tail_def] using
      ((hd x).iteratedFDeriv_succ_apply_left' (m := axis ∘ w)).symm

private theorem euler_multilinear_norm_le_coordinates {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => Space3) ℝ) :
    ‖M‖ ≤ ∑ w : Fin n → Axis, ‖M (axis ∘ w)‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro v
  have hdecomp : (fun i : Fin n => ∑ a : Axis, (v i a) • axis a) = v := by
    funext i
    ext j
    simp [axis, Pi.single_apply, smul_eq_mul, mul_ite]
  have he := M.toMultilinearMap.map_sum (fun i a => (v i a) • axis a)
  rw [hdecomp] at he
  change M v = ∑ w : Fin n → Axis, M (fun i => (v i (w i)) • axis (w i)) at he
  rw [he, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  change ‖M (fun i => (v i (w i)) • (axis ∘ w) i)‖ ≤ _
  rw [M.map_smul_univ, norm_smul, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => PiLp.norm_apply_le (v i) (w i))) (norm_nonneg _)

private theorem eulerSlice_contDiff (A : Continuation g J) (t : ℝ) (k : Option Axis) :
    ContDiff ℝ ∞ (sliceProfile (A.y t) k) := by
  rw [contDiff_infty]
  intro n
  have hy : SmoothEnergy (A.y t) := (A.lift t).2.1
  cases k with
  | none => exact velocity_contDiff_orders hy sc n
  | some i => exact partialD_smooth (position_contDiff_orders hy sc (n + 1)) i

private theorem eulerSlice_ordered_decay (A : Continuation g J) {I : Set ℝ} (hI : IsCompact I)
    (n : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ I, ∀ k : Option Axis, ∀ (x : Space3) (a : List Axis), a.length = n →
      ‖spatialDerivative (sliceProfile (A.y t) k) a x‖ ≤ B / ScalarModel.bracket x ^ (4 + n) := by
  obtain ⟨_, _, B₀, h₀⟩ := A.stationary I hI n
  obtain ⟨_, _, B₁, h₁⟩ := A.stationary I hI (n + 1)
  let B := max (max 0 (B₀ 0)) (B₁ 0)
  have hB₀ : B₀ 0 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB₁ : B₁ 0 ≤ B := le_max_right _ _
  refine ⟨B, (le_max_left _ _).trans (le_max_left _ _), fun t ht k x a ha => ?_⟩
  rw [Real.norm_eq_abs, le_div_iff₀ (pow_pos (euler_bracket_pos x) _)]
  cases k with
  | none =>
    have hb := (h₀ t ht).1 x a ha
    exact (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (pow_nonneg (euler_bracket_pos x).le _))).trans
      (hb.trans hB₀)
  | some i =>
    have hb := (h₁ t ht).1 x (a ++ [i]) (by simp [ha])
    have he : spatialDerivative (sliceProfile (A.y t) (some i)) a =
        spatialDerivative (position (A.y t) sc) (a ++ [i]) := by
      simp only [sliceProfile, spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rw [he, show 4 + n = 3 + (n + 1) by omega]
    exact (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (pow_nonneg (euler_bracket_pos x).le _))).trans
      (hb.trans hB₁)

/-- On a compact continuation date set, all four actual physical slice
densities satisfy the required uniform spatial derivative envelopes. -/
theorem continuation_compact_slice_euler_spatial_decay (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) :
    (∀ t (k : Option Axis), ContDiff ℝ ∞ (fun x => (sliceProfile (A.y t) k x : ℂ))) ∧
    ∀ n, ∃ B ≥ (0 : ℝ), ∀ t ∈ I, ∀ (k : Option Axis) (x : Space3),
      ‖iteratedFDeriv ℝ n (fun x => (sliceProfile (A.y t) k x : ℂ)) x‖ ≤
        B / ScalarModel.bracket x ^ (4 + n) := by
  refine ⟨fun t k => Complex.ofRealCLM.contDiff.comp (eulerSlice_contDiff A t k), fun n => ?_⟩
  obtain ⟨B, hB, hOrd⟩ := eulerSlice_ordered_decay A hI n
  let M := (Fintype.card (Fin n → Axis) : ℝ)
  refine ⟨‖Complex.ofRealCLM‖ * M * B, by positivity, fun t ht k x => ?_⟩
  let f := sliceProfile (A.y t) k
  have hf : ContDiff ℝ n f := (eulerSlice_contDiff A t k).of_le (by simp)
  have hReal : ‖iteratedFDeriv ℝ n f x‖ ≤ M * (B / ScalarModel.bracket x ^ (4 + n)) := by
    refine (euler_multilinear_norm_le_coordinates (iteratedFDeriv ℝ n f x)).trans ?_
    calc
      _ ≤ ∑ _w : Fin n → Axis, B / ScalarModel.bracket x ^ (4 + n) := by
        apply Finset.sum_le_sum
        intro w _
        rw [← euler_spatialDerivative_ofFn (eulerSlice_contDiff A t k)]
        exact hOrd t ht k x (List.ofFn w) List.length_ofFn
      _ = _ := by simp [M]
  change ‖iteratedFDeriv ℝ n (Complex.ofRealCLM ∘ f) x‖ ≤ _
  refine (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left hf.contDiffAt le_rfl).trans ?_
  simpa only [mul_div_assoc, mul_assoc] using mul_le_mul_of_nonneg_left hReal (norm_nonneg _)

/-- The Euler iterates of the actual four physical profiles have a uniform
Lebesgue L¹ bound at each fixed order on compact continuation dates. -/
theorem continuation_compact_slice_euler_integrable (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) (p : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ I, ∀ k : Option Axis,
      let f (x : Space3) : ℂ := sliceProfile (A.y t) k x
      Integrable (physicalTraceEulerIterate f p) ∧ ∫ x, ‖physicalTraceEulerIterate f p x‖ ≤ B := by
  obtain ⟨hs, hB⟩ := continuation_compact_slice_euler_spatial_decay A hI
  let F (a : ℝ × Option Axis) (x : Space3) : ℂ := sliceProfile (A.y a.1) a.2 x
  have hF (n : ℕ) : ∃ B ≥ (0 : ℝ), ∀ a ∈ I ×ˢ (univ : Set (Option Axis)), ∀ x,
      ‖iteratedFDeriv ℝ n (F a) x‖ ≤ B / ScalarModel.bracket x ^ (4 + n) := by
    obtain ⟨B, h₀, h₁⟩ := hB n
    exact ⟨B, h₀, fun a ha => h₁ a.1 ha.1 a.2⟩
  obtain ⟨B, h₀, h₁⟩ := physicalTraceEulerIterate_integrable
    (fun a _ => hs a.1 a.2) hF p
  exact ⟨B, h₀, fun t ht k => h₁ (t, k) ⟨ht, mem_univ k⟩⟩

end QG.Scalar.Geometry
