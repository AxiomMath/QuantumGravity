import QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery
import QG.Scalar.Geometry.MassVariation.FreeSpatialJets

/-! Spatial derivative bounds at the actual radial entrance. The continuation's
arbitrarily high stationary charts supply the zeroth auxiliary jets at their
common centre. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.ScalarModel.BH

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048

open private lpNorm_three_le_of_two_and_six from QG.Scalar.Geometry.Dirichlet.AuxSobolev
open private norm_fderiv_le_sum from QG.Scalar.Geometry.Dirichlet.PerturbSobolev

private theorem ordered_spatialDerivative_le_chart {a : Aux} {f : Function3}
    (hf : f ∈ auxFields a) (l : List Axis) {s : ℕ}
    (h₀ : 0 < l.length) (hl : l.length ≤ s + 1) :
    eLpNorm (spatialDerivative f l) 2 volume ≤ constraintsNorm s a := by
  induction l using List.reverseRecOn with
  | nil => simp at h₀
  | append_singleton l i _ =>
    let w : Fin l.length → Axis := l.get
    let term (n : ℕ) (b : Fin n → Axis) (j : Axis) : ℝ≥0∞ :=
      ((auxFields a).map (fun u => eLpNorm
        (spatialDerivative (partialD u j) (List.ofFn b)) 2 volume)).sum
    have he : spatialDerivative f (l ++ [i]) =
        spatialDerivative (partialD f i) (List.ofFn w) := by
      rw [List.ofFn_get]
      simp only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]
    have hlen : l.length ∈ Finset.range (s + 1) := by
      simp only [List.length_append, List.length_singleton] at hl
      exact Finset.mem_range.mpr (by omega)
    rw [he]
    calc
      _ ≤ term l.length w i := List.le_sum_of_mem (List.mem_map.mpr ⟨f, hf, rfl⟩)
      _ ≤ ∑ j, term l.length w j := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ _)
      _ ≤ ∑ b : Fin l.length → Axis, ∑ j, term l.length b j :=
        Finset.single_le_sum (f := fun b : Fin l.length → Axis => ∑ j, term l.length b j)
          (fun _ _ => zero_le) (Finset.mem_univ w)
      _ ≤ constraintsNorm s a :=
        Finset.single_le_sum (f := fun n => ∑ b : Fin n → Axis, ∑ j, term n b j)
          (fun _ _ => zero_le) hlen

/-- The original stationary centre has spatial Lebesgue L² derivatives of
every positive integer order, irrespective of the chosen nearby solver. -/
theorem continuation_centre_auxiliary_spatialDerivative_memLp_two
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (q : AuxiliarySlot)
    (l : List Axis) (hl : 0 < l.length) :
    MemLp (spatialDerivative (auxiliarySlot (A.a t) q) l) 2 volume := by
  let s := max 4 l.length
  obtain ⟨d, hd, B, hB⟩ := A.stationary {t} isCompact_singleton s
  obtain ⟨solve, hsolve, hchart⟩ := (hB t (by simp)).2.2.2 (le_max_left _ _)
  have hy := (A.lift t).2.1
  have hb := (hchart (A.y t) hy (by simpa only [sub_self, xNorm_zero] using hd)).2.2
    (0 : Amp) x_zero (by simp only [xNorm_zero, zero_le_one]) 0
  have hzero : jetAux (fun h : ℝ => solve (A.y t + h • (0 : Amp))) 0 = A.a t := by
    simp only [jetAux, iteratedDeriv_zero, zero_smul, add_zero, hsolve]
  rw [hzero] at hb
  have hjet := ordered_spatialDerivative_le_chart (auxiliarySlot_mem (A.a t) q) l hl
    (show l.length ≤ s + 1 from (le_max_right 4 l.length).trans (Nat.le_succ s))
  exact (hjet.trans hb.2).trans_lt ENNReal.ofReal_lt_top

private theorem spatialDerivative_append_word (f : Function3) (l k : List Axis) :
    spatialDerivative (spatialDerivative f l) k = spatialDerivative f (k ++ l) := by
  simp only [spatialDerivative, List.foldr_append]

/-- Smooth Dirichlet values with square-integrable derivatives of all
positive orders have bounded, uniformly continuous spatial jets. Every
positive-order jet also belongs to L³ in spatial Lebesgue measure. -/
theorem spatialDerivative_bounded_uniformContinuous_of_jets {f : Function3}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (h6 : MemLp f 6 volume)
    (h2 : ∀ l : List Axis, 0 < l.length → MemLp (spatialDerivative f l) 2 volume)
    (l : List Axis) :
    (∃ C : ℝ, ∀ x, ‖spatialDerivative f l x‖ ≤ C) ∧
      UniformContinuous (spatialDerivative f l) ∧
      (0 < l.length → MemLp (spatialDerivative f l) 3 volume) := by
  have hf₆ (k : List Axis) : MemLp (spatialDerivative f k) 6 volume := by
    rcases k with _ | ⟨i, k⟩
    · exact h6
    · exact (sobolev_l6_of_memLp (spatial_smooth hf (i :: k) 1)
        (fun j => h2 (j :: i :: k) (by simp)) (Or.inl (h2 (i :: k) (by simp)))).1
  have hb (k : List Axis) : ∃ C : ℝ, ∀ x, ‖spatialDerivative f k x‖ ≤ C := by
    let F := spatialDerivative f k
    let S := (List.ofFn fun i : Axis => i).flatMap fun i =>
      [ [i] ] ++ (List.ofFn fun j : Axis => j).flatMap fun j =>
        [ [i,j] ] ++ (List.ofFn fun h : Axis => [i,j,h])
    let C := ∑ w ∈ S.toFinset, lpNorm (spatialDerivative F w) 2 volume
    have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
    have hw (w : List Axis) (h₀ : 0 < w.length) (h₃ : w.length ≤ 3) : w ∈ S := by
      rcases w with _ | ⟨i, _ | ⟨j, _ | ⟨h, _ | ⟨r, w⟩⟩⟩⟩
      · simp at h₀
      · fin_cases i <;> simp [S]
      · fin_cases i <;> fin_cases j <;> simp [S]
      · fin_cases i <;> fin_cases j <;> fin_cases h <;> simp [S]
      · simp only [List.length_cons] at h₃
        omega
    obtain ⟨u, _, hu⟩ := exists_dirichletValue_of_spatial_jets 0 F (spatial_smooth hf k) (hf₆ k) hC
      (fun w h₀ h₃ => ⟨by
        dsimp only [F]
        rw [spatialDerivative_append_word]
        exact h2 _ (by simp only [List.length_append]; omega),
        Finset.single_le_sum (fun _ _ => lpNorm_nonneg) (List.mem_toFinset.mpr (hw w h₀ h₃))⟩)
    refine ⟨‖dirichletValue 0 u‖, fun x => ?_⟩
    change ‖F x‖ ≤ _
    rw [← hu x]
    exact BoundedContinuousFunction.norm_coe_le_norm _ _
  refine ⟨hb l, ?_, fun hl => (lpNorm_three_le_of_two_and_six (h2 l hl) (hf₆ l)).1⟩
  choose C hC using fun i : Axis => hb (i :: l)
  let L : ℝ≥0 := ⟨∑ i, C i, Finset.sum_nonneg fun i _ => (norm_nonneg _).trans (hC i 0)⟩
  have hLip : LipschitzWith L (spatialDerivative f l) :=
    lipschitzWith_of_nnnorm_fderiv_le ((spatial_smooth hf l 1).differentiable one_ne_zero) fun x =>
      (norm_fderiv_le_sum _ x).trans (Finset.sum_le_sum fun i _ => hC i x)
  exact hLip.uniformContinuous

/-- Spatial jets of all eight actual auxiliary slots are bounded and uniformly
continuous. All positive-order jets are in the Hessian rate exponent L³. -/
theorem continuation_centre_auxiliary_spatialDerivative_bounds
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (q : AuxiliarySlot) (l : List Axis) :
    (∃ C : ℝ, ∀ x, ‖spatialDerivative (auxiliarySlot (A.a t) q) l x‖ ≤ C) ∧
      UniformContinuous (spatialDerivative (auxiliarySlot (A.a t) q) l) ∧
      (0 < l.length → MemLp (spatialDerivative (auxiliarySlot (A.a t) q) l) 3 volume) := by
  obtain ⟨_, _, _, _, _, hstat, _⟩ := A.lift t
  have hq := auxiliarySlot_mem (A.a t) q
  exact spatialDerivative_bounded_uniformContinuous_of_jets
    (hstat.regular _ hq).1 (hstat.dirichlet _ hq)
    (continuation_centre_auxiliary_spatialDerivative_memLp_two A t q) l

end QG.Scalar.Geometry.Dirichlet
