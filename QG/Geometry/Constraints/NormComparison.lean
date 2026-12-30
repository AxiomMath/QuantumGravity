import QG.Geometry.Constraints.Representatives
import QG.Geometry.Constraints.WeakCoordinates
import QG.Geometry.Constraints.SmoothLift

/-! Faithful realization and comparison with the sum over sorted tuples. The upper bound is
required only when the representative is smooth. The converse includes every smooth
finite-norm competitor. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology
namespace QG.Geometry
open ScalarModel

variable {s d : ℕ}

theorem approx_sob (u : Sob (s+1) d) :
    ∃ g : ℕ → Test, Tendsto (fun n => includeTest (s+1) d (g n)) atTop (𝓝 u) ∧
      TendstoUniformly (fun n => ⇑(g n)) (⇑(sobValue s d u)) atTop := by
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (dense_tests (s+1) d u)
  choose g hg using hv
  have hu : Tendsto (fun n => includeTest (s+1) d (g n)) atTop (𝓝 u) := by
    simpa only [funext hg] using ht
  have h := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    (((sobValue s d).continuous.tendsto u).comp hu)
  exact ⟨g, hu, by simpa only [Function.comp_def, sobValue_test] using h⟩

theorem sobValue_injective (s d : ℕ) : Function.Injective (sobValue s d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  obtain ⟨g, hg, hfg⟩ := approx_sob u
  rw [hu] at hfg
  have hw := weak_coordinates (f := 0) (fun _ => contDiff_const) hg hfg
  apply Subtype.ext
  funext a
  apply Lp.ext
  have he : ⇑(u.val a) =ᵐ[volume] 0 := by
    filter_upwards [hw a] with x hx
    rw [hx, spatialDerivative_zero, Pi.zero_apply, mul_zero]
  exact he.trans (Lp.coeFn_zero _ _ _).symm

theorem sobValue_ext (u v : Sob (s+1) d)
    (he : ∀ x, sobValue s d u x = sobValue s d v x) : u = v := by
  apply sobValue_injective s d
  ext x
  exact he x

theorem sob_coordinate {u : Sob (s+1) d} (hs : ∀ m : ℕ, ContDiff ℝ m (⇑(sobValue s d u)))
    (a : Orders (s+1)) :
    ⇑(u.val a) =ᵐ[volume] fun x => bracket x ^ (d+a.1.val) *
      spatialDerivative (sobValue s d u) (List.ofFn a.2) x := by
  obtain ⟨g, hg, hfg⟩ := approx_sob u
  exact weak_coordinates hs hg hfg a

/-- A convenient upper count including all tuples. -/
def orderCount (s : ℕ) : ℝ := ∑ n ∈ Finset.range (s+1), ∑ _ : Fin n → Axis, (1 : ℝ)

theorem orderCount_nonneg (s : ℕ) : 0 ≤ orderCount s :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one

theorem sobValue_weightedNorm_le (u : Sob (s+1) d)
    (hs : ∀ m : ℕ, ContDiff ℝ m (⇑(sobValue s d u))) :
    weightedNorm (s+1) (-3/4 - (d : ℝ)) (sobValue s d u) ≤
      ENNReal.ofReal (orderCount (s+1) * ‖u‖) := by
  unfold weightedNorm orderCount
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  apply Finset.sum_le_sum
  intro n hn
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  apply Finset.sum_le_sum
  intro a _
  split
  · let b : Orders (s+1) := ⟨⟨n, Finset.mem_range.mp hn⟩, a⟩
    have hexp : (n : ℝ) - (-3/4 - (d : ℝ)) - 3/4 = ((d+n : ℕ) : ℝ) := by push_cast; ring
    simp only [hexp, Real.rpow_natCast, one_mul, ofReal_norm]
    change eLpNorm (fun x => bracket x ^ (d+n) *
      spatialDerivative (sobValue s d u) (List.ofFn a) x) 4 volume ≤ ‖u‖ₑ
    rw [← eLpNorm_congr_ae (sob_coordinate hs b), ← Lp.enorm_def]
    exact enorm_le_iff_norm_le.mpr (norm_le_pi_norm u.val b)
  · exact bot_le

theorem exists_sobValue (s d : ℕ) (f : Function3) (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (h : weightedNorm (s+1) (-3/4 - (d : ℝ)) f < ∞) :
    ∃ u : Sob (s+1) d, ⇑(sobValue s d u) = f ∧
      ‖u‖ ≤ (weightedNorm (s+1) (-3/4 - (d : ℝ)) f).toReal := by
  obtain ⟨u, hu, g, hg, he⟩ := smooth_lift (s+1) d f hf h
  refine ⟨u, ?_, hu⟩
  funext x
  have ht := ((sobEval s d x).continuous.tendsto u).comp hg
  have hlocal : (sobEval s d x ∘ fun n => includeTest (s+1) d (g n)) =ᶠ[atTop] fun _ => f x := by
    filter_upwards [he x] with n hn
    change sobValue s d (includeTest (s+1) d (g n)) x = f x
    rw [sobValue_test]
    exact hn.eq_of_nhds
  exact tendsto_nhds_unique (ht.congr' hlocal) tendsto_const_nhds

end QG.Geometry
