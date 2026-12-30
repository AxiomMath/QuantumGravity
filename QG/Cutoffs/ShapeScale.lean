import QG.Cutoffs.ShapeParameters
import QG.Cutoffs.FamilyPowers
import QG.Cutoffs.ShapedJets

/-! Use one start of the radial estimate for every shape in a fixed
box. The coefficients of the short initial jet are bounded using the
canonical presentation. For the tail use the given cheap layers. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs.PaddedData
open ScalarModel Construction Oscillator Spectral QG.Geometry QG.Approximation

variable {c : Constants} {F : WeightedAxes} {C : Chart c} {b : Series}
    {hp : ∀ a, PlaneBounds C (liftLinear (F.basis a))}
    {q : Degrees} {r : References (F.plan C b hp)}
    (D : PaddedData (F.plan C b hp) q r)
    (A : Counts) (j : ℕ)

theorem pairs (θ : Shapes j) :
    PairBounds q (max A.index j) D.stages.paired.choose c.quantum (axesMap A) (D.family A θ) :=
  D.stages.paired.choose_spec.bounds (a := shapeSite A θ) (le_max_left _ _)
    ((boxSite_mem _ _ θ).mono (Nat.le_succ_of_le (le_max_right _ _)))
    (D.family A θ) (D.layers (shapeSite A θ)).jets

def anchor : Layers (F.plan C b hp) (shapeSite A (center j)) :=
  ⟨_,(D.layers (shapeSite A (center j))).jets,RadialTests.ofBlocks (D.pairs A j (center j))⟩

theorem prefixOnBox :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ, (RadialTests.ofBlocks (D.pairs A j θ)).Prefix B := by
  let K := q.J (max A.index j) / 2
  let Q (θ : Shapes j) := jetList C b (F.basis (shapeSite A θ)) (2*K)
  have hc : Continuous fun θ => coeffNorm (Q θ) :=
    solvedNorm C b (2*K) (fun θ => F.basis (shapeSite A θ)) (continuousFrame F A j)
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨B,hB,h⟩ := polyQuant_norm_bound (H := axesSpace A) c.quantum (axesMap A) K
  refine ⟨B * max 0 M,by positivity,fun θ p => ?_⟩
  have he : polyQuant c.hbar ((D.family A θ).jet (2*K)) = polyQuant c.hbar (Q θ) :=
    jet_action _ (D.layers (shapeSite A θ)).jets _
  change ‖core c.quantum (axesMap A) (polyQuant c.hbar ((D.family A θ).jet (2*K)) p)‖ ≤ _
  rw [he]
  apply (h (Q θ) (fun _ ht => jetList_degree ht) p).trans
  have hm := hM θ (Set.mem_univ _)
  rw [Real.norm_of_nonneg (coeffNorm_nonneg _)] at hm
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hm.trans (le_max_right _ _)) hB.le) (norm_nonneg _)

theorem finiteAt (θ : Shapes j) {m : ℕ × Wall} (he : Even m.1) :
    D.law A j θ (some m) = D.visits.walled (shapeSite A θ) m := by
  rw [Visits.walled,dite_eq_left he]
  exact siteLaw_even _ _ _ _ _ he _

theorem raw :
    RawFamily (shapeSite A (center j)) b q c.quantum (axesMap A) (D.family A)
      (fun m θ => D.law A j θ (some m)) (fun θ => D.law A j θ none) :=
  D.rawFamily A j (continuousJets F C b hp A j)

theorem shifts :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ m in shapeTail A j b, ∀ θ,
      |1-(D.law A j θ (some m)).bottom| ≤ M := by
  let _ := degreeNonempty (shapeSite A (center j)) b
  have ht := (D.raw A j).moving.2
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn ht.continuous.continuousOn
  refine ⟨2+max 0 M,by positivity,?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp ht.uniform 1 one_pos] with m hm θ
  have h := hm θ
  have hc := hM θ (Set.mem_univ _)
  rw [Real.dist_eq] at h
  rw [Real.norm_eq_abs] at hc
  rw [abs_le]
  have hx := le_max_right (0:ℝ) M
  constructor <;> linarith [(abs_le.mp hc).1,(abs_le.mp hc).2,(abs_lt.mp h).1,(abs_lt.mp h).2]

end QG.Cutoffs.PaddedData
