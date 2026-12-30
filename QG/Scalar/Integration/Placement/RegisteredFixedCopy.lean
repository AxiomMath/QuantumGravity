import QG.Scalar.Integration.Placement.RegisteredMovingReserve
import QG.Scalar.Fields.Probes.Moments.ResponseFixedHeadChronological

/-! Read the body-row prices on the original completed Fock space, before either fit and
before the choice of moving complement. At registration the physical enclosure is already
part of the reserve. Sum each surviving copy using the weighted rows and carrier theorem.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredHead

open ScalarModel ScalarModel.BH Boson Fields Witness QG.Approximation Recognition QG.Spectral
open QG.Canonical.BindingRanges
open QG.Scalar.Binding (radiusCalibration)
open private fixedCarrierObservable fixedCarrierObservable_fixes
  fixedCarrierObservable_overlap from QG.Scalar.Fields.Probes.Moments.ResponseFixedHeadChronological
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private projection_apply_norm_le from QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedTableDomain
open private response_moment_graph_spectral from QG.Scalar.Fields.Probes.Moments.ResponseMomentGraphCut

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096

variable {c : Constants}

/-- The two graph outputs keep the actual occupation moment in
addition to the free half-energy on the same vector. -/
def Mixed (c : Constants) (v : completedHilbert.E) (b : ℝ) : Prop :=
  ∃ z y, Graph ((completedSectors.fock c.hbar).energy.power (1 / 2)) v z ∧
    ResponseMomentGraph completedSectors 2 v y ∧ ‖z‖ + ‖y‖ ≤ b

private theorem graphPair {H : Hilbert} {T : PartialOp H} {u v a b : H.E}
    (h : Graph T u a) (g : Graph T v b) : Graph T (u+v) (a+b) :=
  graphMem.mpr (T.graph.add_mem (graphMem.mp h) (graphMem.mp g))

theorem Mixed.add {u v : completedHilbert.E} {a b : ℝ} (h : Mixed c u a)
    (g : Mixed c v b) : Mixed c (u+v) (a+b) := by
  obtain ⟨z₀, y₀, hz₀, hy₀, hn₀⟩ := h
  obtain ⟨z₁, y₁, hz₁, hy₁, hn₁⟩ := g
  refine ⟨z₀+z₁, y₀+y₁, graphPair hz₀ hz₁, ?_, ?_⟩
  · rw [response_moment_graph_spectral] at hy₀ hy₁ ⊢
    exact graphPair hy₀ hy₁
  linarith only [norm_add_le z₀ z₁, norm_add_le y₀ y₁, hn₀, hn₁]

theorem Mixed.mono {u : completedHilbert.E} {a b : ℝ} (h : Mixed c u a) (hab : a ≤ b) :
    Mixed c u b := by
  obtain ⟨z, y, hz, hy, hn⟩ := h
  exact ⟨z, y, hz, hy, hn.trans hab⟩

def Rows (c : Constants) (first : ℕ) (K : ℝ) : Prop :=
  ∀ m ≥ first, ∀ copy (v : completedHilbert.E),
    v ∈ rowSpan (elementaryInputs c).witness radiusCalibration m copy univ →
      Mixed c v (K * (scale m) ^ (23 / 15 : ℝ) * ‖v‖)

theorem rows (c : Constants) : ∃ K ≥ (1 : ℝ), ∀ᶠ first in atTop, Rows c first K := by
  obtain ⟨j, K, _, h⟩ := response_fixed_body_row_mixed_price (elementaryInputs c).witness
    completedSectors rfl radiusCalibration
  refine ⟨max 1 K, le_max_left _ _, (eventually_ge_atTop j).mono ?_⟩
  intro first hfirst m hm copy v hv
  have h₀ : Mixed c v (K * (scale m) ^ (23 / 15 : ℝ) * ‖v‖) :=
    h m (hfirst.trans hm) copy univ v hv
  exact h₀.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by unfold scale; positivity)) (norm_nonneg _))

variable {axes : WeightedAxes} {m : ℕ → ℕ} {F : FactorFamily (elementaryBoundary c)}
    {p : CutPlan F.finalLaws axes m} {o : OperatingData completedHilbert}
    {j : ℕ} {C τ K : ℝ} {R : RegisteredMovingReserve F p o j C τ}

/-- Charge one copy of any installed binding with the same row floor and
section-energy enclosure. -/
theorem copy_of_binding (hK : 1 ≤ K) (h : Rows c j K)
    (M : Body.Assignment (registeredFactors F p o) radiusCalibration) (D : Binding M)
    (hf : max 1024 j ≤ M.first)
    (hEnclosure : QG.Scalar.Binding.GlobalRowSpans.SectionEnergyEnclosure radiusCalibration (finalCut F p o)
      (radiusCalibration.κ ^ (-8 / 3 : ℝ)) j)
    (b : Bool)
    {u y : completedHilbert.E}
    (hy : Graph ((completedSectors.fock c.hbar).energy.power (23/15)) u y) :
    let v : completedHilbert.E := M.fixed (F.binding.map.symm u)
    let A := D.compression
    let w (i : ℕ) : completedHilbert.E := A.row i b (A.fixed i v)
    Summable w ∧ Mixed c (∑' i, w i) (2 * K * ((4/c.mass) ^ (23/15 : ℝ) * ‖y‖)) := by
  intro v A w
  let q : ℝ := 23/15
  have hq : 0 ≤ q := by norm_num [q]
  let price (i : ℕ) := K * max 1 ((scale i)^q)
  have h₀ := (le_max_left 1024 j).trans hf
  have h₁ := (le_max_right 1024 j).trans hf
  have hK₀ := zero_le_one.trans hK
  have hw (i : ℕ) (hi : M.first ≤ i) :
      w i ∈ rowSpan (finalCut F p o) radiusCalibration i b univ := by
    rw [← A.rowRange i hi]
    exact ⟨A.fixed i v, rfl⟩
  have zero (i : ℕ) (hi : ¬ M.first ≤ i) : w i = 0 := by
    exact DFunLike.congr_fun (A.rowBeforeStart i (lt_of_not_ge hi) b) (A.fixed i v)
  have power (i : ℕ) (hi : M.first ≤ i) : price i = K * (scale i)^q := by
    have hi' : 1 ≤ (i : ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
    exact congrArg (K * ·) (max_eq_right (Real.one_le_rpow (one_le_pow₀ hi') hq))
  have hBound (s : Finset ℕ) :
      ∑ i ∈ s, (price i * ‖w i‖)^2 ≤ (K * ((4/c.mass)^q * ‖y‖))^2 := by
    have hst : (∑ i ∈ s, (scale i ^ q * ‖A.fixed i v‖)^2) ≤ (((4/c.mass)^q) * ‖y‖)^2 :=
      response_binding_fixed_head_projection_weighted_rows D h₀ hq hy s
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hst (sq_nonneg K))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg hK₀
      (zero_le_one.trans (le_max_left _ _))) (norm_nonneg _))
    change price i * ‖w i‖ ≤ K * (scale i ^ q * ‖A.fixed i v‖)
    by_cases hi : M.first ≤ i
    · rw [power i hi, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hK₀
      exact mul_le_mul_of_nonneg_left
        (projection_apply_norm_le ⟨(A.rowProjection i b).2, (A.rowProjection i b).1⟩ _)
        (by unfold scale; positivity)
    rw [zero i hi, norm_zero, mul_zero]
    unfold scale
    positivity
  have hs := summable_of_sum_le (fun i => sq_nonneg (price i * ‖w i‖)) hBound
  let L := fixedCarrierObservable radiusCalibration c M.first
  have support (i : ℕ) : ((L i).spectral completedSectors).P ({1} : Set ℝ) (w i) = w i := by
    by_cases hi : M.first ≤ i
    · exact fixedCarrierObservable_fixes (M := M) completedSectors rfl hi b (hw i hi)
    rw [zero i hi]
    exact map_zero (((L i).spectral completedSectors).P ({1} : Set ℝ))
  have hprice (i : ℕ) : 1 ≤ price i := one_le_mul_of_one_le_of_one_le hK (le_max_left _ _)
  obtain ⟨hsum, z, a, hz, ha, hn⟩ := response_retained_moment_series completedSectors
    (hbar := c.hbar) L (fun _ => ({1} : Set ℝ)) (fun _ => measurableSet_singleton _) zero_le_one
    (fixedCarrierObservable_overlap (M := M) hEnclosure hf) w support price hprice hs
    (fun i => by
      by_cases hi : M.first ≤ i
      · obtain ⟨z, a, hz, ha, hn⟩ := h i (h₁.trans hi) b (w i) (hw i hi)
        rw [power i hi]
        exact ⟨z, a, hz, ha, (le_add_of_nonneg_right (norm_nonneg _)).trans hn,
          (le_add_of_nonneg_left (norm_nonneg _)).trans hn⟩
      rw [zero i hi]
      refine ⟨0, 0, graphMem.mpr (Submodule.zero_mem _), ?_,
        by simp only [norm_zero, mul_zero, le_refl],
        by simp only [norm_zero, mul_zero, le_refl]⟩
      exact (response_moment_graph_spectral _ _ _ _).mpr (graphMem.mpr (Submodule.zero_mem _)))
  refine ⟨hsum, z, a, hz, ha, hn.trans ?_⟩
  have hroot := Real.sqrt_le_sqrt (le_of_tendsto' hs.hasSum hBound)
  rw [Real.sqrt_sq (by positivity [mass_pos c] : 0 ≤ K * ((4/c.mass)^q * ‖y‖))] at hroot
  simpa only [q, Real.sqrt_one, mul_one, mul_assoc] using
    (mul_le_mul_of_nonneg_left hroot (by norm_num : (0:ℝ) ≤ 2))

theorem copy (hK : 1 ≤ K) (h : Rows c j K) (D : R.BindingData) (b : Bool)
    {u y : completedHilbert.E}
    (hy : Graph ((completedSectors.fock c.hbar).energy.power (23/15)) u y) :
    let v : completedHilbert.E := D.marker.fixed (F.binding.map.symm u)
    let A := D.binding.compression
    let w (i : ℕ) : completedHilbert.E := A.row i b (A.fixed i v)
    Summable w ∧ Mixed c (∑' i, w i) (2 * K * ((4/c.mass) ^ (23/15 : ℝ) * ‖y‖)) :=
  copy_of_binding hK h D.marker D.binding le_rfl R.enclosure b hy

end QG.Scalar.Integration.RegisteredHead
