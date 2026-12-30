import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkVertex
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkBound
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkPull

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Fields Boson

open private softMarkArrow_port softMarkArrow_norm from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkBound
open private softMark_reverse_pull from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkPull
open private planeTriple_ne_zero_ae rarePlane_continuous from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

private def softMarkPort_pair (X : SoftMarkArrow) (z : Space3 × Space3) : Space3 × Space3 :=
  if X.reverse then z.swap else z

private theorem softMarkPort_pair_continuous (X : SoftMarkArrow) :
    Continuous (softMarkPort_pair X) := by
  unfold softMarkPort_pair
  split
  · exact continuous_snd.prodMk continuous_fst
  · exact continuous_id

def SoftMarkArrow.scaled (X : SoftMarkArrow) (c : Constants) (D : RareGapCut) (j : ℕ)
    (a : ℝ) (z : Space3 × Space3) : ℂ :=
  (Real.sqrt a : ℂ) * X.value c D j 1 (a • z)

private theorem softMarkPort_scale (X : SoftMarkArrow) (c : Constants) (D : RareGapCut)
    (j : ℕ) {a : ℝ} (ha : 0 < a) (z : Space3 × Space3)
    (hz : ∀ i, planeTriple (softMarkPort_pair X z) i ≠ 0) :
    X.scaled c D j a z = X.value c D j a z := by
  have hp : softMarkPort_pair X (a • z) = a • softMarkPort_pair X z := by
    unfold softMarkPort_pair
    split <;> rfl
  have hScale := X.vertex.scale c (lateShear c).cut D j ha X.x X.y X.d
    (softMarkPort_pair X z) hz
  change (Real.sqrt a : ℂ) * X.value c D j 1 (a • z) = X.value c D j a z
  unfold SoftMarkArrow.value
  change (Real.sqrt a : ℂ) *
    (if X.adjoint then conj (X.vertex.value c (lateShear c).cut D j 1 X.x X.y X.d
      (softMarkPort_pair X (a • z))) else
      X.vertex.value c (lateShear c).cut D j 1 X.x X.y X.d (softMarkPort_pair X (a • z))) = _
  rw [hp]
  change (Real.sqrt a : ℂ) * (if X.adjoint then conj _ else _) =
    (if X.adjoint then conj (X.vertex.value c (lateShear c).cut D j a X.x X.y X.d
      (softMarkPort_pair X z)) else _)
  split
  · simpa only [map_mul, Complex.conj_ofReal] using congrArg (starRingEnd ℂ) hScale
  · exact hScale

theorem SoftMarkArrow.measurable (X : SoftMarkArrow) (c : Constants) (D : RareGapCut)
    (j : ℕ) (b : ℝ) : Measurable (X.value c D j b) := by

  have h := (X.vertex.value_measurable c (lateShear c).cut D j b X.x X.y X.d).comp
    (softMarkPort_pair_continuous X).measurable
  have h' := Complex.continuous_conj.measurable.comp h
  unfold SoftMarkArrow.value
  by_cases hAdj : X.adjoint
  · simpa only [ite_eq_left hAdj, softMarkPort_pair, Function.comp_def] using h'
  · simpa only [ite_eq_right hAdj, softMarkPort_pair, Function.comp_def] using h

theorem SoftMarkArrow.port (c : Constants) (D : RareGapCut) {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) :
    ∃ C ≥ (0 : ℝ), ∀ (X : SoftMarkArrow) (j : ℕ) {a : ℝ}, 0 < a →
      ∀ z : Space3 × Space3, ‖z.1‖ ∈ Icc δ R → ‖z.2‖ ∈ Icc δ R →
        ‖z.1+z.2‖ ∈ Icc δ R → ‖X.scaled c D j a z‖ ≤ C := by

  obtain ⟨C, hC, hbound⟩ := FastTreeVertex.port c (lateShear c).cut D hδ hR
  refine ⟨C * fastTreeCost false δ, mul_nonneg hC (fastTreeCost_nonneg false hδ), ?_⟩
  intro X j a ha z h₁ h₂ h₃
  have widen {v : ℝ} (hv : v ∈ Icc δ R) : v ∈ Icc (min δ δ) (2*R) :=
    ⟨(min_le_left _ _).trans hv.1, hv.2.trans (by linarith)⟩
  have hport : FastTreePort δ R δ false X.x X.y (softMarkPort_pair X z) :=
    softMarkArrow_port X hδ (widen h₁) (widen h₂) (widen h₃) (by simp)
  obtain ⟨hu, hv, hsum⟩ := hport.legs hδ
  have hz : ∀ i, planeTriple (softMarkPort_pair X z) i ≠ 0 := by
    intro i
    fin_cases i
    · exact hu
    · exact hv
    · change -(softMarkPort_pair X z).1 - (softMarkPort_pair X z).2 ≠ 0
      rwa [sub_eq_add_neg, ← neg_add, neg_ne_zero]
  rw [softMarkPort_scale X c D j ha z hz, softMarkArrow_norm]
  exact hbound X.vertex j a hport X.d

/-- Convergence on all sequences indexed at every date implies convergence
in the product of the date filter and the spatial neighbourhood filter. -/
private theorem softMarkPort_prod_tendsto {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (f : ℕ × E → F) {z : E} {g : F}
    (h : ∀ w : ℕ → E, Tendsto w atTop (𝓝 z) →
      Tendsto (fun n => f (n, w n)) atTop (𝓝 g)) :
    Tendsto f (atTop ×ˢ 𝓝 z) (𝓝 g) := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra hBad
  let ρ (N : ℕ) := (1/2 : ℝ)^N
  have hρ : Tendsto ρ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hChoose (N : ℕ) : ∃ m w, N ≤ m ∧ dist w z < ρ N ∧ ε ≤ dist (f (m, w)) g := by
    by_contra! hNone
    apply hBad
    have hn : ∀ᶠ q : ℕ × E in atTop ×ˢ 𝓝 z, N ≤ q.1 ∧ dist q.2 z < ρ N :=
      (eventually_ge_atTop N).prod_mk (Metric.ball_mem_nhds z (by dsimp [ρ]; positivity))
    exact hn.mono fun q hq => hNone q.1 q.2 hq.1 hq.2
  choose m w hm hNear hFar using hChoose
  obtain ⟨s, hs, hms⟩ := strictMono_subseq_of_id_le hm
  let u := m ∘ s
  have hInv := Function.leftInverse_invFun (f := u) hms.injective
  let v (n : ℕ) := if n ∈ range u then w (s (Function.invFun u n)) else z
  have hv : Tendsto v atTop (𝓝 z) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hρ.eventually_lt_const hδ)
    filter_upwards [eventually_ge_atTop (u N)] with n hn
    by_cases hin : n ∈ range u
    · have hi : u (Function.invFun u n) = n := Function.invFun_eq hin
      have hInd : N ≤ Function.invFun u n := by
        apply hms.le_iff_le.mp
        change u N ≤ u (Function.invFun u n)
        rwa [hi]
      have hS : N ≤ s (Function.invFun u n) := hInd.trans (hs.id_le _)
      simp only [v, ite_eq_left hin]
      exact (hNear (s (Function.invFun u n))).trans (hN _ hS)
    · simpa only [v, ite_eq_right hin, dist_self] using hδ
  have hSmall := hms.tendsto_atTop.eventually (Metric.tendsto_nhds.mp (h v hv) ε hε)
  obtain ⟨n, hn⟩ := hSmall.exists
  change dist (f (u n, v (u n))) g < ε at hn
  have hV : v (u n) = w (s n) := by
    simp only [v, mem_range_self, ite_true, hInv n]
  rw [hV] at hn
  exact (not_lt_of_ge (hFar (s n))) hn

theorem SoftMarkArrow.subseq (X : SoftMarkArrow) (c : Constants) (D : RareGapCut)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) (s : ℕ → ℕ) (hs : StrictMono s) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ z : Space3 × Space3 ∂volume, ∃ g : ℂ,
      Tendsto (fun y : ℕ × (Space3 × Space3) =>
        X.scaled c D (s (r y.1)) (a (s (r y.1))) y.2) (atTop ×ˢ 𝓝 z) (𝓝 g) := by

  obtain ⟨r, hr, g, hg⟩ := X.vertex.soft_subseq c (lateShear c).cut D ha X.x X.y X.d s hs
  refine ⟨r, hr, ?_⟩
  have hPull : Measure.QuasiMeasurePreserving (softMarkPort_pair X) volume volume :=
    softMark_reverse_pull (Measure.QuasiMeasurePreserving.id volume) X.reverse
  have ha' := ha.comp (hs.comp hr).tendsto_atTop
  filter_upwards [hPull.ae hg, hPull.ae planeTriple_ne_zero_ae] with z hz hplane
  refine ⟨if X.adjoint then conj (g (softMarkPort_pair X z)) else g (softMarkPort_pair X z),
    softMarkPort_prod_tendsto _ ?_⟩
  intro w hw
  have hW := (softMarkPort_pair_continuous X).continuousAt.tendsto.comp hw
  have hLegs : ∀ᶠ j in atTop, ∀ i, planeTriple (softMarkPort_pair X (w j)) i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    have hLeg := (continuous_apply i).comp rarePlane_continuous
    exact (hLeg.continuousAt.tendsto.comp hW).eventually (isOpen_ne.mem_nhds (hplane i))
  have hBase := hz (fun j => softMarkPort_pair X (w j)) hW
  have hLimit : Tendsto (fun j => X.value c D (s (r j)) (a (s (r j))) (w j)) atTop
      (𝓝 (if X.adjoint then conj (g (softMarkPort_pair X z)) else g (softMarkPort_pair X z))) := by
    by_cases hAdj : X.adjoint
    · simpa only [SoftMarkArrow.value, ite_eq_left hAdj, softMarkPort_pair, Function.comp_def]
        using Complex.continuous_conj.continuousAt.tendsto.comp hBase
    · simpa only [SoftMarkArrow.value, ite_eq_right hAdj, softMarkPort_pair] using hBase
  refine hLimit.congr' ?_
  filter_upwards [hLegs, ha'.eventually self_mem_nhdsWithin] with j hj haj
  exact (softMarkPort_scale X c D (s (r j)) haj (w j) hj).symm

end QG.Scalar.Scattering
