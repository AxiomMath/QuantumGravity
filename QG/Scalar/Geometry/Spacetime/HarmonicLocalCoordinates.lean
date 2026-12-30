import QG.Scalar.Geometry.Spacetime.HarmonicScalarCauchy
import QG.Scalar.Geometry.Spacetime.HarmonicLocalSystem
import QG.Scalar.Geometry.Spacetime.HarmonicPatchSmooth

/-! Local harmonic coordinates with the exact marked Cauchy values on a
smooth ADM spacetime. -/

noncomputable section

open Filter Matrix Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open ScalarModel Fields Gauge

theorem admUnitNormalD_eq_fderiv (N : Function4) (V : Four → Axis → ℝ)
    (u : Function4) (p : Four) :
    admUnitNormalD N V u p =
      fderiv ℝ u p (admUnitNormal (N p) (WithLp.toLp 2 (V p) : Space3)) := by
  have hv (v : Space3) :
      fderiv ℝ u p (0,v) = ∑ i, v i * d4 u i.succ p := by
    rw [linear_expansion (fderiv ℝ u p) (0,v), Fin.sum_univ_succ]
    simp [at4, d4, unit4]
  have he : admUnitNormal (N p) (WithLp.toLp 2 (V p) : Space3) =
      (N p)⁻¹ • ((1,0) - (0,WithLp.toLp 2 (V p)) : Four) := by
    ext <;> simp [admUnitNormal, smul_neg, smul_eq_mul]
  rw [he, map_smul, map_sub, hv]
  exact div_eq_inv_mul _ _

private theorem compactExtension_metric_germ {S K : Set Four} {h : Four → Mat3} {N : Function4}
    {V : Four → Axis → ℝ} (A : ADMCompactExtension (fun p => (h p)⁻¹) N V K)
    (hS : IsOpen S) (hh : ∀ q ∈ S, (h q).PosDef) {p : Four} (hpK : p ∈ K) (hp : p ∈ S) :
    A.metric =ᶠ[𝓝 p] fun q => assemble (h q) (N q) (V q) := by
  obtain ⟨hG,hN,hV⟩ := A.near p hpK
  filter_upwards [hG,hN,hV,hS.mem_nhds hp] with q hqG hqN hqV hqS
  unfold ADMCompactExtension.metric
  rw [hqG,hqN,hqV,Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hh q hqS).det_pos.ne')]

set_option maxHeartbeats 1200000 in
/-- Smooth local ADM coefficients admit actual harmonic coordinate
functions on a common open neighborhood. Their marked values are the
prescribed spatial map and their normal derivatives are (1,0,0,0). -/
theorem exists_localHarmonicFunctions {S : Set Four} {O : Set Space3}
    (hS : IsOpen S) (hO : IsOpen O) {t : ℝ} {y : Space3} (hp : (t,y) ∈ S) (hy : y ∈ O)
    (h : Four → Mat3) (N : Function4) (V : Four → Axis → ℝ) (χ : Space3 → Space3)
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun p => h p i j) S) (hN : ContDiffOn ℝ ∞ N S)
    (hV : ∀ j, ContDiffOn ℝ ∞ (fun p => V p j) S)
    (hpos : ∀ p ∈ S, (h p).PosDef) (hNpos : ∀ p ∈ S, 0 < N p)
    (hχ : ContDiffOn ℝ ∞ χ O) :
    ∃ r > 0, ∃ X : Index → Function4,
      let U := Ioo (t-r) (t+r) ×ˢ ball y r
      U ⊆ S ∧ ball y r ⊆ O ∧ (∀ i, ContDiffOn ℝ ∞ (X i) U) ∧
      (∀ i p, p ∈ U → box (fun q => assemble (h q) (N q) (V q)) (X i) p = 0) ∧
      (∀ x ∈ ball y r, coordinateMap X (t,x) = (0,χ x)) ∧
      ∀ x ∈ ball y r, ∀ i, fderiv ℝ (X i) (t,x)
        (admUnitNormal (N (t,x)) (WithLp.toLp 2 (V (t,x)))) = at4 (1,0) i := by
  obtain ⟨R₁,hR₁,hRS⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hp)
  obtain ⟨R₂,hR₂,hRO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hy)
  let r := min R₁ R₂ / 2
  have hr : 0 < r := half_pos (lt_min hR₁ hR₂)
  have hr₁ : r < R₁ := (half_lt_self (lt_min hR₁ hR₂)).trans_le (min_le_left _ _)
  have hr₂ : r < R₂ := (half_lt_self (lt_min hR₁ hR₂)).trans_le (min_le_right _ _)
  let K : Set Four := Icc (t-r) (t+r) ×ˢ closedBall y r
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall y r)
  have hKS : K ⊆ S := by
    intro q hq
    apply hRS
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨?_,(mem_closedBall.mp hq.2).trans_lt hr₁⟩
    rw [Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩).trans_lt hr₁
  obtain ⟨A,_⟩ := exists_admCompactExtension hS hK hKS
    (inv_contDiffOn_entries hh (fun p hp => (hpos p hp).det_pos.ne')) hN hV
      (fun p hp => (hpos p hp).inv) hNpos
  let U : Set Four := Ioo (t-r) (t+r) ×ˢ ball y r
  have hUK : U ⊆ K := prod_mono Ioo_subset_Icc_self ball_subset_closedBall
  let g (i : Index) (x : Space3) := at4 (0, χ x) i
  have hg (i : Index) : ContDiffOn ℝ ∞ (g i) (ball y R₂) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact contDiffOn_const
    · change ContDiffOn ℝ ∞ (fun x => (χ x) j) (ball y R₂)
      exact (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Axis => ℝ) j).contDiff.comp_contDiffOn
        (hχ.mono hRO)
  obtain ⟨ĝ,hĝ,hĝK,hĝI⟩ := exists_localizedWaveInitial hr hr₂ g hg
  let β : ContDiffBump y := ⟨r, (r+R₂)/2, hr, by linarith⟩
  let B (i : Index) (x : Space3) := β x * at4 (1,0) i
  have hB (i : Index) : ContDiff ℝ ∞ (B i) := β.contDiff.mul contDiff_const
  have hBK (i : Index) : HasCompactSupport (B i) := β.hasCompactSupport.mul_right
  have hBI (i : Index) (x : Space3) (hx : x ∈ ball y r) : B i x = at4 (1,0) i := by
    change β x * at4 (1,0) i = _
    rw [β.one_of_mem_closedBall (ball_subset_closedBall hx),one_mul]
  have hs (i : Index) := exists_admScalarInteriorCauchy A (sub_lt_self t hr) (lt_add_of_pos_right t hr)
    (ĝ i) (B i) 0 (hĝ i) (hB i) (hĝK i) (hBK i) (show ContDiff ℝ ∞ (0 : Function4) from contDiff_const) HasCompactSupport.zero
  choose X hI hX hE using hs
  refine ⟨r,hr,X,hUK.trans hKS,(ball_subset_ball hr₂.le).trans hRO,
    fun i => (hX i).mono (prod_mono Subset.rfl (subset_univ _)), ?_, ?_, ?_⟩
  · intro i p hp
    have hGerm := compactExtension_metric_germ A hS hpos (hUK hp) (hKS (hUK hp))
    exact (box_eq_of_germ hGerm (Filter.EventuallyEq.refl _ _)).symm.trans
      (hE i p ⟨hp.1,mem_univ _⟩)
  · intro x hx
    have he (i : Index) : X i (t,x) = at4 (0,χ x) i :=
      ((hI i x).1.trans (hĝI i hx))
    apply Prod.ext
    · change at4 (coordinateMap X (t,x)) 0 = at4 (0,χ x) 0
      rw [coordinateMap_at4,he]
    · ext j
      change at4 (coordinateMap X (t,x)) j.succ = at4 (0,χ x) j.succ
      rw [coordinateMap_at4,he]
  · intro x hx i
    have hpK : (t,x) ∈ K := ⟨⟨(sub_lt_self t hr).le,(lt_add_of_pos_right t hr).le⟩,
      ball_subset_closedBall hx⟩
    have hNear := A.near (t,x) hpK
    rw [← hNear.2.1.eq_of_nhds, ← hNear.2.2.eq_of_nhds, ← admUnitNormalD_eq_fderiv]
    exact (hI i x).2.trans (hBI i x hx)

/-- The harmonic coordinate functions give a smooth chart and smooth
inverse that preserve the exact marked Cauchy first jet. -/
theorem exists_localHarmonicChart {S : Set Four} {O : Set Space3}
    (hS : IsOpen S) (hO : IsOpen O) {t : ℝ} {y : Space3} (hp : (t,y) ∈ S) (hy : y ∈ O)
    (h : Four → Mat3) (N : Function4) (V : Four → Axis → ℝ) {χ : Space3 → Space3}
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun p => h p i j) S) (hN : ContDiffOn ℝ ∞ N S)
    (hV : ∀ j, ContDiffOn ℝ ∞ (fun p => V p j) S)
    (hpos : ∀ p ∈ S, (h p).PosDef) (hNpos : ∀ p ∈ S, 0 < N p)
    (hχ : ContDiffOn ℝ ∞ χ O) (L : Space3 ≃L[ℝ] Space3)
    (hL : HasFDerivAt χ (L : Space3 →L[ℝ] Space3) y) :
    ∃ (X : Index → Function4) (C : OpenPartialHomeomorph Four Four),
      (t,y) ∈ C.source ∧ C.source ⊆ S ∧ (C : Four → Four) = coordinateMap X ∧
      (∀ n : ℕ, ContDiffOn ℝ n C C.source ∧ ContDiffOn ℝ n C.symm C.target) ∧
      C.symm (0,χ y) = (t,y) ∧
      (∀ i p, p ∈ C.source → box (fun q => assemble (h q) (N q) (V q)) (X i) p = 0) ∧
      HasFDerivAt C.symm
        ((admSliceJacobian (N (t,y)) (hNpos _ hp) (WithLp.toLp 2 (V (t,y))) L).symm :
          Four →L[ℝ] Four) (0,χ y) := by
  obtain ⟨r,hr,X,hsub,_,hX,hE,hI,hD⟩ :=
    exists_localHarmonicFunctions hS hO hp hy h N V χ hh hN hV hpos hNpos hχ
  have hy' : y ∈ ball y r := mem_ball_self hr
  have hp' : (t,y) ∈ Ioo (t-r) (t+r) ×ˢ ball y r :=
    ⟨⟨sub_lt_self t hr,lt_add_of_pos_right t hr⟩,hy'⟩
  obtain ⟨C,hC,hCU,hF,hCS,hJ,hDiff⟩ := exists_smooth_ADM_coordinate_chart
    (isOpen_Ioo.prod isOpen_ball) isOpen_ball hy' hp'
    (fun i n => (hX i).of_le (by simp)) L hL hI (hNpos _ hp)
    (WithLp.toLp 2 (V (t,y))) (hD y hy')
  exact ⟨X,C,hC,hCU.trans hsub,hF,hCS,hJ,fun i p hp => hE i p (hCU hp),hDiff⟩

end QG.Scalar.Geometry
