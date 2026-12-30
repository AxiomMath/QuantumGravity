import QG.Scalar.Integration.Charts.WeakSectionLimits
import QG.Scalar.Integration.Charts.Sections
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-! Identify inverse secants with the prescribed tangent on every certified overlap. -/

noncomputable section

open Filter Set Topology TopologicalSpace
open scoped ContDiff

namespace QG.Scalar.Integration
open ScalarModel Canonical.Section

/-- Compare an additive pointwise limit with the limits on convergent
moving inputs. Baire category gives a dense set of inputs on which
these two evaluations agree. -/
private theorem eq_of_moving_inputs {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [BaireSpace E]
    (g : ℕ → E → ℝ) (G L : E → ℝ)
    (hg : ∀ n, Continuous (g n))
    (hG : ∀ y, Tendsto (fun n => g n y) atTop (𝓝 (G y)))
    (hadd : ∀ a b, G (a + b) = G a + G b)
    (hLadd : ∀ a b, L (a + b) = L a + L b)
    (hmoving : ∀ y, ∃ u : ℕ → E, Tendsto u atTop (𝓝 y) ∧
      Tendsto (fun n => g n (u n)) atTop (𝓝 (L y))) :
    G = L := by
  let ε : ℕ → ℝ := fun j => (1 / 2) ^ j
  have hε : ∀ j, 0 < ε j := fun j => pow_pos (by norm_num) j
  let C (j N : ℕ) := {y : E | ∀ n ≥ N, dist (g n y) (g N y) ≤ ε j}
  let D (j : ℕ) := ⋃ N, interior (C j N)
  have ho (j : ℕ) : IsOpen (D j) := isOpen_iUnion fun _ => isOpen_interior
  have hd (j : ℕ) : Dense (D j) := by
    apply dense_iUnion_interior_of_closed
    · intro N
      have hc : C j N = ⋂ (n : ℕ) (_ : N ≤ n), {y : E | dist (g n y) (g N y) ≤ ε j} := by
        ext y
        simp [C]
      rw [hc]
      exact isClosed_iInter fun n => isClosed_iInter fun _ =>
        isClosed_le ((hg n).dist (hg N)) continuous_const
    · apply eq_univ_of_forall
      intro y
      have ht := Metric.tendsto_atTop.mp (hG y)
      obtain ⟨N, hN⟩ := ht (ε j / 2) (half_pos (hε j))
      apply mem_iUnion.mpr
      refine ⟨N, fun n hn => ?_⟩
      calc
        dist (g n y) (g N y) ≤ dist (g n y) (G y) + dist (g N y) (G y) :=
          dist_triangle_right _ _ _
        _ ≤ ε j := by linarith [hN n hn, hN N le_rfl]
  have hD (j : ℕ) {y : E} (hy : y ∈ D j) : dist (G y) (L y) ≤ 2 * ε j := by
    obtain ⟨N, hN⟩ := mem_iUnion.mp hy
    obtain ⟨u, hu, huG⟩ := hmoving y
    have huC : ∀ᶠ n in atTop, u n ∈ C j N :=
      hu (mem_of_superset (isOpen_interior.mem_nhds hN) interior_subset)
    have h1 : dist (L y) (g N y) ≤ ε j := by
      apply le_of_tendsto (huG.dist ((hg N).continuousAt.tendsto.comp hu))
      filter_upwards [huC, eventually_ge_atTop N] with n hn hm
      exact hn n hm
    have h2 : dist (G y) (g N y) ≤ ε j := by
      apply le_of_tendsto ((hG y).dist tendsto_const_nhds)
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (interior_subset hN) n hn
    calc
      dist (G y) (L y) ≤ dist (G y) (g N y) + dist (L y) (g N y) := dist_triangle_right _ _ _
      _ ≤ 2 * ε j := by linarith
  have hR {y : E} (hy : ∀ j, y ∈ D j) : G y = L y := by
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    have ht : Tendsto (fun j => 2 * ε j) atTop (𝓝 (0 : ℝ)) := by
      simpa [ε] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)).const_mul 2
    exact ge_of_tendsto ht (Eventually.of_forall fun j => hD j (hy j))
  funext y
  have hshift (j : ℕ) : Dense ((fun v => y + v) ⁻¹' D j) := by
    exact (Homeomorph.addLeft y).isOpenQuotientMap.dense_preimage_iff.mpr (hd j)
  obtain ⟨v, hv⟩ := (dense_iInter_of_isOpen
    (fun j => (ho j).inter ((ho j).preimage (continuous_const.add continuous_id)))
    (fun j => (hd j).inter_of_isOpen_left (hshift j) (ho j))).nonempty
  have hv₁ := hR (fun j => (mem_iInter.mp hv j).1)
  have hv₂ : G (y + v) = L (y + v) := hR (fun j => (mem_iInter.mp hv j).2)
  exact add_right_cancel (by simpa only [hadd, hLadd, hv₁] using hv₂)


private theorem scalar_directional_add {U : Set Label} {f : Label → Label}
    (h : Transport.smoothSection U f) {y : Label} (hy : y ∈ U) (V : Label → Label)
    (hV : ∀ w, Directional f y w (V w)) (l : Label →L[ℝ] ℝ) (a b : Label) :
    l (V (a+b)) = l (V a) + l (V b) := by
  let d : Fin 2 → Label := ![a, b]
  let v := fun k : Fin 2 → ℝ => ∑ i, k i • d i
  let φ := fun k => l (f (y + v k))
  have hv : Continuous v := continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have h0 : y + v 0 = y := by simp [v]
  have hmem : (0 : Fin 2 → ℝ) ∈ (fun k => y + v k) ⁻¹' U := by
    change y + v 0 ∈ U
    rwa [h0]
  have hD : DifferentiableAt ℝ φ (0 : Fin 2 → ℝ) :=
    ((h.2 l 2 y d 1).differentiableOn one_ne_zero 0 hmem).differentiableAt
      ((h.1.preimage (continuous_const.add hv)).mem_nhds hmem)
  have he (k : Fin 2 → ℝ) : l (V (v k)) = fderiv ℝ φ 0 k := by
    have hc : HasDerivAt (fun t : ℝ => t • k) k 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const k
    have hφ := hD.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
    have hφ' : HasDerivAt (fun t : ℝ => l (f (y + t • v k))) (fderiv ℝ φ 0 k) 0 := by
      convert hφ using 1
      ext t
      simp [φ, v, smul_smul]
    apply tendsto_nhds_unique ((l.continuous.tendsto _).comp (hV (v k)))
    simpa only [Function.comp_def, map_smul, map_sub, smul_eq_mul, zero_smul, zero_add, add_zero]
      using hφ'.tendsto_slope_zero
  let k₁ : Fin 2 → ℝ := ![1, 0]
  let k₂ : Fin 2 → ℝ := ![0, 1]
  have h1 : v k₁ = a := by simp [v, d, k₁, Fin.sum_univ_two]
  have h2 : v k₂ = b := by simp [v, d, k₂, Fin.sum_univ_two]
  have h12 : v (k₁ + k₂) = a+b := by simp [v, d, k₁, k₂, Fin.sum_univ_two]
  simpa only [h12, h1, h2] using ((he (k₁+k₂)).trans (map_add _ _ _)).trans
    (congrArg₂ (· + ·) (he k₁).symm (he k₂).symm)

private theorem local_inverse_input {U : Set Label} (hU : IsOpen U)
    {y : Label} (hy : y ∈ U) :
    ∃ ρ : Label → Label, Continuous ρ ∧ (∀ v, ρ v ∈ U) ∧
      ∀ᶠ v in 𝓝 0, ρ v = y + v := by
  obtain ⟨s, r, hr, hball⟩ := ((PolynormableSpace.withSeminorms ℝ Label).mem_nhds_iff y U).mp
    (hU.mem_nhds hy)
  let p : Seminorm ℝ Label := s.sup fun i => i.1
  have hp : Continuous p := Seminorm.continuous_finsetSup fun i _ => i.2
  let κ := fun v : Label => r / max r (2 * p v)
  have hκ : Continuous κ := continuous_const.div
    (continuous_const.max (hp.const_mul 2)) fun v => (hr.trans_le (le_max_left _ _)).ne'
  refine ⟨fun v => y + κ v • v, continuous_const.add (hκ.smul continuous_id), ?_, ?_⟩
  · intro v
    apply hball
    change p (y + κ v • v - y) < r
    rw [add_sub_cancel_left, map_smul_eq_mul, Real.norm_of_nonneg (by
      exact div_nonneg hr.le ((le_max_left r _).trans' hr.le))]
    have hmax : 0 < max r (2 * p v) := hr.trans_le (le_max_left _ _)
    have hle : p v ≤ max r (2 * p v) / 2 := by linarith [le_max_right r (2 * p v)]
    have hbound : κ v * p v ≤ r / 2 := by
      dsimp [κ]
      rw [div_mul_eq_mul_div, div_le_iff₀ hmax]
      nlinarith [mul_le_mul_of_nonneg_left hle hr.le]
    linarith
  · have hsmall : ∀ᶠ v in 𝓝 0, p v < r / 2 := by
      apply (hp.tendsto 0).eventually_lt tendsto_const_nhds
      simpa using half_pos hr
    filter_upwards [hsmall] with v hv
    have he : max r (2 * p v) = r := max_eq_left (by linarith)
    simp [κ, he, hr.ne']

/-- Scalar smoothness on the certified overlap, together with the
prescribed forward tangent, determines the full inverse variation. -/
theorem inverseVariation_of_overlap {A : SectionChange} (h : Transport.overlap A) :
    InverseVariation A := by
  let : IsCompletelyMetrizableSpace Test := Approximation.schwartz_complete
  let : IsCompletelyMetrizableSpace TT := Approximation.tensor_complete
  let : BaireSpace Label := inferInstanceAs (BaireSpace (Slice × Slice))
  intro y hy w
  let z := A.chart.symm y
  have hz : z ∈ A.source := by
    obtain ⟨z', hz', rfl⟩ := A.maps.surjOn hy
    simpa [z] using hz'
  have hz_eq : A.chart z = y := A.chart.apply_symm_apply y
  choose V hV using fun v => inverseDirectional_of_overlap h hy v
  suffices hEq : V w = (A.tangent z).symm w by
    change Directional A.chart.symm y w ((A.tangent z).symm w)
    rw [← hEq]
    exact hV w
  let : T1Space Label := by
    let : MetricSpace Label := completelyMetrizableMetric Label
    infer_instance
  let : LocallyConvexSpace ℝ Label := (PolynormableSpace.withSeminorms ℝ Label).toLocallyConvexSpace
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro l
  obtain ⟨ρ, hρ, hρU, hρlocal⟩ := local_inverse_input h.2.1.1 hy
  have hInv : ContinuousOn A.chart.symm A.target := by
    intro u hu
    obtain ⟨u', hu', rfl⟩ := A.maps.surjOn hu
    exact (h.2.2.1 u' hu').2.continuousWithinAt
  let t : ℕ → ℝ := fun n => (1 / 2) ^ n
  have ht0 : Tendsto t atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htpos (n : ℕ) : t n ≠ 0 := pow_ne_zero _ (by norm_num)
  have ht : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall htpos⟩
  let g := fun (n : ℕ) (v : Label) => l ((t n)⁻¹ • (A.chart.symm (ρ (t n • v)) - z))
  let L := fun v : Label => l ((A.tangent z).symm v)
  have hg (n : ℕ) : Continuous (g n) := by
    have hc : Continuous (fun v : Label => ρ (t n • v)) :=
      hρ.comp (continuous_id.const_smul (t n))
    have hi : Continuous (fun v : Label => A.chart.symm (ρ (t n • v))) :=
      hInv.comp_continuous hc fun _ => hρU _
    have hsub : Continuous (fun v : Label => A.chart.symm (ρ (t n • v)) - z) :=
      hi.sub continuous_const
    exact l.continuous.comp (hsub.const_smul ((t n)⁻¹))
  have hgEq {u : ℕ → Label} {v : Label} (hu : Tendsto u atTop (𝓝 v)) :
      ∀ᶠ n in atTop, g n (u n) = l ((t n)⁻¹ • (A.chart.symm (y + t n • u n) - z)) := by
    have htu : Tendsto (fun n => t n • u n) atTop (𝓝 (0 : Label)) := by
      simpa only [zero_smul] using ht0.smul hu
    filter_upwards [htu hρlocal] with n hn
    change ρ (t n • u n) = y + t n • u n at hn
    dsimp only [g]
    rw [hn]
  have hG (v : Label) : Tendsto (fun n => g n v) atTop (𝓝 (l (V v))) := by
    have he : (fun n => g n v) =ᶠ[atTop]
        (fun n => l ((t n)⁻¹ • (A.chart.symm (y + t n • v) - z))) :=
      hgEq (u := fun _ => v) tendsto_const_nhds
    exact ((l.continuous.tendsto _).comp ((hV v).comp ht)).congr' he.symm
  have hmoving (v : Label) : ∃ u : ℕ → Label, Tendsto u atTop (𝓝 v) ∧
      Tendsto (fun n => g n (u n)) atTop (𝓝 (L v)) := by
    let a := (A.tangent z).symm v
    let u := fun n => (t n)⁻¹ • (A.chart (z + t n • a) - y)
    have hu : Tendsto u atTop (𝓝 v) := by
      have hf := (A.variation z hz a).comp ht
      simpa [u, Function.comp_def, hz_eq, a] using hf
    refine ⟨u, hu, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hgEq hu] with n hn
    have hcancel : y + t n • u n = A.chart (z + t n • a) := by
      simp [u, smul_smul, mul_inv_cancel₀ (htpos n)]
    rw [hn, hcancel, A.chart.symm_apply_apply]
    change l a = l ((t n)⁻¹ • (z + t n • a - z))
    simp [smul_smul, inv_mul_cancel₀ (htpos n)]
  have hEq := eq_of_moving_inputs g (fun v => l (V v)) L hg hG
    (scalar_directional_add h.2.1 hy V hV l) (fun a b => by simp [L]) hmoving
  exact congrFun hEq w

end QG.Scalar.Integration
