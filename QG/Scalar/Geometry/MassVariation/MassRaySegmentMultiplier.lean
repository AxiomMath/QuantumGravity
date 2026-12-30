import QG.Scalar.Geometry.MassVariation.MassRaySecantMultipliers
import QG.Scalar.Geometry.MassVariation.MassRayValueRange

set_option maxHeartbeats 850000

/-! Uniform Lebesgue multiplier estimates on the whole auxiliary
secant segment near the entrance. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

/-- One pair of value and rate tolerances bounds every physical
Hessian coefficient along the segment of the two endpoints. -/
theorem interpolation_multiplier_bound_of_close (c : Constants)
    (V₀ : Space3 → ValueCoordinates) (D₀ : Space3 → RateCoordinates)
    (hV₀ : Continuous V₀) (hD₀ : Continuous D₀) (hD₀Lp : MemLp D₀ 3 volume)
    {R m : ℝ} (hm : 0 < m)
    (hb : ∀ x, ‖V₀ x‖ ≤ R ∧ m ≤ (DensityValues.ofCoords (V₀ x)).metric.det)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v > (0 : ℝ), ∃ d > (0 : ℝ),
      ∀ (V W : Space3 → ValueCoordinates) (D E : Space3 → RateCoordinates),
        (Continuous V ∧ Continuous W ∧ Continuous D ∧ Continuous E ∧
          MemLp D 3 volume ∧ MemLp E 3 volume) →
        (∀ x, ‖V x - V₀ x‖ < v ∧ ‖W x - V₀ x‖ < v) →
        (lpNorm (D - D₀) 3 volume < d ∧ lpNorm (E - D₀) 3 volume < d) →
        ∀ t ∈ Icc (0 : ℝ) 1,
          let H (x : Space3) := (1-t) • V x + t • W x
          let K (x : Space3) := (1-t) • D x + t • E x
          (∀ i j, MemLp (fun x => fieldHessianCoefficient c (H x, K x) (i,j))
            (coefficientExponent i j) volume) ∧
          AuxiliaryKernelBound (fun i j x => fieldHessianCoefficient c (H x, K x) (i,j) -
            fieldHessianCoefficient c (V₀ x,D₀ x) (i,j)) ε := by
  let B := Metric.closedBall (0 : ValueCoordinates) (R + 1)
  let det : ValueCoordinates → ℝ := fun v => (DensityValues.ofCoords v).metric.det
  let S := B ∩ {v | m/2 ≤ det v}
  have hB : IsCompact B := isCompact_closedBall _ _
  have hdet : Continuous det := valueCoord_det_continuous
  have hS : IsCompact S := hB.inter_right (isClosed_le continuous_const hdet)
  have hpos (v) (hv : v ∈ S) : 0 < (DensityValues.ofCoords v).metric.det :=
    (half_pos hm).trans_le hv.2
  have hV₀B (x) : V₀ x ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hb x).1.trans (le_add_of_nonneg_right zero_le_one)
  have hV₀S (x) : V₀ x ∈ S := ⟨hV₀B x, (half_le_self hm.le).trans (hb x).2⟩
  obtain ⟨δ₀, hδ₀, hdetClose⟩ := Metric.uniformContinuousOn_iff.mp
    (hB.uniformContinuousOn_of_continuous hdet.continuousOn) (m/2) (half_pos hm)
  let M := 2 * lpNorm D₀ 3 volume + 1
  have hM : 1 ≤ M := by dsimp only [M]; linarith [lpNorm_nonneg (f := D₀) (p := 3) (μ := volume)]
  let a := ε / (2 * M^2)
  have ha : 0 < a := div_pos hε (by positivity : 0 < 2 * M^2)
  obtain ⟨δ, hδ, C, hC, hdiff⟩ := fieldHessianCoefficient_sub_multiplier_bound c hS hpos ha
  let b := min 1 (ε / (2 * (C + 1) * M))
  have hbdiv : 0 < 2 * (C + 1) * M := by positivity
  have hb₀ : 0 < b := lt_min zero_lt_one (div_pos hε hbdiv)
  let e := min 1 (min δ₀ δ)
  have he₀ : 0 < e := lt_min zero_lt_one (lt_min hδ₀ hδ)
  refine ⟨e,he₀,b,hb₀,fun V W D E hs hv hr t ht => ?_⟩
  let H (x : Space3) := (1-t) • V x + t • W x
  let K := (1-t) • D + t • E
  have ht₀ : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hclose {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (x y z : F) : (1-t) • x + t • y - z = (1-t) • (x-z) + t • (y-z) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, sub_add_cancel, one_smul]
  have hHclose (x : Space3) : ‖H x - V₀ x‖ < e := by
    change ‖(1-t) • V x + t • W x - V₀ x‖ < e
    rw [hclose (V x) (W x) (V₀ x)]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₀, Real.norm_of_nonneg ht.1]
    obtain ⟨hV,hW⟩ := hv x
    have hmax := max_lt hV hW
    calc
      _ ≤ (1-t) * max ‖V x - V₀ x‖ ‖W x - V₀ x‖ +
          t * max ‖V x - V₀ x‖ ‖W x - V₀ x‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₀)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
      _ < e := by linarith only [hmax]
  have hHS (x : Space3) : H x ∈ S := by
    have hHB : H x ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖H x‖ = ‖(H x - V₀ x) + V₀ x‖ := by rw [sub_add_cancel]
        _ ≤ ‖H x - V₀ x‖ + ‖V₀ x‖ := norm_add_le _ _
        _ ≤ 1 + R := add_le_add ((hHclose x).le.trans (min_le_left _ _)) (hb x).1
        _ = R + 1 := add_comm ..
    refine ⟨hHB, ?_⟩
    have hdist : dist (H x) (V₀ x) < δ₀ := by
      rw [dist_eq_norm]
      exact (hHclose x).trans_le ((min_le_right 1 (min δ₀ δ)).trans (min_le_left δ₀ δ))
    have hd := hdetClose (H x) hHB (V₀ x) (hV₀B x) hdist
    rw [Real.dist_eq, abs_lt] at hd
    change m/2 ≤ det (H x)
    linarith [hd.1, (hb x).2]
  have hK : Continuous K := (hs.2.2.1.const_smul _).add (hs.2.2.2.1.const_smul _)
  have hH : Continuous H := by
    change Continuous ((1-t) • V + t • W)
    exact (hs.1.const_smul (1-t)).add (hs.2.1.const_smul t)
  have hKLp : MemLp K 3 volume :=
    (hs.2.2.2.2.1.const_smul _).add (hs.2.2.2.2.2.const_smul _)
  have hKclose : lpNorm (K-D₀) 3 volume < b := by
    have heq : K-D₀ = (1-t) • (D-D₀) + t • (E-D₀) := by
      funext x
      exact hclose (D x) (E x) (D₀ x)
    rw [heq]
    refine (lpNorm_add_le (g := t • (E-D₀)) (((hs.2.2.2.2.1).sub hD₀Lp).const_smul _)
      (by norm_num)).trans_lt ?_
    rw [lpNorm_const_smul, lpNorm_const_smul, coe_nnnorm, coe_nnnorm, Real.norm_of_nonneg ht₀, Real.norm_of_nonneg ht.1]
    let z := max (lpNorm (D-D₀) 3 volume) (lpNorm (E-D₀) 3 volume)
    calc
      _ ≤ (1-t) * z + t * z := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₀)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
      _ = z := by ring
      _ < b := max_lt hr.1 hr.2
  have hMK : lpNorm K 3 volume + lpNorm D₀ 3 volume ≤ M := by
    have h := lpNorm_add_le (g := D₀) (hKLp.sub hD₀Lp) (by norm_num)
    rw [sub_add_cancel] at h
    have hc := hKclose.le.trans (min_le_left _ _)
    dsimp only [M]
    linarith
  have hcoef := hdiff H V₀ K D₀ hH hV₀ hK hD₀ hHS hV₀S
    (fun x => (hHclose x).trans_le ((min_le_right 1 _).trans (min_le_right _ _))) hKLp hD₀Lp
  refine ⟨fieldHessianCoefficient_memLp c hH hK hKLp hS hpos hHS, fun i j => ?_⟩
  refine ⟨(hcoef i j).1, (hcoef i j).2.trans ?_⟩
  let N := lpNorm K 3 volume + lpNorm D₀ 3 volume
  let Q := lpNorm (K-D₀) 3 volume
  have hN : 0 ≤ N := add_nonneg lpNorm_nonneg lpNorm_nonneg
  have hQ : 0 ≤ Q := lpNorm_nonneg
  have hMd : 1 ≤ M^2 := by nlinarith only [hM]
  have hN₁ : N ≤ M^2 := hMK.trans (by nlinarith only [hM])
  have hN₂ : N^2 ≤ M^2 := pow_le_pow_left₀ hN hMK 2
  have haM : a * M^2 = ε / 2 := by dsimp only [a]; field_simp
  have hbQ : 2 * (C + 1) * M * Q ≤ ε := by
    rw [mul_comm _ Q]
    exact (le_div_iff₀ hbdiv).mp (hKclose.le.trans (min_le_right _ _))
  have hCM : C * N ≤ (C+1)*M :=
    (mul_le_mul_of_nonneg_left hMK hC).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hCQ : C * Q ≤ ε/2 := by
    have hh := mul_le_mul_of_nonneg_right
      (show C ≤ (C+1)*M by nlinarith only [hC,hM,mul_nonneg hC (sub_nonneg.mpr hM)]) hQ
    linarith only [hh, hbQ]
  have hCNQ : C * N * Q ≤ ε/2 := by
    have hh := mul_le_mul_of_nonneg_right hCM hQ
    linarith only [hh, hbQ]
  have hfa := mul_le_mul_of_nonneg_left hMd ha.le
  have hf₁ := mul_le_mul_of_nonneg_left hN₁ ha.le
  have hf₂ := mul_le_mul_of_nonneg_left hN₂ ha.le
  rw [haM] at hfa hf₁ hf₂
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

/-- Uniform convergence of the physical values and spatial L³ convergence
of the rates hold in the same norms on every convex interpolation of
the two endpoints. -/
theorem eventually_interpolation_multiplier_bound {ι : Type*} {l : Filter ι} (c : Constants)
    (V₀ : Space3 → ValueCoordinates) (D₀ : Space3 → RateCoordinates)
    (V W : ι → Space3 → ValueCoordinates) (D E : ι → Space3 → RateCoordinates)
    (hV₀ : Continuous V₀) (hD₀ : Continuous D₀) (hD₀Lp : MemLp D₀ 3 volume)
    {R m : ℝ} (hm : 0 < m)
    (hb : ∀ x, ‖V₀ x‖ ≤ R ∧ m ≤ (DensityValues.ofCoords (V₀ x)).metric.det)
    (hreg : ∀ᶠ s in l, Continuous (V s) ∧ Continuous (W s) ∧
      Continuous (D s) ∧ Continuous (E s) ∧ MemLp (D s) 3 volume ∧ MemLp (E s) 3 volume)
    (hvalues : ∀ ε > (0 : ℝ), ∀ᶠ s in l, ∀ x, ‖V s x - V₀ x‖ < ε ∧ ‖W s x - V₀ x‖ < ε)
    (hrates : ∀ ε > (0 : ℝ), ∀ᶠ s in l,
      lpNorm (D s - D₀) 3 volume < ε ∧ lpNorm (E s - D₀) 3 volume < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1,
      let H (x : Space3) := (1-t) • V s x + t • W s x
      let K (x : Space3) := (1-t) • D s x + t • E s x
      (∀ i j, MemLp (fun x => fieldHessianCoefficient c (H x, K x) (i,j))
        (coefficientExponent i j) volume) ∧
      AuxiliaryKernelBound (fun i j x => fieldHessianCoefficient c (H x, K x) (i,j) -
        fieldHessianCoefficient c (V₀ x,D₀ x) (i,j)) ε := by
  obtain ⟨v,hv,d,hd,h⟩ := interpolation_multiplier_bound_of_close c V₀ D₀ hV₀ hD₀ hD₀Lp hm hb hε
  filter_upwards [hreg,hvalues v hv,hrates d hd] with s hs hval hrate
  exact h (V s) (W s) (D s) (E s) hs hval hrate

end QG.Scalar.Geometry.Dirichlet
