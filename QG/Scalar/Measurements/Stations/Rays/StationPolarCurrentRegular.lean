import QG.Scalar.Measurements.Stations.Rays.StationSeamCurrent
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux

/-! Regularity of the polar Green current up to the axis of the optical triangle. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory
open private skewDot from QG.Scalar.Measurements.NullFaces.Flux.FaceEquatorialMasterGreen

set_option autoImplicit false

/-- The polar current is continuous on the closed triangle, has zero radial
entry on the axis, and is continuously differentiable at positive radius. -/
theorem stationPolarCurrentRegular {ι : Type} [Fintype ι] {d C : ℝ}
    {A : ℝ × ℝ → Matrix ι ι ℝ} {T Y : ℝ × ℝ → ι → ℝ}
    (h₀ : ∀ s ∈ Icc 0 d, ContDiffAt ℝ 1 T (s,0) ∧ T (s,0) = 0 ∧
      ContDiffAt ℝ 1 Y (s,0) ∧ Y (s,0) = 0)
    (h₁ : ∀ p ∈ seedMasterGraphTriangle 1 d, 0 < p.2 →
      ContDiffAt ℝ 1 A p ∧ ‖A p‖ ≤ C ∧ ContDiffAt ℝ 2 T p ∧ ContDiffAt ℝ 2 Y p) :
    let dt := fun (f : ℝ × ℝ → ι → ℝ) (z : ℝ × ℝ) => fderiv ℝ f z (1,0)
    let dx := fun (f : ℝ × ℝ → ι → ℝ) (z : ℝ × ℝ) => fderiv ℝ f z (0,1)
    let J := fun z => facePolarCurrent (A z) (T z) (dt T z) (dx T z) (Y z) (dt Y z) (dx Y z)
    ContinuousOn J (seedMasterGraphTriangle 1 d) ∧
      (∀ s ∈ Icc 0 d, (J (s,0)).2 = 0) ∧
      ∀ p ∈ seedMasterGraphTriangle 1 d, 0 < p.2 → ContDiffAt ℝ 1 J p := by
  intro dt dx J
  let entry (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
    ⟨Matrix.entryLinearMap ℝ ℝ i j, (continuous_apply j).comp (continuous_apply i)⟩
  let col (i : ι) : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let kin (v z : ℝ × ℝ) :=
    skewDot (T z) (fderiv ℝ T z v) (Y z) (fderiv ℝ Y z v)
  let summand (i j : ι) (z : ℝ × ℝ) := T z i * A z i j * Y z j
  let conn (z : ℝ × ℝ) := ∑ i, ∑ j, summand i j z
  have hExpand (z : ℝ × ℝ) : T z ⬝ᵥ (A z *ᵥ Y z) = conn z := by
    simp only [conn, summand, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have hJ : J = fun z => (kin (1,0) z - 2 * conn z, -kin (0,1) z + 2 * conn z) := by
    funext z
    simp only [J, dt, dx, facePolarCurrent, kin, hExpand]
  have hCol {n : ℕ∞ω} {p : ℝ × ℝ} {f : ℝ × ℝ → ι → ℝ}
      (hf : ContDiffAt ℝ n f p) (i : ι) : ContDiffAt ℝ n (fun z => f z i) p :=
    (col i).contDiff.contDiffAt.comp p hf
  have hDot {n : ℕ∞ω} {p : ℝ × ℝ} {f g : ℝ × ℝ → ι → ℝ}
      (hf : ContDiffAt ℝ n f p) (hg : ContDiffAt ℝ n g p) :
      ContDiffAt ℝ n (fun z => f z ⬝ᵥ g z) p :=
    ContDiffAt.sum fun i _ => (hCol hf i).mul (hCol hg i)
  have hKin {n : ℕ∞ω} {p : ℝ × ℝ} (hT : ContDiffAt ℝ (n + 1) T p)
      (hY : ContDiffAt ℝ (n + 1) Y p) (v : ℝ × ℝ) : ContDiffAt ℝ n (kin v) p := by
    have hTv := hT.fderiv_right_succ.clm_apply (g := fun _ => v) contDiffAt_const
    have hYv := hY.fderiv_right_succ.clm_apply (g := fun _ => v) contDiffAt_const
    have hn : n ≤ n + 1 := le_self_add
    exact (hDot (hT.of_le hn) hYv).sub (hDot hTv (hY.of_le hn))
  have hJReg (p : ℝ × ℝ) (hp : p ∈ seedMasterGraphTriangle 1 d) (hr : 0 < p.2) :
      ContDiffAt ℝ 1 J p := by
    obtain ⟨hA, _, hT, hY⟩ := h₁ p hp hr
    have hConn : ContDiffAt ℝ 1 conn p :=
      ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        ((hCol (hT.of_le (by norm_num)) i).mul ((entry i j).contDiff.contDiffAt.comp p hA)).mul
          (hCol (hY.of_le (by norm_num)) j)
    have hTime := hKin (n := 1) hT hY (1,0)
    have hRadius := hKin (n := 1) hT hY (0,1)
    have hDouble := (contDiffAt_const (c := (2 : ℝ))).mul hConn
    rw [hJ]
    exact (hTime.sub hDouble).prodMk (hRadius.neg.add hDouble)
  have hAxisTime {p : ℝ × ℝ} (hp : p ∈ seedMasterGraphTriangle 1 d) (hr : p.2 = 0) :
      p.1 ∈ Icc 0 d := by
    have ht : p.1 ∈ Icc 0 (1 * (d - p.2)) := hp.2
    simpa only [hr, sub_zero, one_mul] using ht
  refine ⟨?_, ?_, hJReg⟩
  · rintro ⟨s,r⟩ hp
    by_cases hr : 0 < r
    · exact (hJReg (s,r) hp hr).continuousAt.continuousWithinAt
    have hr₀ : r = 0 := le_antisymm (le_of_not_gt hr) hp.1.1
    subst r
    obtain ⟨hT, hTzero, hY, hYzero⟩ := h₀ s (hAxisTime hp rfl)
    have hSummand (i j : ι) :
        Tendsto (summand i j) (𝓝[seedMasterGraphTriangle 1 d] (s,0)) (𝓝 0) := by
      obtain ⟨K, hK, hEntry⟩ := (entry i j).bound
      let M := K * max C 0
      have hTi : ContinuousAt (fun z => T z i) (s,0) := (hCol hT i).continuousAt
      have hYj : ContinuousAt (fun z => Y z j) (s,0) := (hCol hY j).continuousAt
      have hLim (f : ℝ × ℝ → ι → ℝ) (k : ι)
          (hf : ContinuousAt (fun z => f z k) (s,0)) (hzero : f (s,0) = 0) :
          Tendsto (fun z => ‖f z k‖) (𝓝[seedMasterGraphTriangle 1 d] (s,0)) (𝓝 0) := by
        simpa [hzero] using hf.norm.continuousWithinAt.tendsto
      have hBound : Tendsto (fun z => ‖T z i‖ * M * ‖Y z j‖)
          (𝓝[seedMasterGraphTriangle 1 d] (s,0)) (𝓝 0) := by
        simpa only [zero_mul] using ((hLim T i hTi hTzero).mul
          (tendsto_const_nhds (x := M))).mul (hLim Y j hYj hYzero)
      refine squeeze_zero_norm' ?_ hBound
      filter_upwards [self_mem_nhdsWithin] with z hz
      by_cases hzpos : 0 < z.2
      · have hzBound : ‖A z i j‖ ≤ M := (hEntry (A z)).trans
          (mul_le_mul_of_nonneg_left ((h₁ z hz hzpos).2.1.trans (le_max_left _ _)) hK.le)
        simp only [summand, norm_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hzBound (norm_nonneg _)) (norm_nonneg _)
      · have hz₀ : z.2 = 0 := le_antisymm (le_of_not_gt hzpos) hz.1.1
        have hzEq : z = (z.1,0) := Prod.ext rfl hz₀
        have hTz : T z = 0 := hzEq ▸ (h₀ z.1 (hAxisTime hz hz₀)).2.1
        simpa only [summand, hTz, Pi.zero_apply, zero_mul, norm_zero] using
          mul_nonneg (mul_nonneg (norm_nonneg (T z i))
            (mul_nonneg hK.le (le_max_right C 0))) (norm_nonneg (Y z j))
    have hConn : ContinuousWithinAt conn (seedMasterGraphTriangle 1 d) (s,0) := by
      have hLim : Tendsto conn (𝓝[seedMasterGraphTriangle 1 d] (s,0)) (𝓝 0) := by
        have hSum := tendsto_finsetSum Finset.univ fun i _ =>
          tendsto_finsetSum Finset.univ fun j _ => hSummand i j
        simpa only [Finset.sum_const_zero] using hSum
      have hZero : conn (s,0) = 0 := by simp [conn, summand, hTzero]
      simpa only [ContinuousWithinAt, hZero] using hLim
    have hTime : ContinuousWithinAt (kin (1,0)) (seedMasterGraphTriangle 1 d) (s,0) :=
      (hKin (n := 0) hT hY (1,0)).continuousAt.continuousWithinAt
    have hRadius : ContinuousWithinAt (kin (0,1)) (seedMasterGraphTriangle 1 d) (s,0) :=
      (hKin (n := 0) hT hY (0,1)).continuousAt.continuousWithinAt
    have hDouble : ContinuousWithinAt (fun z => 2 * conn z)
        (seedMasterGraphTriangle 1 d) (s,0) := continuousWithinAt_const.mul hConn
    rw [hJ]
    exact (hTime.sub hDouble).prodMk (hRadius.neg.add hDouble)
  · intro s hs
    obtain ⟨_, hTzero, _, hYzero⟩ := h₀ s hs
    simp [J, facePolarCurrent, skewDot, hTzero, hYzero]

end QG.Scalar.Measurements.Stations
