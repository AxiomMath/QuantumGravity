import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! Uniform directional difference quotients near a compact family of base points. -/

noncomputable section
open Asymptotics Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2400000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem eventually_directional_error {P : E → F} {p w : E}
    (hP : AnalyticAt ℝ P p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : (ℝ × E) × (E × E) in 𝓝 ((0, 0), (p, w)), z.1.1 ≠ 0 →
      ‖z.1.1⁻¹ • (P (z.2.1 + z.1.1 • (z.1.2 + z.2.2)) - P z.2.1) -
        fderiv ℝ P z.2.1 z.2.2‖ < ε := by
  let Z := (ℝ × E) × (E × E)
  let z₀ : Z := ((0, 0), (p, w))
  let step (z : Z) := z.1.1
  let base (z : Z) := z.2.1
  let dir (z : Z) := z.1.2 + z.2.2
  let arg (z : Z) := base z + step z • dir z
  let D := fderiv ℝ P
  have hstep : ContinuousAt step z₀ := (continuous_fst.comp continuous_fst).continuousAt
  have hbase : ContinuousAt base z₀ := (continuous_fst.comp continuous_snd).continuousAt
  have hdir : ContinuousAt dir z₀ :=
    ((continuous_snd.comp continuous_fst).add (continuous_snd.comp continuous_snd)).continuousAt
  have harg : ContinuousAt arg z₀ := hbase.add (hstep.smul hdir)
  have hpair : Tendsto (fun z => (arg z, base z)) (𝓝 z₀) (𝓝 (p, p)) := by
    simpa only [z₀, arg, base, step, zero_smul, add_zero] using (harg.prodMk hbase).tendsto
  let M := ‖w‖ + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  let η := (ε / 2) / M
  have hη : 0 < η := div_pos (half_pos hε) hM
  have hbound : ∀ᶠ z in 𝓝 z₀, ‖dir z‖ < M :=
    hdir.norm.tendsto.eventually (gt_mem_nhds (by simpa only [z₀, dir, zero_add, M] using lt_add_one ‖w‖))
  have hrem := hpair.eventually (hP.hasStrictFDerivAt.isLittleO.bound hη)
  have hcoef : ContinuousAt (fun z : Z => D p (dir z) - D (base z) z.2.2) z₀ :=
    ((D p).continuous.continuousAt.comp hdir).sub
      ((hP.fderiv.continuousAt.comp hbase).clm_apply (continuous_snd.comp continuous_snd).continuousAt)
  have hcoef₀ : Tendsto (fun z : Z => D p (dir z) - D (base z) z.2.2) (𝓝 z₀) (𝓝 0) := by
    simpa only [z₀, dir, base, zero_add, sub_self] using hcoef.tendsto
  have hclose : ∀ᶠ z : Z in 𝓝 z₀, ‖D p (dir z) - D (base z) z.2.2‖ < ε / 2 := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      hcoef₀.eventually (Metric.ball_mem_nhds (0 : F) (half_pos hε))
  filter_upwards [hbound, hrem, hclose] with z hnorm hremz hclosez
  intro hnz
  have hz : step z ≠ 0 := hnz
  have he : arg z - base z = step z • dir z := by simp only [arg, add_sub_cancel_left]
  change ‖P (arg z) - P (base z) - D p (arg z - base z)‖ ≤ η * ‖arg z - base z‖ at hremz
  have hscale : (step z)⁻¹ • (P (arg z) - P (base z)) - D p (dir z) =
      (step z)⁻¹ • (P (arg z) - P (base z) - D p (arg z - base z)) := by
    simp only [he, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have herr : ‖(step z)⁻¹ • (P (arg z) - P (base z)) - D p (dir z)‖ < ε / 2 := by
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_inv]
    calc
      _ ≤ |step z|⁻¹ * (η * ‖arg z - base z‖) :=
        mul_le_mul_of_nonneg_left hremz (inv_nonneg.mpr (abs_nonneg _))
      _ = η * ‖dir z‖ := by
        rw [he, norm_smul, Real.norm_eq_abs]
        have hn : |step z| ≠ 0 := abs_ne_zero.mpr hz
        field_simp [hn]
      _ < ε / 2 := by
        exact (mul_lt_mul_of_pos_left hnorm hη).trans_eq (div_mul_cancel₀ _ hM.ne')
  let A := (step z)⁻¹ • (P (arg z) - P (base z))
  let Q := D p (dir z)
  let B := D (base z) z.2.2
  change ‖A - B‖ < ε
  rw [show A - B = (A - Q) + (Q - B) by abel]
  exact (norm_add_le _ _).trans_lt (by simpa only [add_halves] using add_lt_add herr hclosez)

/-- Strict differentiability and continuity of the derivative give a uniform
slope limit when the base points and limiting velocities range over one compact image. -/
theorem tendstoUniformlyOn_directionalSlope {ι : Type*} [TopologicalSpace ι] {S : Set ι}
    {P : E → F} {p w : ι → E} {q : ℝ → ι → E}
    (hS : IsCompact S) (hp : ContinuousOn p S) (hw : ContinuousOn w S)
    (hP : ∀ i ∈ S, AnalyticAt ℝ P (p i))
    (hq : TendstoUniformlyOn q w (𝓝[≠] (0 : ℝ)) S) :
    TendstoUniformlyOn (fun h i => h⁻¹ • (P (p i + h • q h i) - P (p i)))
      (fun i => fderiv ℝ P (p i) (w i)) (𝓝[≠] (0 : ℝ)) S := by
  let k (i : ι) := (p i, w i)
  let K := k '' S
  have hK : IsCompact K := hS.image_of_continuousOn (hp.prodMk hw)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have he := hK.eventually_forall_of_forall_eventually (P := fun z (b : E × E) =>
    z.1 ≠ 0 → ‖z.1⁻¹ • (P (b.1 + z.1 • (z.2 + b.2)) - P b.1) - fderiv ℝ P b.1 b.2‖ < ε)
    (x₀ := ((0 : ℝ), (0 : E))) (by
      rintro _ ⟨i, hi, rfl⟩
      exact eventually_directional_error (hP i hi) hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp he
  have hsmall : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ Metric.ball (0 : ℝ) δ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ)
  have hnz : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ ({0} : Set ℝ)ᶜ := self_mem_nhdsWithin
  filter_upwards [hsmall, hnz, Metric.tendstoUniformlyOn_iff.mp hq δ hδ] with h hh hz hqi
  intro i hi
  have hpair : (h, q h i - w i) ∈ Metric.ball ((0 : ℝ), (0 : E)) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    change dist h 0 < δ ∧ dist (q h i - w i) 0 < δ
    exact ⟨hh, by rw [dist_zero_right, norm_sub_rev, ← dist_eq_norm]; exact hqi i hi⟩
  have hlocal := hball hpair (k i) (mem_image_of_mem k hi) hz
  rw [dist_comm, dist_eq_norm]
  simpa only [k, sub_add_cancel] using hlocal

end QG.Scalar.Geometry.Dirichlet
