import QG.Scalar.Measurements.Area.Focusing.AreaFocusingReflectedSky

/-! Pull back the regular signed spacetime fields on one physical ray slab. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

/-- An open signed spacetime date domain containing the vacuum affine
slab also contains every ray through one compact angular collar at
sufficiently small signed amplitude. -/
theorem matchedSky_sample_signedFields {g : ℝ → Metric4} {φ : ℝ → Function4}
    {tip : Four} {U : ℝ → Rays} (hSky : QG.Canonical.AreaSource.MatchedSky g tip U)
    (hZero : ∀ n t, U 0 n t = tip + t • ((-1 : ℝ),n))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {b : ℝ} (hb : 0 < b)
    (hVac : ∀ t ∈ Icc 0 b, (0,tip.1 - t) ∈ V)
    (hg : ∀ i j, ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × Space3 => g p.1.1 (p.1.2,p.2) i j)
      (V ×ˢ univ))
    (hφ : ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × Space3 => φ p.1.1 (p.1.2,p.2)) (V ×ˢ univ)) :
    ∃ δ > (0 : ℝ), ∃ N : Set Space3, IsOpen N ∧ Metric.sphere (0 : Space3) 1 ⊆ N ∧
      N ⊆ {n | 0 < ‖n‖} ∧
      let W := (Ioo (-δ) δ ×ˢ N) ×ˢ Icc 0 b
      (∀ i j, ContDiffOn ℝ 3 (fun p : (ℝ × Space3) × ℝ =>
        g p.1.1 (U p.1.1 p.1.2 p.2) i j) W) ∧
      ContDiffOn ℝ 3 (fun p : (ℝ × Space3) × ℝ => φ p.1.1 (U p.1.1 p.1.2 p.2)) W := by
  let N := {n : Space3 | 1/2 < ‖n‖} ∩ {n : Space3 | ‖n‖ < 2}
  let K := {n : Space3 | 1/2 ≤ ‖n‖} ∩ Metric.closedBall (0 : Space3) 2
  let C := K ×ˢ Icc 0 b
  let F := focusingRayReflection (fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2)
  let O (r : ℝ) := (Ioo (-r) r ×ˢ {n : Space3 | 0 < ‖n‖}) ×ˢ Ioo (-(b + 1)/6) (b + 1)
  have hN : IsOpen N := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hNK : N ⊆ K := by
    intro n hn
    have h₁ : 1/2 < ‖n‖ := hn.1
    have h₂ : ‖n‖ < 2 := hn.2
    exact ⟨h₁.le, by simpa [Metric.mem_closedBall, dist_zero_right] using h₂.le⟩
  have hSubN : N ⊆ {n : Space3 | 0 < ‖n‖} := fun _ hn => (by norm_num : (0 : ℝ) < 1/2).trans hn.1
  have hSubK : K ⊆ {n : Space3 | 0 < ‖n‖} := fun _ hn => (by norm_num : (0 : ℝ) < 1/2).trans_le hn.1
  have hSphere : Metric.sphere (0 : Space3) 1 ⊆ N := by
    intro n hn
    have h := mem_sphere_zero_iff_norm.mp hn
    exact ⟨by norm_num [h], by norm_num [h]⟩
  have hC : IsCompact C := ((isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const continuous_norm)).prod isCompact_Icc
  obtain ⟨β,hβ,hRef⟩ := matchedSky_reflected_rays hSky (show 0 < b+1 by linarith)
  have hOpen (r : ℝ) : IsOpen (O r) :=
    (isOpen_Ioo.prod (isOpen_lt continuous_const continuous_norm)).prod isOpen_Ioo
  have hRef5 : ContDiffOn ℝ 5 F (O β) :=
    hRef β hβ le_rfl _ (isOpen_lt continuous_const continuous_norm) Subset.rfl
  let j (v : ℝ × Space3 × ℝ) : (ℝ × Space3) × ℝ := ((v.1,v.2.1),v.2.2)
  have hj : Continuous j := (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have hDom (a : ℝ) (ha : a ∈ Ioo (-β) β) (z : Space3 × ℝ) (hz : z ∈ C) :
      j (a,z) ∈ O β :=
    ⟨⟨ha,hSubK hz.1⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hDates : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ z ∈ C, (a,(F (j (a,z))).1) ∈ V := by
    apply hC.eventually_forall_of_forall_eventually
    intro z hz
    have hF0 := hRef5.contDiffAt ((hOpen β).mem_nhds (hDom 0 ⟨by linarith,hβ⟩ z hz))
    have hCont : ContinuousAt (fun p : ℝ × Space3 × ℝ => (p.1,(F (j p)).1)) (0,z) :=
      continuousAt_fst.prodMk ((hF0.continuousAt.comp hj.continuousAt).fst)
    have hAlong : (0,(F (j (0,z))).1) ∈ V := by
      have hEqual : F (j (0,z)) = U 0 z.1 z.2 := focusingRayReflection_of_nonneg hz.2.1
      simpa only [hEqual, hZero, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_neg_one, sub_eq_add_neg]
        using hVac z.2 hz.2
    exact hCont.preimage_mem_nhds (hV.mem_nhds hAlong)
  obtain ⟨r,hr,hDates⟩ := Metric.eventually_nhds_iff.mp hDates
  let δ := min β r
  have hδ : 0 < δ := lt_min hβ hr
  let W := (Ioo (-δ) δ ×ˢ N) ×ˢ Icc 0 b
  have hW : W ⊆ O β := by
    intro p hp
    have hle : δ ≤ β := min_le_left _ _
    exact hDom p.1.1 ⟨(neg_le_neg hle).trans_lt hp.1.1.1,hp.1.1.2.trans_le hle⟩
      (p.1.2,p.2) ⟨hNK hp.1.2,hp.2⟩
  have hU : ContDiffOn ℝ 3 (fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2) W :=
    ((hRef5.of_le (by norm_num : (3 : ℕ∞ω) ≤ 5)).mono hW).congr fun p hp =>
      (focusingRayReflection_of_nonneg (f := fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2) hp.2.1).symm
  let P (p : (ℝ × Space3) × ℝ) := ((p.1.1,(U p.1.1 p.1.2 p.2).1),(U p.1.1 p.1.2 p.2).2)
  have hP : ContDiffOn ℝ 3 P W := (contDiffOn_fst.fst.prodMk hU.fst).prodMk hU.snd
  have hMap : MapsTo P W (V ×ˢ univ) := by
    intro p hp
    have hdist : dist p.1.1 (0 : ℝ) < r := by
      rw [Real.dist_eq,sub_zero]
      exact (abs_lt.mpr hp.1.1).trans_le (min_le_right _ _)
    have hDate := hDates hdist (p.1.2,p.2) ⟨hNK hp.1.2,hp.2⟩
    have hEqual : F (j (p.1.1,p.1.2,p.2)) = U p.1.1 p.1.2 p.2 :=
      focusingRayReflection_of_nonneg hp.2.1
    exact ⟨by simpa only [hEqual] using hDate,mem_univ _⟩
  exact ⟨δ,hδ,N,hN,hSphere,hSubN,fun i j => (hg i j).comp hP hMap,hφ.comp hP hMap⟩

end QG.Scalar.Laboratory
