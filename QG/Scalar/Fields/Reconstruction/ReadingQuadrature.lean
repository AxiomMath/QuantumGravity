import QG.Scalar.Fields.Reconstruction.ReadingJetChart
import QG.Scalar.Fields.Reconstruction.ReadingJetLimit
import QG.Scalar.Fields.Reconstruction.ReadingRank

/-! The joint rank and positive quadrature limit for the actual sampled fields. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet

private theorem kernel_quadrature_uniform {P : Type*} [PseudoMetricSpace P] {K : Set P}
    (hK : IsCompact K) {ρ : ℝ} {A : ∀ n, Sampling n} (hA : Quadrature ρ A)
    (k : Function4) (hk : Continuous k) (F : P × Four → ℝ)
    (hF : ContinuousOn F (K ×ˢ Metric.closedBall (0 : Four) ρ))
    (G : ∀ n, P → Fin (A n).count → ℝ)
    (hG : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ p ∈ K, ∀ j, ‖G n p j - F (p, (A n).offset j)‖ < η) :
    TendstoUniformlyOn (fun n p => ∑ j, (A n).weight j * k ((A n).offset j) * G n p j)
      (fun p => ∫ z in Metric.closedBall (0 : Four) ρ, k z * F (p,z)) atTop K := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Four) ρ).exists_bound_of_continuousOn hk.continuousOn
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hM : 0 < max C 0 + 1 := by positivity
  have herr (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, ∀ p ∈ K, ∀ j,
      ‖k ((A n).offset j) * G n p j - k ((A n).offset j) * F (p, (A n).offset j)‖ ≤ η := by
    filter_upwards [hG (η / (max C 0 + 1)) (div_pos hη hM)] with n hn
    intro p hp j
    rw [← mul_sub, norm_mul]
    have hnode : (A n).offset j ∈ Metric.closedBall 0 ρ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hA.1 n j
    calc
      _ ≤ (max C 0 + 1) * (η / (max C 0 + 1)) :=
        mul_le_mul ((hC _ hnode).trans (by linarith [le_max_left C 0])) (hn p hp j).le
          (norm_nonneg _) hM.le
      _ = η := by field_simp [hM.ne']
  filter_upwards [quadrature_sampled_uniform_on hK hA (fun q => k q.2 * F q)
    ((hk.comp continuous_snd).continuousOn.mul hF) (fun n p j => k ((A n).offset j) * G n p j)
    herr hε] with n hn
  intro p hp
  simpa only [dist_comm, dist_eq_norm, mul_assoc] using hn p hp

private theorem kernel_integral_continuousOn {P : Type*} [PseudoMetricSpace P] {K : Set P}
    (hK : IsCompact K) {ρ : ℝ} {A : ∀ n, Sampling n} (hA : Quadrature ρ A)
    (k : Function4) (hk : Continuous k) (F : P × Four → ℝ)
    (hF : ContinuousOn F (K ×ˢ Metric.closedBall (0 : Four) ρ)) :
    ContinuousOn (fun p => ∫ z in Metric.closedBall (0 : Four) ρ, k z * F (p,z)) K := by
  have ht := kernel_quadrature_uniform hK hA k hk F hF (fun n p j => F (p, (A n).offset j))
    (fun η hη => Eventually.of_forall fun _ _ _ _ => by simpa using hη)
  apply ht.continuousOn
  apply Eventually.frequently
  exact Eventually.of_forall fun n => continuousOn_finsetSum _ fun j _ =>
    (hF.comp (continuous_id.prodMk continuous_const).continuousOn fun p hp =>
      ⟨hp, by simpa only [Metric.mem_closedBall, dist_zero_right] using hA.1 n j⟩).const_mul _

/-- The mollified metric two-jet, scalar value and canonical gradient on the
quadrature ball. The derivatives land on the kernel only for the metric. -/
def mollifiedReadingJet {P : Type*} (ρ : ℝ) (φ : Function4) (G : P × Four → Tensor)
    (f : P × Four → ℝ) (D : P × Four → Form4) (p : P) : ReadingJet :=
  let I (indices : List Index) (F : Four → ℝ) :=
    ∫ z in Metric.closedBall (0 : Four) ρ, jet4 φ indices (-z) * F z
  ((Matrix.of fun i j => I [] (fun z => G (p,z) i j),
    fun k => Matrix.of fun i j => I [k] (fun z => G (p,z) i j),
    fun k l => Matrix.of fun i j => I [k,l] (fun z => G (p,z) i j)),
    I [] (fun z => f (p,z)),
    fun i => I [] (fun z => D (p,z) i))

section Stationary

variable {P : Type*} [PseudoMetricSpace P] {K : Set P}
variable {c : Constants} {x : Realized c} (e : Canonical.Background x)
variable {ρ : ℝ} {A : ∀ n, Sampling n} {φ : Function4} {b : ℕ → Amp}
variable (centre : P → Four) (y : P × Four → Amp)

def readingNodeMetric (q : P × Four) : Tensor :=
  liftMetric c (y q) (e.lift (y q)) (centre q.1 + q.2).2

def readingNodeScalar (q : P × Four) : ℝ := position (y q) sc (centre q.1 + q.2).2

def readingNodeGradient (q : P × Four) : Form4 :=
  Canonical.scalarGradient c (y q) (e.lift (y q)) (centre q.1 + q.2).2

/-- The continuum limit of the prescribed finite sample jets at a fixed
mollifier radius. Each node uses the canonical rank coordinates. -/
theorem finiteReadingJet_rank_quadrature (B : StationaryEnergy c) (hr : e.radius ≤ B.radius)
    (hlift : ∀ v, inBall e.radius v → SmoothEnergy v → e.lift v = B.lift v)
    (hb : XBasis b) (hK : IsCompact K) (hA : Quadrature ρ A) (hφ : Mollifier ρ φ)
    (hc : ContinuousOn centre K)
    (hy : ∀ q ∈ K ×ˢ Metric.closedBall (0 : Four) ρ, SmoothEnergy (y q) ∧ inBall e.radius (y q))
    (hz : ContinuousOn (fun q => coordinates 2 (y q)) (K ×ˢ Metric.closedBall (0 : Four) ρ)) :
    let J := mollifiedReadingJet ρ φ (readingNodeMetric e centre y) (readingNodeScalar centre y) (readingNodeGradient e centre y)
    ContinuousOn J K ∧ TendstoUniformlyOn (fun n p =>
      finiteReadingJet e b φ (centre p) (A n)
        (fun j k => ell c (coordinate c b k.val) (y (p, (A n).offset j)))) J atTop K := by
  let D := K ×ˢ Metric.closedBall (0 : Four) ρ
  let r (q : P × Four) := (centre q.1 + q.2).2
  let v (q : P × Four) := (coordinates 2 (y q), r q)
  have hD : IsCompact D := hK.prod (isCompact_closedBall _ _)
  have hr' : ContinuousOn r D := ((hc.comp continuousOn_fst fun _ hq => hq.1).add continuousOn_snd).snd
  have hV : ContinuousOn v D := hz.prodMk hr'
  have hb' (q : P × Four) (hq : q ∈ D) : inBall B.radius (y q) :=
    ⟨(hy q hq).2.1, (hy q hq).2.2.trans_le hr⟩
  have hVL (q : P × Four) (hq : q ∈ D) : e.lift (y q) = B.lift (y q) :=
    hlift _ (hy q hq).2 (hy q hq).1
  have hG (i j : Index) : ContinuousOn (fun q => readingNodeMetric e centre y q i j) D :=
    ((strongReadingMetric_continuousOn B i j).comp hV fun q hq =>
      ⟨reading_coordinates_ball B (hb' q hq), mem_univ _⟩).congr fun q hq => by
      simp only [Function.comp_apply, v, r, readingNodeMetric, hVL q hq, strongReadingMetric_eq B (hy q hq).1]
  have hf : ContinuousOn (readingNodeScalar centre y) D :=
    (strongReadingScalar_continuous.continuousOn.comp hV fun _ _ => mem_univ _).congr fun q hq => by
      simp only [Function.comp_apply, v, r, readingNodeScalar, strongReadingScalar_eq (hy q hq).1]
  have hd (i : Index) : ContinuousOn (fun q => readingNodeGradient e centre y q i) D :=
    ((strongReadingGradient_continuousOn B i).comp hV fun q hq =>
      ⟨reading_coordinates_ball B (hb' q hq), reading_metric_det_pos B (hb' q hq) (hy q hq).1 _⟩).congr
      fun q hq => by simp only [Function.comp_apply, v, r, readingNodeGradient, hVL q hq, strongReadingGradient_eq B (hy q hq).1]
  have hYcompact : IsCompact (coordinates 2 '' (y '' D)) := by
    rw [image_image]
    exact hD.image_of_continuousOn hz
  have happ {ε : ℝ} (hε : 0 < ε) := strongReading_rank_uniform B hb
    (S := y '' D) (by rintro _ ⟨q,hq,rfl⟩; exact ⟨(hy q hq).1, hb' q hq⟩) hYcompact
      (hD.image_of_continuousOn hr') hε
  have hnode (n : ℕ) (p : P) (hp : p ∈ K) (j : Fin (A n).count) :
      (p, (A n).offset j) ∈ D :=
    ⟨hp, by simpa only [Metric.mem_closedBall, dist_zero_right] using hA.1 n j⟩
  have hrank (n : ℕ) (p : P) (hp : p ∈ K) (j : Fin (A n).count) :
      inBall e.radius (reconstructRank c b (A n).rank (y (p, (A n).offset j))) := by
    let v := y (p, (A n).offset j)
    have hv := (hy _ (hnode n p hp j)).2
    exact ⟨reconstructRank_valid c hb _ _, (reconstructRank_contract c hb _ hv.1).trans_lt hv.2⟩
  have hApprox (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ p ∈ K, ∀ j : Fin (A n).count,
      let q := (p, (A n).offset j)
      let w := reconstructRank c b (A n).rank (y q)
      (∀ i k, ‖liftMetric c w (e.lift w) (r q) i k - readingNodeMetric e centre y q i k‖ < ε) ∧
      ‖position w sc (r q) - readingNodeScalar centre y q‖ < ε ∧
      ∀ i, ‖Canonical.scalarGradient c w (e.lift w) (r q) i - readingNodeGradient e centre y q i‖ < ε := by
    filter_upwards [(tendsto_atTop_mono (fun n => (A n).grows) tendsto_id).eventually (happ hε)] with n hn
    intro p hp j
    let q := (p, (A n).offset j)
    have he := hlift _ (hrank n p hp j) (combination_smoothEnergy hb _)
    simpa only [Real.norm_eq_abs, readingNodeMetric, readingNodeScalar, readingNodeGradient, he, hVL (p, (A n).offset j) (hnode n p hp j), r]
      using hn _ (mem_image_of_mem y (hnode n p hp j)) _ (mem_image_of_mem r (hnode n p hp j))
  have hker (ls : List Index) : Continuous (fun z : Four => jet4 φ ls (-z)) :=
    (jet4_smooth_of_smooth hφ.2.1 ls 0).continuous.comp continuous_neg
  have hI (ls : List Index) (F : P × Four → ℝ) (hF : ContinuousOn F D) :=
    kernel_integral_continuousOn hK hA _ (hker ls) F hF
  have hQ (ls : List Index) (F : P × Four → ℝ) (hF : ContinuousOn F D)
      (G : ∀ n, P → Fin (A n).count → ℝ)
      (hG : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ p ∈ K, ∀ j,
        ‖G n p j - F (p, (A n).offset j)‖ < η) :=
    kernel_quadrature_uniform hK hA _ (hker ls) F hF G hG
  have hm (ls : List Index) : ContinuousOn
      (fun p => Matrix.of fun i j => ∫ z in Metric.closedBall (0 : Four) ρ,
        jet4 φ ls (-z) * readingNodeMetric e centre y (p,z) i j) K :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => hI ls _ (hG i j)
  have hMq (ls : List Index) (i k : Index) :=
    hQ ls _ (hG i k) (fun n p j =>
      let q := (p, (A n).offset j)
      let v := reconstructRank c b (A n).rank (y q)
      liftMetric c v (e.lift v) (r q) i k) fun η hη =>
        (hApprox η hη).mono fun _ hn p hp j => (hn p hp j).1 i k
  have hSq := hQ [] _ hf (fun n p j => position
    (reconstructRank c b (A n).rank (y (p, (A n).offset j))) sc (r (p, (A n).offset j))) fun η hη =>
      (hApprox η hη).mono fun _ hn p hp j => (hn p hp j).2.1
  have hDq (i : Index) := hQ [] _ (hd i) (fun n p j =>
    let q := (p, (A n).offset j)
    let v := reconstructRank c b (A n).rank (y q)
    Canonical.scalarGradient c v (e.lift v) (r q) i) fun η hη =>
      (hApprox η hη).mono fun _ hn p hp j => (hn p hp j).2.2 i
  refine ⟨?_, readingJet_uniformOn_of_components (hMq []) (fun k => hMq [k])
    (fun k l => hMq [k,l]) hSq hDq⟩
  exact ((hm []).prodMk ((continuousOn_pi.mpr fun k => hm [k]).prodMk
    (continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun l => hm [k,l]))).prodMk
    ((hI [] _ hf).prodMk (continuousOn_pi.mpr fun i => hI [] _ (hd i)))

end Stationary
end QG.Scalar.Fields
