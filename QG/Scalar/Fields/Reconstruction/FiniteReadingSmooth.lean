import QG.Scalar.Fields.Reconstruction.SampledJets
import QG.Scalar.Fields.Reconstruction.FourierMenu
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Smooth finite readings on the regular sampled metric domain. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields
open ScalarModel

private theorem spacetime_d4_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (E × Four)} (hU : IsOpen U) {F : E × Four → ℝ}
    {m : ℕ} (hF : ContDiffOn ℝ (m + 1 : ℕ) F U) (i : Index) :
    ContDiffOn ℝ m (fun q => d4 (fun z => F (q.1, z)) i q.2) U := by
  have h := (hF.fderiv_of_isOpen hU (by simp : (m : WithTop ℕ∞) + 1 ≤ ((m + 1 : ℕ) : WithTop ℕ∞))).clm_apply
    (contDiffOn_const : ContDiffOn ℝ m (fun _ : E × Four => ((0 : E), unit4 i)) U)
  refine h.congr fun q hq => ?_
  have hd := ((hF.differentiableOn (by simp)) q hq).differentiableAt (hU.mem_nhds hq)
  have hcomp := hd.hasFDerivAt.comp q.2 (f := fun z : Four => (q.1, z))
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
  change fderiv ℝ (F ∘ fun z => (q.1, z)) q.2 (unit4 i) = fderiv ℝ F q (0, unit4 i)
  rw [hcomp.fderiv]
  rfl

private theorem spacetime_jet_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (E × Four)} (hU : IsOpen U) {F : E × Four → ℝ}
    (hF : ∀ m : ℕ, ContDiffOn ℝ m F U) (indices : List Index) (m : ℕ) :
    ContDiffOn ℝ m (fun q => jet4 (fun z => F (q.1, z)) indices q.2) U := by
  induction indices generalizing m with
  | nil => exact hF m
  | cons i indices ih => exact spacetime_d4_contDiffOn hU (ih (m + 1)) i

private theorem det_contDiffOn {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {U : Set E} {G : E → Matrix ι ι ℝ} {m : ℕ}
    (hG : ∀ i j, ContDiffOn ℝ m (fun x => G x i j) U) :
    ContDiffOn ℝ m (fun x => (G x).det) U := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hG (σ i) i)

private theorem inv_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {G : E → Tensor} {m : ℕ}
    (hG : ∀ i j, ContDiffOn ℝ m (fun x => G x i j) U)
    (hinv : ∀ x ∈ U, (G x).det ≠ 0) (i j : Index) :
    ContDiffOn ℝ m (fun x => (G x)⁻¹ i j) U := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact ((det_contDiffOn hG).inv hinv).mul (contDiffOn_const.mul
    (det_contDiffOn fun a b => hG (j.succAbove a) (i.succAbove b)))

private theorem connection_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (E × Four)} (hU : IsOpen U) {G : E × Four → Tensor}
    (hG : ∀ (m : ℕ) i j, ContDiffOn ℝ m (fun q => G q i j) U)
    (hinv : ∀ q ∈ U, (G q).det ≠ 0) (m : ℕ) (a i j : Index) :
    ContDiffOn ℝ m (fun q => connection (fun z => G (q.1, z)) q.2 a i j) U := by
  unfold connection
  apply ContDiffOn.div_const
  exact ContDiffOn.sum fun b _ => (inv_contDiffOn (hG m) hinv a b).mul
    (((spacetime_d4_contDiffOn hU (hG (m + 1) b j) i).add
      (spacetime_d4_contDiffOn hU (hG (m + 1) b i) j)).sub
      (spacetime_d4_contDiffOn hU (hG (m + 1) i j) b))

private theorem riemann_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (E × Four)} (hU : IsOpen U) {G : E × Four → Tensor}
    (hG : ∀ (m : ℕ) i j, ContDiffOn ℝ m (fun q => G q i j) U)
    (hinv : ∀ q ∈ U, (G q).det ≠ 0) (m : ℕ) (a b i j : Index) :
    ContDiffOn ℝ m (fun q => riemann (fun z => G (q.1, z)) q.2 a b i j) U := by
  unfold riemann
  have hc := connection_contDiffOn hU hG hinv
  refine ((spacetime_d4_contDiffOn hU (hc (m + 1) a j b) i).sub
    (spacetime_d4_contDiffOn hU (hc (m + 1) a i b) j)).add ?_
  exact ContDiffOn.sum fun k _ => ((hc m a i k).mul (hc m k j b)).sub ((hc m a j k).mul (hc m k i b))

private theorem sampledComponent_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (E × Four)} (hU : IsOpen U) {G : E × Four → Tensor}
    {F : E × Four → ℝ} {D : E × Four → Form4}
    (hG : ∀ (m : ℕ) i j, ContDiffOn ℝ m (fun q => G q i j) U)
    (hF : ∀ m : ℕ, ContDiffOn ℝ m F U)
    (hD : ∀ (m : ℕ) i, ContDiffOn ℝ m (fun q => D q i) U)
    (hinv : ∀ q ∈ U, (G q).det ≠ 0) (m : ℕ) (r : Reading) :
    ContDiffOn ℝ m (fun q => Canonical.sampledComponent (fun z => G (q.1, z))
      (fun z => F (q.1, z)) q.2 (D q) r) U := by
  cases r with
  | metric i j indices _ =>
    exact spacetime_jet_contDiffOn hU (fun k => hG k i j) indices m
  | scalar indices _ =>
    cases indices with
    | nil => exact hF m
    | cons i _ => exact hD m i
  | curvature a b i j => exact riemann_contDiffOn hU hG hinv m a b i j
  | einstein i j =>
    have hRic (i j : Index) : ContDiffOn ℝ m (fun q => ricci (fun z => G (q.1, z)) q.2 i j) U := by
      simp only [ricci, Matrix.of_apply]
      exact ContDiffOn.sum fun a _ => riemann_contDiffOn hU hG hinv m a i a j
    simp only [Canonical.sampledComponent, Reading.value, ein, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, contract]
    refine (hRic i j).sub (((ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      (inv_contDiffOn (hG m) hinv a b).mul (hRic a b)).div_const 2).mul (hG m i j))
  | matter i j =>
    simp only [Canonical.sampledComponent, Canonical.stressAt, Matrix.of_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, contract]
    refine ((hD m i).mul (hD m j)).sub (((ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      (inv_contDiffOn (hG m) hinv a b).mul ((hD m a).mul (hD m b))).div_const 2).mul (hG m i j))

/-- The actual metric reconstructed by the canonical finite read before taking its jets. -/
def finiteReadMetric {c : Constants} {x : Realized c} {n : ℕ} (e : Canonical.Background x) (b : ℕ → Amp)
    (φ : Function4) (p : Four) (a : Sampling n) (u : SampleSpace a) (z : Four) : Tensor :=
  ∑ j, (a.weight j * φ (z - (p + a.offset j))) •
    liftMetric c (combination b (u j)) (e.lift (combination b (u j))) (p + a.offset j).2

set_option maxHeartbeats 600000 in
/-- All canonical readings are smooth on an open coordinate neighborhood with smooth node data
    and nonsingular reconstructed metric. -/
theorem finiteRead_contDiffOn {c : Constants} {x : Realized c} {n : ℕ}
    (e : Canonical.Background x) (b : ℕ → Amp) (φ : Function4)
    (hφ : ∀ m : ℕ, ContDiff ℝ m φ) (p : Four) (a : Sampling n)
    {U : Set (SampleSpace a)} (hU : IsOpen U)
    (hmetric : ∀ (m : ℕ) j i k, ContDiffOn ℝ m (fun u =>
      let y := combination b (u j)
      liftMetric c y (e.lift y) (p + a.offset j).2 i k) U)
    (hscalar : ∀ (m : ℕ) j, ContDiffOn ℝ m (fun u =>
      position (combination b (u j)) sc (p + a.offset j).2) U)
    (hgradient : ∀ (m : ℕ) j i, ContDiffOn ℝ m (fun u =>
      let y := combination b (u j)
      Canonical.scalarGradient c y (e.lift y) (p + a.offset j).2 i) U)
    (hinv : ∀ u ∈ U, (finiteReadMetric e b φ p a u p).det ≠ 0)
    (m : ℕ) (r : Reading) : ContDiffOn ℝ m (fun u => Canonical.finiteRead e b φ p a u r) U := by
  let G (q : SampleSpace a × Four) := finiteReadMetric e b φ p a q.1 q.2
  let F (q : SampleSpace a × Four) := ∑ j, a.weight j * φ (q.2 - (p + a.offset j)) *
    position (combination b (q.1 j)) sc (p + a.offset j).2
  let D (q : SampleSpace a × Four) (i : Index) := ∑ j,
    let y := combination b (q.1 j)
    a.weight j * φ (p - (p + a.offset j)) * Canonical.scalarGradient c y (e.lift y) (p + a.offset j).2 i
  let S : Set (SampleSpace a × Four) := U ×ˢ univ
  have hS : IsOpen S := hU.prod isOpen_univ
  have hfst : MapsTo Prod.fst S U := fun _ hq => hq.1
  have hkernel (m : ℕ) (j : Fin a.count) : ContDiffOn ℝ m
      (fun q : SampleSpace a × Four => a.weight j * φ (q.2 - (p + a.offset j))) S :=
    (contDiff_const.mul ((hφ m).comp (contDiff_snd.sub contDiff_const))).contDiffOn
  have hG (m : ℕ) (i k : Index) : ContDiffOn ℝ m (fun q => G q i k) S := by
    simp only [G, finiteReadMetric, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact ContDiffOn.sum fun j _ => (hkernel m j).mul ((hmetric m j i k).comp contDiffOn_fst hfst)
  have hF (m : ℕ) : ContDiffOn ℝ m F S :=
    ContDiffOn.sum fun j _ => (hkernel m j).mul ((hscalar m j).comp contDiffOn_fst hfst)
  have hD (m : ℕ) (i : Index) : ContDiffOn ℝ m (fun q => D q i) S :=
    ContDiffOn.sum fun j _ => contDiffOn_const.mul ((hgradient m j i).comp contDiffOn_fst hfst)
  let V : Set (SampleSpace a × Four) := S ∩ (fun q => (G q).det) ⁻¹' ({0}ᶜ : Set ℝ)
  have hV : IsOpen V := (det_contDiffOn (G := G) (hG 0)).continuousOn.isOpen_inter_preimage hS
    isOpen_compl_singleton
  have hVS : V ⊆ S := inter_subset_left
  have hsmooth := sampledComponent_contDiffOn (G := G) (F := F) (D := D) hV
    (fun m i j => (hG m i j).mono hVS)
    (fun m => (hF m).mono hVS) (fun m i => (hD m i).mono hVS) (fun _ hq => hq.2) m r
  have hmap : MapsTo (fun u : SampleSpace a => (u, p)) U V :=
    fun u hu => ⟨⟨hu, mem_univ _⟩, hinv u hu⟩
  change ContDiffOn ℝ m (fun u => Canonical.sampledComponent (fun z => G (u, z))
    (fun z => F (u, z)) p (D (u, p)) r) U
  exact hsmooth.comp (contDiffOn_id.prodMk contDiffOn_const) hmap

private theorem compact_smooth_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q U : Set E} (hQ : IsCompact Q) (hU : IsOpen U) (hQU : Q ⊆ U) :
    ∃ ψ : E → ℝ, HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧ (∀ m : ℕ, ContDiff ℝ m ψ) ∧
      ∀ u ∈ Q, ψ u = 1 := by
  classical
  obtain ⟨δ, hδ, hthick⟩ := hQ.exists_thickening_subset_open hU hQU
  obtain ⟨T, hTQ, hT, hcover⟩ := hQ.finite_cover_balls (show 0 < δ / 4 by positivity)
  let _ : Fintype T := hT.fintype
  let β (q : T) : ContDiffBump q.val := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let ψ (u : E) := 1 - ∏ q : T, (1 - β q u)
  let B := ⋃ q : T, Metric.closedBall q.val (δ / 2)
  have hB : IsCompact B := isCompact_iUnion fun _ => isCompact_closedBall _ _
  have hBU : B ⊆ U := by
    intro u hu
    obtain ⟨q, hq⟩ := mem_iUnion.mp hu
    apply hthick (Metric.ball_subset_thickening (hTQ q.property) δ ?_)
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hq).trans_lt (by linarith))
  have hzero (u : E) (hu : u ∉ B) : ψ u = 0 := by
    have hβzero (q : T) : β q u = 0 := by
      apply (β q).zero_of_le_dist
      change δ / 2 ≤ dist u q.val
      by_contra! hlt
      exact hu (mem_iUnion.mpr ⟨q, Metric.mem_closedBall.mpr hlt.le⟩)
    simp only [ψ, hβzero, sub_zero, Finset.prod_const_one, sub_self]
  have hsup : Function.support ψ ⊆ B := fun u hu => by
    by_contra hout
    exact hu (hzero u hout)
  refine ⟨ψ, HasCompactSupport.intro hB hzero, (closure_minimal hsup hB.isClosed).trans hBU, ?_, ?_⟩
  · intro m
    exact contDiff_const.sub (contDiff_prod fun q _ => contDiff_const.sub (β q).contDiff)
  · intro u hu
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hcover hu)
    obtain ⟨hqT, huq⟩ := mem_iUnion.mp hq
    let q' : T := ⟨q, hqT⟩
    have hβone : β q' u = 1 := (β q').one_of_mem_closedBall
      (Metric.mem_closedBall.mpr (Metric.mem_ball.mp huq).le)
    have hprod : (∏ v : T, (1 - β v u)) = 0 := Finset.prod_eq_zero (Finset.mem_univ q') (by rw [hβone, sub_self])
    simp only [ψ, hprod, sub_zero]

/-- A locally smooth real reading has a globally smooth compactly supported representative on its carrier. -/
theorem smooth_extension_on_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q U : Set E} (hQ : IsCompact Q) (hU : IsOpen U) (hQU : Q ⊆ U)
    (f : E → ℝ) (hf : ∀ m : ℕ, ContDiffOn ℝ m f U) :
    ∃ F : E → ℝ, HasCompactSupport F ∧ (∀ m : ℕ, ContDiff ℝ m F) ∧ ∀ u ∈ Q, F u = f u := by
  obtain ⟨ψ, hψcompact, hψsupport, hψsmooth, hψone⟩ := compact_smooth_cutoff hQ hU hQU
  refine ⟨fun u => ψ u * f u, hψcompact.mul_right, ?_, fun u hu => ?_⟩
  swap
  · change ψ u * f u = f u
    rw [hψone u hu, one_mul]
  intro m
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u ∈ U
  · exact ((hψsmooth m).contDiffAt).mul ((hf m u hu).contDiffAt (hU.mem_nhds hu))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hn : (tsupport ψ)ᶜ ∈ 𝓝 u := (isClosed_tsupport _).isOpen_compl.mem_nhds (fun h => hu (hψsupport h))
    filter_upwards [hn] with v hv
    have hz : ψ v = 0 := Function.notMem_support.mp (fun h => hv (subset_closure h))
    simp [hz]

/-- A compact family of smooth finite readings has a common finite interpolating Fourier menu. -/
theorem finiteRead_interpolates_finite_menu {c : Constants} {x : Realized c} {n : ℕ}
    (e : Canonical.Background x) (b : ℕ → Amp) (φ : Function4) (a : Sampling n)
    {D : Set History} (i : ℕ) {K : Set Four} (hK : IsCompact K)
    {Q U : Set (SampleSpace a)} (hQ : IsCompact Q) (hU : IsOpen U) (hQU : Q ⊆ U)
    (hreached : ∀ p ∈ K, ∀ d ∈ D,
      (fun j k => ell c (coordinate c b k.val) (Canonical.segment e d i (p + a.offset j).1)) ∈
        _root_.interior Q)
    (hbranch : ∀ u ∈ Q, ∀ j, Canonical.TangentBuffer.OnBranch e.stationaryBranch (combination b (u j)))
    (hsmooth : ∀ p ∈ K, ∀ r, ∀ m : ℕ, ContDiffOn ℝ m (fun u => Canonical.finiteRead e b φ p a u r) U)
    (hjoint : ∀ r, ContinuousOn (fun q : Four × SampleSpace a => Canonical.finiteRead e b φ q.1 a q.2 r)
      (K ×ˢ Q)) :
    ∃ (select : Four → Reading → PolynomialRead a) (menu : List (PolynomialRead a)),
      (∀ p r, select p r ∈ menu) ∧ ∀ p ∈ K, ∀ r, Canonical.Interpolates e b D i p φ r (select p r) := by
  let _ : Finite Reading := reading_finite
  have hε : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  obtain ⟨select, menu, hmem, happ⟩ := fourier_sample_finite_family_menu hK hQ _ hjoint hε
  refine ⟨select, menu, hmem, fun p hp r => ⟨Q, hQ, hreached p hp, hbranch, ?_, happ p hp r⟩⟩
  exact smooth_extension_on_compact hQ hU hQU _ (hsmooth p hp r)

end QG.Scalar.Fields
