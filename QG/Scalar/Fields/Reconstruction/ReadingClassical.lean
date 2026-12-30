import QG.Scalar.Fields.Reconstruction.ReadingLimit
import QG.Scalar.Fields.Reconstruction.ReadingLocalMenu
import QG.Scalar.Fields.Reconstruction.ReadingCarrier
import QG.Scalar.Fields.Reconstruction.ReadingBuffer
import QG.Scalar.Fields.Reconstruction.ReadingAssembly
import QG.Scalar.Fields.Peierls.WaitParam
import Mathlib.Topology.Metrizable.Uniformity

/-! The classical reconstruction at compact families of canonical waits. -/

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Uniformity

namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet ReadingOrbit

variable {c : Constants} {x : Realized c} (e : Canonical.Background x)
variable {b : ℕ → Amp} {D : Set History} {K : Set Four} {i : ℕ}

private theorem wait_readMetric_contDiff {d : History} (hd : Canonical.Regular e d)
    (hi : i < d.length) {p : Four} {R : ℝ}
    (hdates : ∀ z ∈ Metric.ball p R, z.1 ∈ ScalarModel.interior d i) (a b : Index) :
    ContDiffOn ℝ 2 (fun z => Canonical.waitMetric e d i z a b) (Metric.ball p R) := by
  obtain ⟨δ, _, _, _, ht, hr, _⟩ := e.regularOpening hd hi
  obtain ⟨I, _, hI, hs⟩ := hr.smooth
  exact ((hs.metric c a b).of_le (by simp)).mono fun z hz =>
    ⟨hI (Ioo_subset_Icc_self (ht (hdates z hz))), mem_univ _⟩

private theorem wait_readMetric_det_ne_zero {d : History} (hd : Canonical.Regular e d) (hi : i < d.length)
    {p : Four} (hp : p.1 ∈ ScalarModel.interior d i) : (Canonical.waitMetric e d i p).det ≠ 0 := by
  obtain ⟨_, _, _, hsub, hs, _, _⟩ := regularWaitSolved e hd hi
  obtain ⟨hy, hsm, _⟩ := hs.2 p.1 (hsub (uIoo_subset_uIcc_self hp))
  have hm := (((e.constrained _ hy hsm).1.margins p.2).2.2.2).ne
  simpa only [Canonical.waitMetric, metricPath, Pi.zero_apply, add_zero] using hm

private theorem diff_from_ball {p z : Four} {R : ℝ} (hz : z ∈ Metric.ball p R) :
    ‖z - p‖ ≤ R := (Metric.mem_ball.mp hz).le

private theorem sampled_wait_menu {P : Type*} [PseudoMetricSpace P] {S : Set P}
    (hS : IsCompact S) (centre : P → Four) (hc : ContinuousOn centre S) (d : P → History)
    (hreached : ∀ p ∈ K, ∀ h ∈ D, ∃ q ∈ S, centre q = p ∧ d q = h)
    (hparam : ∀ q ∈ S, centre q ∈ K ∧ d q ∈ D)
    (B : StationaryEnergy c) (hr : e.radius ≤ B.radius)
    (hlift : ∀ y, inBall e.radius y → SmoothEnergy y → e.lift y = B.lift y)
    (hb : XBasis b) (hD : Canonical.GoodFamily e D) (hK : Inside D i K)
    {n : ℕ} {a : Sampling n} {φ : Function4} (hφ : ∀ m : ℕ, ContDiff ℝ m φ)
    (hdates : ∀ h ∈ D, ∀ p ∈ K, ∀ j, (p + a.offset j).1 ∈ ScalarModel.interior h i)
    (hphase : ∀ j, ContinuousOn (fun q =>
      coordinates 2 (Canonical.segment e (d q) i (centre q + a.offset j).1)) S)
    (hdet : ∀ q ∈ S, (finiteReadingJet e b φ (centre q) a
      (readingCoordinates e b (d q) i (centre q) a)).1.1.det ≠ 0) :
    ∃ (select : Four → Reading → PolynomialRead a) (menu : List (PolynomialRead a)),
      (∀ p r, select p r ∈ menu) ∧
        ∀ p ∈ K, ∀ r, Canonical.Interpolates e b D i p φ r (select p r) := by
  let F (q : P) : Four × SampleSpace a := (centre q, readingCoordinates e b (d q) i (centre q) a)
  have hX (q : P) (hq : q ∈ S) (j : Fin a.count) :
      X 2 (Canonical.segment e (d q) i (centre q + a.offset j).1) := by
    obtain ⟨hp,hd⟩ := hparam q hq
    obtain ⟨_, _, _, hsub, hs, _, _⟩ := regularWaitSolved e (goodFamily_regular e hD hd) (hK.2 _ hd).1
    exact (hs.2 _ (hsub (uIoo_subset_uIcc_self (hdates _ hd _ hp j)))).1.1
  have hF : ContinuousOn F S := hc.prodMk (continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun k =>
    ell_coordinate_continuousOn c hb k.val (fun q hq => hX q hq j) (hphase j))
  obtain ⟨Q,hQ,hbranch,hcar⟩ := goodFamily_reading_sample_carrier hD hK hb a hdates
  let V := regularReadingChart e b φ a
  have hSV : F '' S ⊆ V := by
    rintro _ ⟨q,hq,rfl⟩
    have hcq := hparam q hq
    exact ⟨⟨mem_univ _, fun j => (hbranch _ (interior_subset (hcar _ hcq.2 _ hcq.1)) j).ball.2⟩,
      hdet q hq⟩
  have hSQ : F '' S ⊆ K ×ˢ _root_.interior Q := by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨(hparam q hq).1, hcar _ (hparam q hq).2 _ (hparam q hq).1⟩
  exact finiteRead_interpolates_local_menu e b φ a i hK.1 hQ (hS.image_of_continuousOn hF)
    hSQ (regularReadingChart_open e B hr hlift hb) hSV (by
      intro p hp h hh
      obtain ⟨q,hq,he₁,he₂⟩ := hreached p hp h hh
      exact ⟨q,hq,by simp only [F, he₁, he₂]; rfl⟩)
    (fun z hz j => readingChart_onBranch e hb hz.1.2 j)
    (fun p _ r m => regularReadingChart_finiteRead_smooth e B hr hlift hb hφ p m r)
    (fun r => (regularReadingChart_finiteRead_continuous e B hr hlift hb hφ r).mono inter_subset_left)

set_option maxHeartbeats 2400000 in
/-- Compact observations of the actual waits supply all finite
interpolation menus and the full classical rank–quadrature–radius limit. -/
private theorem classicalReadingMenu
    (B : StationaryEnergy c) (hr : e.radius ≤ B.radius) (hlift : e.lift = B.lift)
    (hb : XBasis b) (hD : Canonical.GoodFamily e D) (hK : Inside D i K)
    {T : Type*} [PseudoMetricSpace T] {S : Set T} (hS : IsCompact S)
    (centre : T → Four) (hc : ContinuousOn centre S) (d : T → History)
    (hreach : ∀ p ∈ K, ∀ h ∈ D, ∃ q ∈ S, centre q = p ∧ d q = h)
    (hq : ∀ q ∈ S, centre q ∈ K ∧ d q ∈ D)
    {R : ℝ} (hR : 0 < R)
    (hinsideR : ∀ q ∈ S ×ˢ Metric.closedBall (0 : Four) R,
      (centre q.1 + q.2).1 ∈ ScalarModel.interior (d q.1) i)
    (hphase : ContinuousOn (fun q : T × Four =>
      coordinates 2 (Canonical.segment e (d q.1) i (centre q.1 + q.2).1))
      (S ×ˢ Metric.closedBall (0 : Four) R))
    (hmetric : ∀ (a b : Index) (ls : List Index), ls.length ≤ 2 → ContinuousOn
      (fun q : T × Four => jet4 (fun p => Canonical.waitMetric e (d q.1) i p a b)
        ls (centre q.1 + q.2)) (S ×ˢ Metric.closedBall (0 : Four) R))
    (hscalarValue : ContinuousOn (fun q : T × Four =>
      Canonical.waitScalar e (d q.1) i (centre q.1 + q.2)) (S ×ˢ Metric.closedBall (0 : Four) R))
    (hscalar : ∀ j, ContinuousOn (fun q : T × Four =>
      d4 (Canonical.waitScalar e (d q.1) i) j (centre q.1 + q.2))
      (S ×ˢ Metric.closedBall (0 : Four) R)) :
    ∃ φ : ℝ → Function4, (∀ ρ > 0, Mollifier ρ (φ ρ)) ∧
    ∃ (A : ℝ → ∀ n, Sampling n) (P : ∀ ρ n, Four → Reading → PolynomialRead (A ρ n)),
      (∀ ρ > 0, Quadrature ρ (A ρ)) ∧
      ∀ η > (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
        (∃ M : Set (PolynomialRead (A ρ n)), M.Finite ∧ ∀ p ∈ K, ∀ r, P ρ n p r ∈ M) ∧
        (∀ d ∈ D, ∀ p ∈ K, ∀ j, (p + (A ρ n).offset j).1 ∈ interior d i) ∧
        (∀ p ∈ K, ∀ r, Canonical.Interpolates e b D i p (φ ρ) r (P ρ n p r)) ∧
        ∀ d ∈ D, ∀ p ∈ K, ∀ r,
          |Canonical.finiteRead e b (φ ρ) p (A ρ n) (readingCoordinates e b d i p (A ρ n)) r -
            r.value (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) p| ≤ η := by
  classical
  have hφ' (ρ : ℝ) : ∃ φ : Function4, 0 < ρ → Mollifier ρ φ := by
    by_cases hρ : 0 < ρ
    · obtain ⟨φ,hφ⟩ := mollifier_exists ρ hρ
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨0,fun h => (hρ h).elim⟩
  choose φ hφ using hφ'
  have hA' (ρ : ℝ) : ∃ A : ∀ n, Sampling n, 0 < ρ → Quadrature ρ A := by
    by_cases hρ : 0 < ρ
    · obtain ⟨A,hA⟩ := quadrature_exists ρ hρ
      exact ⟨A,fun _ => hA⟩
    · exact ⟨fun n => ⟨0,Fin.elim0,Fin.elim0,n,le_rfl,fun j => Fin.elim0 j⟩,
        fun h => (hρ h).elim⟩
  choose A hA using hA'
  let Good (ρ : ℝ) (n : ℕ) (P : Four → Reading → PolynomialRead (A ρ n))
    (M : List (PolynomialRead (A ρ n))) : Prop :=
    (∀ p r, P p r ∈ M) ∧
    ∀ p ∈ K, ∀ r, Canonical.Interpolates e b D i p (φ ρ) r (P p r)
  have hex (ρ : ℝ) (n : ℕ) :
      ∃ P M, (∀ p r, P p r ∈ M) ∧ ((∃ P' M', Good ρ n P' M') → Good ρ n P M) := by
    by_cases h : ∃ P' M', Good ρ n P' M'
    · obtain ⟨P,M,hPM⟩ := h
      exact ⟨P,M,hPM.1,fun _ => hPM⟩
    · exact ⟨fun _ _ => [], [[]], by simp, fun h' => (h h').elim⟩
  choose P M hmem hGood using hex
  refine ⟨φ,hφ,A,P,hA,?_⟩
  let g (q : T) : Metric4 := Canonical.waitMetric e (d q) i
  let f (q : T) : Function4 := Canonical.waitScalar e (d q) i
  let y (q : T × Four) : Amp := Canonical.segment e (d q.1) i (centre q.1 + q.2).1
  have hg (q : T) (hq' : q ∈ S) (a b : Index) :
      ContDiffOn ℝ 2 (fun z => g q z a b) (Metric.ball (centre q) R) :=
    wait_readMetric_contDiff e (goodFamily_regular e hD (hq q hq').2) (hK.2 _ (hq q hq').2).1
      (fun z hz => by
        have hz' : z - centre q ∈ Metric.closedBall (0 : Four) R := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact diff_from_ball hz
        have ht := hinsideR (q, z - centre q) ⟨hq',hz'⟩
        have he : centre q + (z - centre q) = z := by abel
        rwa [he] at ht) a b
  have hgAt (q : T) (hq' : q ∈ S) (a b : Index) :
      ContDiffAt ℝ 2 (fun z => g q z a b) (centre q) :=
    (hg q hq' a b).contDiffAt (Metric.ball_mem_nhds _ hR)
  have hdet (q : T) (hq' : q ∈ S) : (g q (centre q)).det ≠ 0 :=
    wait_readMetric_det_ne_zero e (goodFamily_regular e hD (hq q hq').2) (hK.2 _ (hq q hq').2).1
      ((hK.2 _ (hq q hq').2).2 (mem_image_of_mem Prod.fst (hq q hq').1))
  have hfJet (ls : List Index) (hls : ls.length ≤ 1) : ContinuousOn
      (fun q : T × Four => jet4 (f q.1) ls (centre q.1 + q.2))
      (S ×ˢ Metric.closedBall (0 : Four) R) := by
    rcases ls with _ | ⟨j, _ | ⟨k,ls⟩⟩
    · exact hscalarValue
    · exact hscalar j
    · simp at hls
  let J := exactReadingJet centre g f
  let Jρ (ρ : ℝ) := spacetimeMollifiedReadingJet ρ (φ ρ) centre g f
  have hlim : ContinuousOn J S ∧ TendstoUniformlyOn Jρ J (𝓝[>] 0) S :=
    spacetimeMollifiedReadingJet_uniform hS hR (fun q => (centre q)) g f hg hmetric hfJet φ hφ
  obtain ⟨δ,hδ,hdlim⟩ := readingJet_eventually_det_bound hS hlim.1 hlim.2 hdet
  have hφR : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 R := Ioo_mem_nhdsGT hR
  intro η hη
  filter_upwards [hφR, hdlim, readingJetValue_uniformOn hS hlim.1 hlim.2 hdet (half_pos hη)]
    with ρ hρ hJρ htarget
  have hsub : S ×ˢ Metric.closedBall (0 : Four) ρ ⊆ S ×ˢ Metric.closedBall (0 : Four) R :=
    fun q hq => ⟨hq.1, Metric.closedBall_subset_closedBall hρ.2.le hq.2⟩
  have hinside (q : T × Four) (hq' : q ∈ S ×ˢ Metric.closedBall (0 : Four) ρ) :
      (centre q.1 + q.2).1 ∈ interior (d q.1) i := hinsideR q (hsub hq')
  have hy (q : T × Four) (hq' : q ∈ S ×ˢ Metric.closedBall (0 : Four) ρ) :
      SmoothEnergy (y q) ∧ inBall e.radius (y q) := by
    have hd := (hq q.1 hq'.1).2
    obtain ⟨_, _, _, hsub, hs, _, _⟩ := regularWaitSolved e (goodFamily_regular e hD hd) (hK.2 _ hd).1
    have hz := hs.2 _ (hsub (uIoo_subset_uIcc_self (hinside q hq')))
    exact ⟨hz.2.1,hz.1⟩
  have hgradient (q : T × Four) (hq' : q ∈ S ×ˢ Metric.closedBall (0 : Four) ρ) :
      readingNodeGradient e centre y q = fun j => d4 (f q.1) j (centre q.1 + q.2) :=
    (wait_scalarGradient e (goodFamily_regular e hD (hq q.1 hq'.1).2)
      (hK.2 _ (hq q.1 hq'.1).2).1 (hinside q hq')).symm
  let Jn (n : ℕ) (q : T) := finiteReadingJet e b (φ ρ) (centre q) (A ρ n)
    (readingCoordinates e b (d q) i (centre q) (A ρ n))
  have hquad : ContinuousOn (Jρ ρ) S ∧ TendstoUniformlyOn Jn (Jρ ρ) atTop S := by
    have hquad' := finiteReadingJet_rank_quadrature e centre y B hr
      (fun v _ _ => congrFun hlift v) hb hS (hA ρ hρ.1) (hφ ρ hρ.1) hc hy
      (hphase.mono hsub)
    have hEq : EqOn (mollifiedReadingJet ρ (φ ρ) (readingNodeMetric e centre y)
        (readingNodeScalar centre y) (readingNodeGradient e centre y))
      (Jρ ρ) S := by
      intro q hq'
      refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
      exact setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
        (fun z hz => congrArg (fun v : Form4 => φ ρ (-z) * v j) (hgradient (q,z) ⟨hq',hz⟩))
    exact ⟨hquad'.1.congr fun q hq' => (hEq hq').symm,
      hquad'.2.congr_right hEq⟩
  have hdetρ (q : T) (hq' : q ∈ S) : (Jρ ρ q).1.1.det ≠ 0 :=
    abs_pos.mp (hδ.trans_le (hJρ q hq'))
  obtain ⟨κ,hκ,hdetn⟩ := readingJet_eventually_det_bound hS hquad.1 hquad.2 hdetρ
  have hread := readingJet_uniform_readout hS hquad.1 hquad.2 hdetρ
    (R := fun n q r => Canonical.finiteRead e b (φ ρ) (centre q) (A ρ n)
      (readingCoordinates e b (d q) i (centre q) (A ρ n)) r)
    (Eventually.of_forall fun n q _ hdet r => finiteRead_eq_finiteReadingJet e (hφ ρ hρ.1).2.1
      (centre q) (readingCoordinates e b (d q) i (centre q) (A ρ n)) hdet r) (half_pos hη)
  filter_upwards [hdetn,hread] with n hdetn hread
  have hnode (h : History) (hh : h ∈ D) (p : Four) (hp : p ∈ K) (j : Fin (A ρ n).count) :
      (p + (A ρ n).offset j).1 ∈ ScalarModel.interior h i := by
    obtain ⟨q,hq,he₁,he₂⟩ := hreach p hp h hh
    have hj : (A ρ n).offset j ∈ Metric.closedBall 0 ρ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using (hA ρ hρ.1).1 n j
    simpa only [he₁, he₂] using hinside (q,(A ρ n).offset j) ⟨hq,hj⟩
  have hphaseJ (j : Fin (A ρ n).count) : ContinuousOn (fun q =>
      coordinates 2 (Canonical.segment e (d q) i (centre q + (A ρ n).offset j).1)) S := by
    let f : T → T × Four := fun q => (q, (A ρ n).offset j)
    have hf : Continuous f := continuous_id.prodMk continuous_const
    have hmap : MapsTo f S (S ×ˢ Metric.closedBall (0 : Four) ρ) := fun q hq' =>
      ⟨hq', by simpa only [Metric.mem_closedBall, dist_zero_right] using (hA ρ hρ.1).1 n j⟩
    exact (hphase.mono hsub).comp (f := f) hf.continuousOn hmap
  have hdetN (q : T) (hq' : q ∈ S) : (Jn n q).1.1.det ≠ 0 :=
    abs_pos.mp (hκ.trans_le (hdetn q hq'))
  have hm := sampled_wait_menu e hS centre hc d hreach hq B hr
    (fun v _ _ => congrFun hlift v) hb hD hK (a := A ρ n) (φ := φ ρ)
    (hφ ρ hρ.1).2.1 hnode hphaseJ hdetN
  have hmenu : ∃ P' M', Good ρ n P' M' := hm
  refine ⟨⟨↑(M ρ n).toFinset, (M ρ n).toFinset.finite_toSet,
    fun p _ r => List.mem_toFinset.mpr (hmem ρ n p r)⟩, hnode, (hGood ρ n hmenu).2, ?_⟩
  intro h hh p hp r
  obtain ⟨q,hq,he₁,he₂⟩ := hreach p hp h hh
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (Canonical.finiteRead e b (φ ρ) (centre q) (A ρ n) (readingCoordinates e b (d q) i (centre q) (A ρ n)) r)
    (readingJetValue (Jρ ρ q) r) (readingJetValue (J q) r)
  have hver := readingJetValue_eq_value (hgAt q hq) (hdet q hq) (f q) r
  have hlast : ‖Canonical.finiteRead e b (φ ρ) (centre q) (A ρ n) (readingCoordinates e b (d q) i (centre q) (A ρ n)) r -
      readingJetValue (J q) r‖ ≤ η := ht.trans (by linarith [hread q hq r, htarget q hq r])
  simpa only [J, exactReadingJet, Real.norm_eq_abs, g, f, he₁, he₂] using
    (show ‖Canonical.finiteRead e b (φ ρ) (centre q) (A ρ n) (readingCoordinates e b (d q) i (centre q) (A ρ n)) r -
      r.value (g q) (f q) (centre q)‖ ≤ η from by rw [← hver]; exact hlast)

local instance : Filter.IsCountablyGenerated (𝓤 Test) :=
  IsUniformAddGroup.uniformity_countably_generated
local instance : Filter.IsCountablyGenerated (𝓤 TT) := by
  rw [uniformity_subtype]
  infer_instance
local instance : Filter.IsCountablyGenerated (𝓤 Slice) := by
  rw [uniformity_prod_eq_comap_prod]
  infer_instance
local instance : Filter.IsCountablyGenerated (𝓤 Label) := by
  rw [uniformity_prod_eq_comap_prod]
  infer_instance
local instance : Filter.IsCountablyGenerated (𝓤 (Label × ℝ)) := by
  rw [uniformity_prod_eq_comap_prod]
  infer_instance

/-- Compact observations of actual waits give the full classical reading limit. -/
theorem classicalReadingMenu_of_observation
    (B : StationaryEnergy c) (hr : e.radius ≤ B.radius) (hlift : e.lift = B.lift)
    (hb : XBasis b) (hD : Canonical.GoodFamily e D) (hK : Inside D i K)
    (O : WaitParam.CommonObservation e D i K) :
    ∃ φ : ℝ → Function4, (∀ ρ > 0, Mollifier ρ (φ ρ)) ∧
    ∃ (A : ℝ → ∀ n, Sampling n) (P : ∀ ρ n, Four → Reading → PolynomialRead (A ρ n)),
      (∀ ρ > 0, Quadrature ρ (A ρ)) ∧
      ∀ η > (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
        (∃ M : Set (PolynomialRead (A ρ n)), M.Finite ∧ ∀ p ∈ K, ∀ r, P ρ n p r ∈ M) ∧
        (∀ d ∈ D, ∀ p ∈ K, ∀ j, (p + (A ρ n).offset j).1 ∈ interior d i) ∧
        (∀ p ∈ K, ∀ r, Canonical.Interpolates e b D i p (φ ρ) r (P ρ n p r)) ∧
        ∀ d ∈ D, ∀ p ∈ K, ∀ r,
          |Canonical.finiteRead e b (φ ρ) p (A ρ n) (readingCoordinates e b d i p (A ρ n)) r -
            r.value (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) p| ≤ η := by
  let _ : PseudoMetricSpace (HistoryParameters O.n) := UniformSpace.pseudoMetricSpace _
  refine classicalReadingMenu e B hr hlift hb hD hK (O.compact.prod hK.1) Prod.snd
    continuousOn_snd (fun q => List.ofFn q.1) ?_ ?_ O.positive O.inside O.phase O.metric
    O.scalarValue O.scalar
  · intro p hp h hh
    rw [O.histories] at hh
    obtain ⟨a,ha,rfl⟩ := hh
    exact ⟨(a,p),⟨ha,hp⟩,rfl,rfl⟩
  · intro q hq
    refine ⟨hq.2, ?_⟩
    exact (Set.ext_iff.mp O.histories _).mpr (mem_image_of_mem List.ofFn hq.1)

/-- The canonical reading law on a matched Hamiltonian background follows
from the individual marked quantum rms bounds. -/
theorem reconstruction_of_matched_hamiltonian (w : Field x) (H : HamiltonianBranch c)
    (hr : e.radius ≤ H.radius) (hg : e.grad = H.gradient.grad) (hl : e.lift = H.base.lift)
    (hm : ∀ D, Canonical.GoodFamily e D → ∀ f, Probe c f → ∀ δ > 0,
      ∀ᶠ L in atTop, ∀ d ∈ D, MarkedFieldRms w e L δ d f) (b : ℕ → Amp) :
    Canonical.Reconstruction w e b := by
  apply reconstruction_of_sampled w e b hm
  intro D hD i K hK hb
  obtain ⟨O⟩ := WaitParam.commonObservation H.gradient (hr.trans H.subset) hg hl
    (OrbitStability.ofHamiltonian e H hr hg) hD hK
  exact classicalReadingMenu_of_observation e H.base (hr.trans (H.subset.trans H.gradient.subset))
    hl hb hD hK O

end QG.Scalar.Fields
