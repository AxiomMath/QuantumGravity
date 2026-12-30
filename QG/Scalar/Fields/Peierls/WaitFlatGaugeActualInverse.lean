import QG.Scalar.Fields.Peierls.WaitFlatGaugeInverse
import QG.Scalar.Geometry.Dirichlet.FieldResidual
import QG.Scalar.Geometry.Flow.EinsteinFlow
import QG.Scalar.Fields.Slices.SliceSourcedSpacetime

/-! The gauge inverse on the actual matched Einstein flow uses the
represented canonical residual and its literal elliptic slice tests. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet
open private sliceResidual_auxiliary_translate from QG.Scalar.Fields.Slices.SliceAdjointInverse
open private potentialTest from QG.Scalar.Fields.Peierls.WaitFlatGaugeInverse
open private potentialShift from QG.Scalar.Geometry.Dirichlet.AuxOrbit

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1300000

private abbrev Load := Auxiliary 2 →L[ℝ] ℝ

/-- The same analytic residual gives the strong multiplier inverse and
the derivative of the canonical weak potential tests on each slice of the
actual matched signed wait. The multiplier correction is smooth in the
strong slice norm when the prescribed load is smooth in the dual norm. -/
theorem EinsteinFlow.wait_flatGaugeInverse {c : Constants} (F : EinsteinFlow c) :
    ∃ r > 0, r ≤ F.base.radius ∧ ∀ {x : Realized c} (e : Canonical.Background x),
      e.radius ≤ r → e.flow = F.flow → e.lift = F.base.lift →
      e.small ≤ F.size → e.time ≤ F.time →
      ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
      let I := interior d i
      let y := Canonical.segment e d i
      ∀ L : ℝ → Load, ContDiffOn ℝ ∞ L I →
        ∃ u : ℝ → Potential 2, ContDiffOn ℝ ∞ u I ∧
          (∀ t, L t = 0 → u t = 0) ∧
          (ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => (L p.1).comp
            (auxShift (-p.2)).toContinuousLinearMap) (I ×ˢ univ) →
            ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => auxShift p.2 ((0,u p.1) : Auxiliary 2)) (I ×ˢ univ)) ∧
          ∀ t ∈ I, ∀ b : TestAux, b.2 = 0 →
            HasDerivAt (fun s : ℝ => weakVariation c (y t)
              (realizeAux (F.base.w (coordinates 2 (y t)) + s • ((0,u t) : Auxiliary 2)))
              (testAux (ellipticAux b))) (L t (includeAux 2 b)) 0 := by
  obtain ⟨R,hR,_,hflat,ε,hε,hrep⟩ := representedResidual c
  obtain ⟨r,hr,hrB,hInv⟩ := stationaryWait_flatGaugeInverse F.base hR
    (fun a b => residualLinearization c R hflat 0 a b)
  obtain ⟨A,hA⟩ := flatGaugeInverse_near hR
    (fun a b => residualLinearization c R hflat 0 a b)
  let G (q : Phase) : FieldInput := (q,F.base.w q)
  have hG : Tendsto G (𝓝 0) (𝓝 0) := by
    have h := (analyticAt_id.prod (F.base.graph_analytic 0
      (Metric.mem_ball_self F.base.positive))).continuousAt.tendsto
    simpa only [G,id_eq,F.base.graph_zero,Prod.mk_zero_zero] using h
  obtain ⟨κ,hκ,hNear⟩ := Metric.eventually_nhds_iff.mp (hG.eventually hA)
  obtain ⟨ρ,hρ,hRρ⟩ := Metric.eventually_nhds_iff.mp hR.eventually_analyticAt
  let s := min (min r κ) (min (ε / 2) (ρ / 2))
  have hs : 0 < s := lt_min (lt_min hr hκ) (lt_min (half_pos hε) (half_pos hρ))
  have hsr : s ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hsκ : s ≤ κ := (min_le_left _ _).trans (min_le_right _ _)
  have hsε : 2 * s ≤ ε := by
    have he : s ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hsρ : 2 * s ≤ ρ := by
    have he : s ≤ ρ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨K,hK,hquad⟩ := F.base.graph_quadratic
  let a := min s (1 / K)
  have ha : 0 < a := lt_min hs (one_div_pos.mpr hK)
  have has : a ≤ s := min_le_left _ _
  have har : a ≤ r := has.trans hsr
  refine ⟨a,ha,har.trans hrB,?_⟩
  intro x e hre hf hl hsize htime d i hd hi I y L hL
  let y₀ := Canonical.restart e d i
  obtain ⟨δ,hδ,hδsize,_,hI,_,_⟩ := e.regularOpening hd hi
  have hy₀ : SmoothEnergy y₀ := (hd ⟨i,hi⟩).1
  have hδF : δ ∈ Ioc 0 F.size := ⟨hδ.1,hδ.2.trans hsize⟩
  have hWindow : I ⊆ Ioo (-(4 * F.time / δ)) (4 * F.time / δ) := by
    have hT := (div_le_div_of_nonneg_right htime hδ.1.le).trans (F.public_time hδ.1).le
    exact hI.trans (Ioo_subset_Ioo (neg_le_neg hT) hT)
  have hy : y = F.flow y₀ := congrFun hf y₀
  have hcoords (m : ℕ) : ContDiffOn ℝ ∞ (coordinates m ∘ y) I := by
    rw [hy]
    exact (F.smooth_time hy₀ hδsize hδF m).mono hWindow
  obtain ⟨u,hu,hu0,huSol⟩ := hInv e (hre.trans har) hl hd hi (hcoords 2) L hL
  have hWithin {z : Amp} (hBall : inBall a z) :
      ‖coordinates 2 z‖ < κ ∧ AnalyticAt ℝ R (G (coordinates 2 z)) ∧
        xNorm 2 z + ‖F.base.w (coordinates 2 z)‖ < ε := by
    let q := coordinates 2 z
    let p := F.base.w q
    have hq : ‖q‖ < a := (coordinates_norm_le_xNorm hBall.1).trans_lt hBall.2
    have hqB : q ∈ Metric.ball 0 F.base.radius := by
      rw [Metric.mem_ball,dist_zero_right]
      exact hq.trans_le (har.trans hrB)
    have hKq : K * ‖q‖ ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hK).mp (hq.le.trans (min_le_right _ _))
    have hp : ‖p‖ ≤ ‖q‖ := (hquad q hqB).trans (by nlinarith [norm_nonneg q])
    have hP : (q,p) ∈ Metric.ball (0 : FieldInput) ρ := by
      rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_eq_left hp]
      exact hq.trans_le (has.trans (by linarith))
    exact ⟨hq.trans_le (has.trans hsκ),hRρ hP,
      (add_lt_add hBall.2 (hp.trans_lt hq)).trans_le (by linarith)⟩
  refine ⟨u,hu,hu0,?_,?_⟩
  · intro hLOrbit
    let W := I ×ˢ (univ : Set Space3)
    let T (p : ScalarModel.Four) := DS.translate (-p.2) (y p.1)
    let Q (p : ScalarModel.Four) := coordinates 2 (T p)
    let L' (p : ScalarModel.Four) := (L p.1).comp (auxShift (-p.2)).toContinuousLinearMap
    have hY (t : ℝ) (ht : t ∈ I) : inBall a (y t) ∧ SmoothEnergy (y t) := by
      have h := segment_branch e hd hi ht
      exact ⟨⟨h.ball.1,h.ball.2.trans_le hre⟩,h.smooth⟩
    have hT (p : ScalarModel.Four) (hp : p ∈ W) : inBall a (T p) := by
      obtain ⟨hx,hn⟩ := (hY p.1 hp.1).1
      refine ⟨X_translate hx _,?_⟩
      simpa only [T,xNorm_translate] using hn
    have hQ : ContDiffOn ℝ ∞ Q W := by
      let flip (p : ScalarModel.Four) : ScalarModel.Four := (p.1,-p.2)
      let Q₀ (p : ScalarModel.Four) := coordinates 2 (DS.translate p.2 (y p.1))
      have hFlip : ContDiff ℝ ∞ flip := contDiff_fst.prodMk contDiff_snd.neg
      have hMap : MapsTo flip W W := fun _ hp => ⟨hp.1,mem_univ _⟩
      have hQ₀ : ContDiffOn ℝ ∞ Q₀ W :=
        contDiffOn_joint_translate (I := I) (f := y) (fun t ht => (hY t ht).2) hcoords 2
      change ContDiffOn ℝ ∞ (Q₀ ∘ flip) W
      exact hQ₀.comp hFlip.contDiffOn hMap
    have hQmap : MapsTo Q W (Metric.ball 0 F.base.radius) := by
      intro p hp
      exact reading_coordinates_ball F.base
        ⟨(hT p hp).1,(hT p hp).2.trans_le (har.trans hrB)⟩
    have hW : ContDiffOn ℝ ∞ F.base.w (Metric.ball 0 F.base.radius) :=
      fun q hq => (F.base.graph_analytic q hq).contDiffAt.contDiffWithinAt
    have hGQ : ContDiffOn ℝ ∞ (G ∘ Q) W := hQ.prodMk (hW.comp hQ hQmap)
    have hNearQ (p : ScalarModel.Four) (hp : p ∈ W) := hNear
      (by simpa only [dist_zero_right] using (hWithin (hT p hp)).1 : dist (Q p) 0 < κ)
    have hAs : ContDiffOn ℝ ∞ A ((G ∘ Q) '' W) := by
      rintro _ ⟨p,hp,rfl⟩
      exact (hNearQ p hp).1.contDiffWithinAt
    have hNorm : ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => flatGaugeNormalizeLoad c (L' p)) W := by
      let F₀ : Load →L[ℝ] Potential 2 := flatGaugeNormalizeLoad c
      change ContDiffOn ℝ ∞ ((F₀ : Load → Potential 2) ∘ L') W
      exact F₀.contDiff.comp_contDiffOn (show ContDiffOn ℝ ∞ L' W from hLOrbit)
    have hV : ContDiffOn ℝ ∞ (fun p : ScalarModel.Four =>
        ((0,A (G (Q p)) (flatGaugeNormalizeLoad c (L' p))) : Auxiliary 2)) W :=
      contDiffOn_const.prodMk ((hAs.comp hGQ (fun p hp => mem_image_of_mem _ hp)).clm_apply hNorm)
    apply hV.congr
    intro p hp
    let v : Auxiliary 2 := (0,u p.1)
    let S := fderiv ℝ R (G (coordinates 2 (y p.1))) (0,v)
    let S' := S.comp (auxShift (-p.2)).toContinuousLinearMap
    have hg : F.base.w (Q p) = auxShift p.2 (F.base.w (coordinates 2 (y p.1))) :=
      F.base.graph_translate ⟨(hY p.1 hp.1).1.1,(hY p.1 hp.1).1.2.trans_le (har.trans hrB)⟩ p.2
    obtain ⟨_,ha₀,hsmall⟩ := hWithin (hY p.1 hp.1).1
    have ha₁ := (hWithin (hT p hp)).2.1
    rw [show G (coordinates 2 (T p)) = (Q p,auxShift p.2 (F.base.w (coordinates 2 (y p.1)))) from
      Prod.ext rfl hg] at ha₁
    have hCov := sliceResidual_auxiliary_translate hrep (hY p.1 hp.1).2 hsmall p.2
      (S := S) (S' := S') (fun _ => rfl) ha₀ ha₁ v rfl
    change fderiv ℝ R (Q p,auxShift p.2 (F.base.w (coordinates 2 (y p.1)))) (0,auxShift p.2 v) = S'
      at hCov
    rw [← hg] at hCov
    let w := (auxShift p.2 v).2
    have hw : auxShift p.2 v = (0,w) := Prod.ext (map_zero (potentialShift p.2)) rfl
    change fderiv ℝ R (G (Q p)) (0,auxShift p.2 v) = S' at hCov
    rw [hw] at hCov
    have hSolve (b : Potential 2) : fderiv ℝ R (G (Q p)) (0,0,w) (b,0) = L' p (b,0) := by
      rw [hCov]
      change S (auxShift (-p.2) (b,0)) = L p.1 (auxShift (-p.2) (b,0))
      simpa only [show auxShift (-p.2) (b,0) = (potentialShift (-p.2) b,0) from
        Prod.ext rfl (map_zero (potentialShift (-p.2)))] using huSol p.1 hp.1 (potentialShift (-p.2) b)
    have hSolve' := (hNearQ p hp).2.1 (L' p)
    let z := A (G (Q p)) (flatGaugeNormalizeLoad c (L' p))
    have hNormal : flatGaugeNormalizeLoad c (fderiv ℝ R (G (Q p)) (0,0,w)) =
        flatGaugeNormalizeLoad c (fderiv ℝ R (G (Q p)) (0,0,z)) := by
      have hSame : (fderiv ℝ R (G (Q p)) (0,0,w)).comp potentialTest =
          (fderiv ℝ R (G (Q p)) (0,0,z)).comp potentialTest := by
        apply ContinuousLinearMap.ext
        intro b
        exact (hSolve b.1).trans (hSolve' b.1).symm
      exact congrArg (fun F => (flatInverse c 2 F).2) hSame
    have hLeft := (hNearQ p hp).2.2
    have hWZ : w = z := (hLeft w).symm.trans ((congrArg (A (G (Q p))) hNormal).trans (hLeft z))
    exact hw.trans (Prod.ext rfl hWZ)
  · intro t ht b hb
    let q := coordinates 2 (y t)
    let p := F.base.w q
    let w : Auxiliary 2 := (0,u t)
    have hY := segment_branch e hd hi ht
    obtain ⟨_,hAnalytic,hsmall⟩ := hWithin (show inBall a (y t) from
      ⟨hY.ball.1,hY.ball.2.trans_le hre⟩)
    have hLine : HasDerivAt (fun z : ℝ => (q,p + z • w)) (0,w) 0 := by
      exact (hasDerivAt_const (0 : ℝ) q).prodMk (by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add p)
    have hDr := hAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hLine (by simp [G,q,p])
    let E := ContinuousLinearMap.apply ℝ ℝ (includeAux 2 b)
    have hEq : includeAux 2 b = ((includeAux 2 b).1, 0) := by
      rw [includeAux_apply, hb]
      simp
    have hSol : fderiv ℝ R (q,p) (0,w) (includeAux 2 b) = L t (includeAux 2 b) := by
      rw [hEq]
      exact huSol t ht (includeAux 2 b).1
    have hD := E.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hDr
    change HasDerivAt (fun z : ℝ => R (q,p + z • w) (includeAux 2 b))
      (fderiv ℝ R (q,p) (0,w) (includeAux 2 b)) 0 at hD
    rw [hSol] at hD
    apply hD.congr_of_eventuallyEq
    have hC : ContinuousAt (fun z : ℝ => xNorm 2 (y t) + ‖p + z • w‖) 0 :=
      (continuous_const.add (continuous_const.add (continuous_id.smul continuous_const)).norm).continuousAt
    filter_upwards [hC.eventually_lt continuousAt_const (by simpa only [zero_smul,add_zero] using hsmall)] with z hz
    exact (hrep (y t) (p + z • w) hY.smooth hz b).symm

end QG.Scalar.Fields
