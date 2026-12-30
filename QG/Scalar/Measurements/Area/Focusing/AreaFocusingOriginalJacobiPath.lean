import QG.Scalar.Measurements.Area.Focusing.AreaFocusingJacobiMatrices

/-! Projected angular Jacobi matrices on one original, buffered affine ray. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open QG.Geometry (MatVariation)
open scoped ContDiff Topology Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private metricPair_comm from QG.Scalar.Geometry.Spacetime.NormalGaussVariation
open private tidalVector from QG.Scalar.Measurements.Area.Focusing.AreaFocusingScreenProjection
open private jacobiFrame_gram jacobiTidalFrame_zero_col from QG.Scalar.Measurements.Area.Focusing.AreaFocusingJacobiMatrices
open private tangent_axis_inner tangent_axis_orthogonal from QG.Scalar.Measurements.Area.VacuumArea
open private project_mul_self from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

/-- The same original affine segment, with the identity padded on the
normal direction of its projected angular Jacobi matrix. -/
structure OriginalJacobiPath (g : Metric4) (U W : Rays) (n : Space3) (I : Set ℝ) where
  M : ℝ → Mat3
  V : ℝ → Mat3
  T : ℝ → Mat3
  first : ∀ t ∈ I, MatVariation (fun s => M (t+s)) (V t)
  second : ∀ t ∈ I, MatVariation (fun s => V (t+s)) (T t * M t)
  gram : ∀ t ∈ I, (M t)ᵀ * M t = screenMetric g U t n + (1-Project n)
  twist : ∀ t ∈ I, (V t)ᵀ * M t = (M t)ᵀ * V t
  trace : ∀ t ∈ I, (T t).trace = -metricPair (ricci g (U n t)) (W n t) (W n t)
  tangent : ∀ t, Project n * (M t - (1-Project n)) = M t - (1-Project n)
  launch : M 0 = 1-Project n ∧ V 0 = Project n

private theorem variation_shift {f : ℝ → ℝ} {v t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => f (t+s)) v 0 := by
  have h' : HasDerivAt f v (t+0) := by rwa [add_zero]
  have ht : HasDerivAt (fun s => t+s) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add t
  simpa only [Function.comp_def,one_smul] using
    HasDerivAt.scomp (h := fun s : ℝ => t+s) 0 h' ht

set_option maxHeartbeats 1800000 in
/-- Construct the padded Jacobi matrix and its two derivatives using the
angular variations and parallel columns of the original geodesic family. -/
def originalJacobiPath {g : Metric4} {U W : Rays} {N : Set Space3} {O : Set Four}
    {l u : ℝ} (hN : IsOpen N) (hO : IsOpen O) (h0 : (0 : ℝ) ∈ Ioo l u)
    (hSym : ∀ p ∈ O, (g p).IsSymm) (hInv : ∀ p ∈ O, IsUnit (g p).det)
    (hG : ContDiffOn ℝ 2 g O)
    (hU : ContDiffOn ℝ 2 (fun p : Space3 × ℝ => U p.1 p.2) (N ×ˢ Ioo l u))
    (hW : ContDiffOn ℝ 2 (fun p : Space3 × ℝ => W p.1 p.2) (N ×ˢ Ioo l u))
    (hRay : ∀ n ∈ N, ∀ t ∈ Ioo l u, U n t ∈ O ∧
      HasDerivAt (U n) (W n t) t ∧
      HasDerivAt (W n) (-connectionAlong g (U n t) (W n t) (W n t)) t)
    {tip : Four} {E : Four →L[ℝ] Four}
    (hLaunch : ∀ n ∈ N, U n 0 = tip ∧ W n 0 = E (-1,n))
    (hE : ∀ v w, metricPair (g tip) (E v) (E w) = minkowski v w)
    {n : Space3} (hnN : n ∈ N) (hn : ‖n‖ = 1)
    {S : ℝ → Space3 →L[ℝ] Four}
    (hS0 : ∀ v : Space3, S 0 v = E (0,v))
    (hS : ∀ t ∈ Ioo l u, ∀ v : Space3, HasDerivAt (fun r => S r v)
      (-connectionAlong g (U n t) (W n t) (S t v)) t) :
    OriginalJacobiPath g U W n (Ioo l u) := by
  let I := Ioo l u
  let P := Project n
  let p := U n
  let K := W n
  let A (t : ℝ) := affineTidalMatrix g (p t) (K t)
  let F (t : ℝ) := jacobiFrame (K t) (fun i => S t (axis i))
  let G (t : ℝ) := g (p t)
  let e (i : Axis) := axis i - n i • n
  let j (t : ℝ) (i : Axis) := fderiv ℝ (fun m => U m t) n (e i)
  let b (t : ℝ) (i : Axis) := fderiv ℝ (fun m => W m t) n (e i) +
    connectionAlong g (p t) (j t i) (K t)
  let Y (t : ℝ) := jacobiColumns (j t)
  let Z (t : ℝ) := jacobiColumns (b t)
  let M (t : ℝ) := jacobiProjectedColumns P (F t) (G t) (Y t) + (1-P)
  let V (t : ℝ) := jacobiProjectedColumns P (F t) (G t) (Z t)
  let T (t : ℝ) := jacobiProjectedTidal P (F t) (G t) (A t)
  have hMetric (x : Four) (hx : x ∈ O) (i j : Index) :
      ContDiffAt ℝ 2 (fun q => g q i j) x :=
    QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mp (hG.contDiffAt (hO.mem_nhds hx)) i j
  have hMetDiff (x : Four) (hx : x ∈ O) (i j : Index) :
      DifferentiableAt ℝ (fun q => g q i j) x := (hMetric x hx i j).differentiableAt (by decide)
  have hΓ (x : Four) (hx : x ∈ O) (a i j : Index) :
      DifferentiableAt ℝ (fun q => connection g q a i j) x :=
    ((connection_contDiffOn hO (n := 1) (fun i j x hx => (hMetric x hx i j).contDiffWithinAt)
      (fun x hx => isUnit_iff_ne_zero.mp (hInv x hx)) a i j).contDiffAt
      (hO.mem_nhds hx)).differentiableAt (by decide)
  have hR (m : Space3) (hm : m ∈ N) (t : ℝ) (ht : t ∈ I) := (hRay m hm t ht).2
  have hInner (t : ℝ) (ht : t ∈ I) :=
    affineParallel_screen_gram hO hSym h0 (fun t ht => (hRay n hnN t ht).1)
      (fun t ht => hInv _ (hRay n hnN t ht).1)
      (fun t ht => hMetDiff _ (hRay n hnN t ht).1)
      (fun t ht => (hR n hnN t ht).1) (fun t ht => (hR n hnN t ht).2)
      (fun t ht v => hS t ht v) hn (hLaunch n hnN).2 hS0
      (by rw [(hLaunch n hnN).1]; exact hE) t ht
  have hFrame (t : ℝ) (ht : t ∈ I) :
      ((F t)ᵀ * G t * F t) 0 0 = 0 ∧
      (∀ i : Axis, ((F t)ᵀ * G t * F t) 0 i.succ = n i) ∧
      (∀ i : Axis, ((F t)ᵀ * G t * F t) i.succ 0 = n i) ∧
      ∀ i j : Axis, ((F t)ᵀ * G t * F t) i.succ j.succ = (1 : Mat3) i j := by
    obtain ⟨hk,hks,hs⟩ := hInner t ht
    exact jacobiFrame_gram (hSym _ (hRay n hnN t ht).1) _ _ hk
      (fun _ i he => he.symm ▸ hks (axis i)) (fun i j => hs (axis i) (axis j))
  have hGaus (t : ℝ) (ht : t ∈ I) (m : Space3) (hm : m ∈ N) (v : Space3) :=
    signedRay_angularGauss hO hSym hInv hMetDiff hN h0 hU hW hRay hLaunch hE hm ht v
  have hY0 (t : ℝ) (ht : t ∈ I) (i : Axis) : ((F t)ᵀ * G t * Y t) 0 i = 0 := by
    change ((jacobiColumns (Fin.cases (K t) fun i => S t (axis i)))ᵀ * G t * jacobiColumns (j t)) 0 i = _
    rw [jacobiColumns_pair]
    simp only [Fin.cases_zero,j,G,p,K]
    rw [hGaus t ht n hnN (e i), tangent_axis_orthogonal n hn i, mul_zero]
  have hColumn (t : ℝ) (ht : t ∈ I) {S' : ℝ → Four}
      (hS' : HasDerivAt S' (-connectionAlong g (p t) (K t) (S' t)) t) (i : Axis) :=
    signedRay_screenJacobi hN hO hSym hU hW hR hnN ht (hRay n hnN t ht).1
      (hInv _ (hRay n hnN t ht).1) (hMetDiff _ (hRay n hnN t ht).1)
      (hΓ _ (hRay n hnN t ht).1) hS' (e i)
  have hZ0 (t : ℝ) (ht : t ∈ I) (i : Axis) : ((F t)ᵀ * G t * Z t) 0 i = 0 := by
    change ((jacobiColumns (Fin.cases (K t) fun i => S t (axis i)))ᵀ * G t * jacobiColumns (b t)) 0 i = _
    rw [jacobiColumns_pair,Fin.cases_zero]
    have hd := (hColumn t ht (hR n hnN t ht).2 i).1
    have he : (fun r => metricPair (g (U n r)) (K r)
        (fderiv ℝ (fun m => U m r) n (e i))) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      rw [show K s = W n s from rfl,hGaus s hs n hnN (e i),tangent_axis_orthogonal n hn i,mul_zero]
    exact (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const t 0)
  let raw (X : ℝ → Matrix Index Axis ℝ) (t : ℝ) : Mat3 :=
    Matrix.of (fun i j : Axis => ((F t)ᵀ * G t * X t) i.succ j)
  have hRaw (t : ℝ) (ht : t ∈ I) :
      MatVariation (fun s => raw Y (t+s)) (raw Z t) ∧
      MatVariation (fun s => raw Z (t+s)) (raw (fun s => A s * Y s) t) := by
    constructor
    · intro i k
      have hd := (hColumn t ht (hS t ht (axis i)) k).1
      simpa only [raw,Y,Z,F,jacobiFrame,Matrix.of_apply,jacobiColumns_pair,
        Fin.cases_succ,G,p,K,b,j] using variation_shift hd
    · intro i k
      have hd := (hColumn t ht (hS t ht (axis i)) k).2
      simpa only [raw,Y,A,jacobiColumns_tidal,Z,F,jacobiFrame,Matrix.of_apply,jacobiColumns_pair,
        Fin.cases_succ,G,p,K,b,j] using variation_shift hd
  have hProj (X : ℝ → Matrix Index Axis ℝ) (t : ℝ) :
      jacobiProjectedColumns P (F t) (G t) (X t) = P * raw X t := rfl
  have hPt : P * P = P := project_mul_self n hn
  refine ⟨M,V,T,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht i k
    have hd := ((MatVariation.const P).mul (hRaw t ht).1) i k
    simpa only [M,V,hProj,zero_mul,Matrix.zero_apply,zero_add,Matrix.add_apply] using hd.add_const ((1-P) i k)
  · intro t ht i k
    obtain ⟨h00,h0s,hs0,hss⟩ := hFrame t ht
    have hFac := affineNullFrame_projected_action hn h00 h0s hs0 hss (Y t) (hY0 t ht)
      (jacobiTidalFrame_zero_col g (p t) (K t) (fun i => S t (axis i)))
    have he : P * raw (fun s => A s * Y s) t = T t * M t := by
      simpa only [raw,V,T,M,jacobiProjectedTidal,hProj,← Matrix.mul_assoc] using hFac
    have hd := ((MatVariation.const P).mul (hRaw t ht).2) i k
    simpa only [V,hProj,zero_mul,zero_add,he] using hd
  · intro t ht
    obtain ⟨h00,h0s,hs0,hss⟩ := hFrame t ht
    have hGram := affineNullFrame_padded_gram hn (hSym _ (hRay n hnN t ht).1)
      h00 h0s hs0 hss (Y t) (hY0 t ht)
    have hSame : (Y t)ᵀ * G t * Y t = screenMetric g U t n := by
      ext i j'
      simp only [Y,jacobiColumns_pair,screenMetric,Matrix.of_apply,G,p,j,e]
    change _ = ((Y t)ᵀ * G t * Y t) + (1-P) at hGram
    rw [hSame] at hGram
    exact hGram
  · intro t ht
    obtain ⟨h00,h0s,hs0,hss⟩ := hFrame t ht
    have hCross : (M t)ᵀ * V t = (Y t)ᵀ * G t * Z t :=
      jacobiProjected_mixedGram hn (hSym _ (hRay n hnN t ht).1)
        h00 h0s hs0 hss (hY0 t ht) (hZ0 t ht)
    have hCrossSym : ((Y t)ᵀ * G t * Z t).IsSymm := by
      have hUt : ContDiffOn ℝ 2 (fun m => U m t) N :=
        hU.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hm => ⟨hm,ht⟩)
      have hWt : DifferentiableOn ℝ (fun m => W m t) N :=
        (hW.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun _ hm => ⟨hm,ht⟩)).differentiableOn (by decide)
      have hTw := signedRay_angularTwist_zero hO hSym hInv hMetDiff hN hUt hWt hnN
        (hRay n hnN t ht).1 (fun m hm v => hGaus t ht m hm v)
      ext i k
      simp only [Matrix.transpose_apply,Y,Z,jacobiColumns_pair,G,p]
      rw [metricPair_comm (hSym _ (hRay n hnN t ht).1) (j t k) (b t i),
        metricPair_comm (hSym _ (hRay n hnN t ht).1) (j t i) (b t k)]
      exact hTw (e i) (e k)
    have h := congrArg Matrix.transpose hCross
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,hCrossSym.eq] at h
    exact h.trans hCross.symm
  · intro t ht
    obtain ⟨hk,hks,hs⟩ := hInner t ht
    exact jacobiProjectedTidal_trace hO hSym hInv (hRay n hnN t ht).1
      (hG.contDiffAt (hO.mem_nhds (hRay n hnN t ht).1)) (K t) (fun i => S t (axis i))
      hn hk (fun i => hks (axis i)) (fun i j => hs (axis i) (axis j))
  · intro t
    change P * (M t - (1-P)) = M t - (1-P)
    simp only [M,hProj,add_sub_cancel_right,← Matrix.mul_assoc,hPt]
  · have hU0 : (fun m => U m 0) =ᶠ[𝓝 n] fun _ => tip :=
      Filter.Eventually.mono (hN.mem_nhds hnN) (fun m hm => (hLaunch m hm).1)
    have hW0 : (fun m => W m 0) =ᶠ[𝓝 n] fun m => E (-1,m) :=
      Filter.Eventually.mono (hN.mem_nhds hnN) (fun m hm => (hLaunch m hm).2)
    have hJ0 (i : Axis) : j 0 i = 0 := by
      change fderiv ℝ (fun m => U m 0) n (e i) = 0
      rw [hU0.fderiv_eq (𝕜 := ℝ),fderiv_const_apply]
      rfl
    have hB (i : Axis) : b 0 i = E (0,e i) := by
      simp only [b,hJ0,hW0.fderiv_eq (𝕜 := ℝ)]
      have hLin : HasFDerivAt (fun m : Space3 => E (-1,m))
          (E.comp (ContinuousLinearMap.inr ℝ ℝ Space3)) n :=
        E.hasFDerivAt.comp n ((hasFDerivAt_const (-1 : ℝ) n).prodMk (hasFDerivAt_id n))
      rw [hLin.fderiv]
      have hConn : connectionAlong g (p 0) 0 (K 0) = 0 := by
        have hEntry (i : Index) : at4 (connectionAlong g (p 0) 0 (K 0)) i = 0 := by
          rw [connectionAlong_entries]
          simp [← QG.Scalar.Geometry.Gauge.coordinate_apply]
        rw [← QG.Scalar.Geometry.Gauge.unit_expansion (connectionAlong g (p 0) 0 (K 0))]
        simp only [hEntry,zero_smul,Finset.sum_const_zero]
      simp [hConn]
    have hRawY : raw Y 0 = 0 := by
      ext i k
      simp only [raw,F,jacobiFrame,G,Matrix.of_apply,Y,jacobiColumns_pair,Fin.cases_succ,hJ0,
        Matrix.zero_apply]
      simp [metricPair,← QG.Scalar.Geometry.Gauge.coordinate_apply]
    have hRawZ : raw Z 0 = P := by
      ext i k
      simp only [raw,F,jacobiFrame,G,Matrix.of_apply,Z,jacobiColumns_pair,Fin.cases_succ,
        hB,hS0,p,(hLaunch n hnN).1,hE,minkowski,zero_mul,neg_zero,zero_add]
      have hnOrth := tangent_axis_orthogonal n hn k
      have hl := tangent_axis_inner n hn i k
      change ⟪axis i,e k⟫_ℝ = P i k
      rwa [show axis i = e i + n i • n by simp [e], inner_add_left,
        real_inner_smul_left,hnOrth,mul_zero,add_zero]
    change M 0 = 1-P ∧ V 0 = P
    simp [M,V,hProj,hRawY,hRawZ,hPt]

end QG.Scalar.Laboratory
