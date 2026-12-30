import QG.Scalar.Fields.Slices.SliceChartVariation
import QG.Scalar.Fields.Peierls.WaitCanonicalBoundary
import QG.Scalar.Geometry.Dirichlet.CandidateRay

/-! Continuity of the compact canonical pairing in the strong phase coordinates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Topology

namespace QG.Scalar.Fields

open ScalarModel Canonical.BH.RegularFlow QG.Geometry
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

open private clm_field_continuous from QG.Scalar.Fields.Reconstruction.ReadingFields

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private theorem compact_integral_continuous {F : Phase × Space3 → ℝ}
    (hF : Continuous F) {K : Set Space3} (hK : IsCompact K) :
    Continuous (fun q => ∫ y in K, F (q,y)) := by
  rw [continuous_iff_continuousAt]
  intro q
  have hSlice (p : Phase) : Continuous (fun y => F (p,y)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,hM⟩ := hK.bddAbove_image (hSlice q).norm.continuousOn
  let O : Set (Phase × Space3) := {p | ‖F p‖ < M+1}
  have hO : IsOpen O := isOpen_lt hF.norm continuous_const
  have hSub : ({q} : Set Phase) ×ˢ K ⊆ O := by
    rintro ⟨p,y⟩ ⟨hp,hy⟩
    have hp' : p = q := hp
    subst p
    exact (hM (mem_image_of_mem (fun y => ‖F (q,y)‖) hy)).trans_lt (lt_add_one M)
  obtain ⟨W,V,hW,_,hq,hV,hWV⟩ := generalized_tube_lemma isCompact_singleton hK hO hSub
  apply continuousAt_of_dominated (bound := fun _ : Space3 => M+1)
  · exact Eventually.of_forall fun p => (hSlice p).aestronglyMeasurable
  · filter_upwards [hW.mem_nhds (hq rfl)] with p hp
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with y hy
    exact (show ‖F (p,y)‖ < M+1 from hWV ⟨hp,hV hy⟩).le
  · exact integrableOn_const hK.measure_ne_top
  · exact ae_of_all _ fun y => (hF.comp (continuous_id.prodMk continuous_const)).continuousAt

theorem flight_equator_continuous {c : Constants} (B : StationaryEnergy c) (u : Amp)
    (U : Space3 → QG.Geometry.Hamiltonian.Direction)
    (hg : ∀ i j, Continuous (fun y => (U y).metric i j))
    (hp : ∀ i j, Continuous (fun y => (U y).momentum i j))
    (hφ : Continuous (fun y => (U y).phi)) (hπ : Continuous (fun y => (U y).pi))
    (hK : ∃ K : Set Space3, IsCompact K ∧ ∀ y ∉ K, U y = ⟨0,0,0,0⟩) :
    ∃ A : QG.Canonical.BH.RegularFlow.Phase → ℝ, Continuous A ∧
      ∀ v : Amp, SmoothEnergy v → A (coordinates 2 v) =
        fullCanonicalForm (candidateRayVelocity c v (stationarySliceChartDirection B u v).2) U := by
  obtain ⟨K,hCompact,hOutside⟩ := hK
  let L : Phase →L[ℝ] Auxiliary 2 := fderiv ℝ B.w (coordinates 2 u)
  let Q (i : Component) : Phase →L[ℝ] (Space3 →ᵇ ℝ) :=
    scalarDerivativeBCF [] (by simp) ∘L positionInput i
  let P (i : Component) : Phase →L[ℝ] (Space3 →ᵇ ℝ) :=
    rateBCF ∘L velocityInput i
  let S (a : List Axis) (ha : a.length ≤ 1) (i : AuxiliarySlot) :
      Phase →L[ℝ] (Space3 →ᵇ ℝ) :=
    scalarDerivativeBCF a ha ∘L slot i ∘L L
  let Y (i j : Axis) (p : Phase × Space3) := S [j] (by simp) (false,some i) p.1 p.2
  let G (p : Phase × Space3) : QG.Geometry.Hamiltonian.Direction :=
    ⟨Matrix.of (fun i j => S [] (by simp) (false,none) p.1 p.2 * kr i j +
        c.kappa * Q (tt i j) p.1 p.2),
      Matrix.of (fun i j => P (tt i j) p.1 p.2 / c.kappa + (Y j i p + Y i j p -
        2/3 * kr i j * ∑ k, Y k k p)),
      Q sc p.1 p.2, P sc p.1 p.2⟩
  have hY (i j : Axis) : Continuous (Y i j) :=
    clm_field_continuous (S [j] (by simp) (false,some i))
  have hMetric (i j : Axis) : Continuous (fun p => (G p).metric i j) :=
    ((clm_field_continuous (S [] (by simp) (false,none))).mul_const (kr i j)).add
      ((clm_field_continuous (Q (tt i j))).const_mul c.kappa)
  have hMomentum (i j : Axis) : Continuous (fun p => (G p).momentum i j) :=
    ((clm_field_continuous (P (tt i j))).div_const c.kappa).add
      (((hY j i).add (hY i j)).sub
        ((continuous_finsetSum _ fun k _ => hY k k).const_mul (2/3 * kr i j)))
  let F (p : Phase × Space3) := QG.Geometry.Hamiltonian.pairing (G p) (U p.2)
  have hF : Continuous F := by
    unfold F QG.Geometry.Hamiltonian.pairing dot3
    exact (((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hMetric i j).mul ((hp i j).comp continuous_snd)).sub
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (hMomentum i j).mul ((hg i j).comp continuous_snd))).add
      ((clm_field_continuous (Q sc)).mul (hπ.comp continuous_snd))).sub
      ((clm_field_continuous (P sc)).mul (hφ.comp continuous_snd))
  refine ⟨fun q => ∫ y in K, F (q,y), compact_integral_continuous hF hCompact, ?_⟩
  intro v hv
  have hQ (i : Component) (y : Space3) : Q i (coordinates 2 v) y = position v i y :=
    positionInput_apply hv i y
  have hP (i : Component) (y : Space3) : P i (coordinates 2 v) y = velocity v i y :=
    rateBCF_velocityInput i hv y
  have hS (y : Space3) : S [] (by simp) (false,none) (coordinates 2 v) y =
      (realizeAux (L (coordinates 2 v))).1.1 y := rfl
  have hDY (i j : Axis) (y : Space3) : Y i j (coordinates 2 v,y) =
      partialD ((realizeAux (L (coordinates 2 v))).1.2 i) j y := by
    let a := slot (false,some i) (L (coordinates 2 v))
    change scalarDerivativeBCF [j] (by simp) a y = partialD (scalarDerivativeBCF [] (by simp) a) j y
    rw [scalarDerivativeBCF_partialD]
  have hG (y : Space3) :
      G (coordinates 2 v,y) = candidateRayVelocity c v (stationarySliceChartDirection B u v).2 y := by
    simp only [G, hQ, hP, hS, hDY, candidateRayVelocity, candidateRayMetricRate,
      candidateRayMomentumRate, Canonical.Energy.data, longitudinal, divergence,
      stationarySliceChartDirection, L]
  have hZero (y : Space3) (hy : y ∉ K) : F (coordinates 2 v,y) = 0 := by
    simp [F, hOutside y hy, QG.Geometry.Hamiltonian.pairing, dot3]
  change (∫ y in K, F (coordinates 2 v,y)) = _
  rw [fullCanonicalForm, setIntegral_eq_integral_of_forall_compl_eq_zero hZero]
  exact integral_congr_ae (Eventually.of_forall fun y =>
    congrArg (fun w => QG.Geometry.Hamiltonian.pairing w (U y)) (hG y))

end QG.Scalar.Fields
