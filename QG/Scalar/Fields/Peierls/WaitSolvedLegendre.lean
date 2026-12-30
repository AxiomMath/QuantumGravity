import QG.Scalar.Fields.Peierls.WaitSolvedVariation
import QG.Scalar.Fields.Peierls.WaitGaugeBoundaryJets
import QG.Scalar.Fields.Peierls.WaitBoundaryCurrent

/-! Legendre directions obtained by differentiating jointly smooth spacetime families. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM
open private parameterRate_contDiffAt from QG.Scalar.Fields.Peierls.WaitAffineCanonicalPotential
open private posDef_of_eventually_symmetric from QG.Scalar.Fields.Peierls.WaitBoundaryParameter
open private det from QG.Scalar.Fields.Peierls.WaitEulerParameterJets

set_option maxHeartbeats 1600000

/-- The affine Legendre variation can be evaluated on the original solved
family. The coordinate derivatives in both momenta are taken before the
parameter derivative. -/
theorem solvedFamilyDirection_legendre {c : Constants} {P : Set ℝ} {S : Set Four}
    (hP : IsOpen P) (h₀ : (0 : ℝ) ∈ P) (hS : IsOpen S)
    {M : ℝ → Metric4} {F : ℝ → Function4}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun z : ℝ × Four => M z.1 z.2 i j) (P ×ˢ S))
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × Four => F z.1 z.2) (P ×ˢ S))
    (hsym : ∀ s ∈ P, ∀ p ∈ S, (M s p).IsSymm)
    {p : Four} (hp : p ∈ S) (hpos : (spatialBlock (M 0 p)).PosDef)
    (hneg : (M 0 p).det < 0) :
    let U := solvedFamilyDirection M F
    let D := boundaryLegendreDirection c (M 0) (F 0) U p
    (∀ i j, D.metric i j = deriv (fun s => M s p i.succ j.succ) 0) ∧
    (∀ i j, D.momentum i j = deriv (fun s => densitized c (M s) p i j) 0) ∧
    D.phi = deriv (fun s => F s p) 0 ∧
    D.pi = deriv (fun s => scalarPi (M s,F s) p) 0 := by
  intro U D
  let V := P ×ˢ S
  let A (z : ℝ × Four) := M z.1 z.2
  let B (z : ℝ × Four) := affineMetric (M 0) U.1 z.1 z.2
  let f (z : ℝ × Four) := F z.1 z.2
  let b (z : ℝ × Four) := affineScalar (F 0) U.2 z.1 z.2
  have hV : IsOpen V := hP.prod hS
  have hpV : (0,p) ∈ V := ⟨h₀,hp⟩
  have hBaseM (i j : Index) : ContDiffOn ℝ ∞ (fun q => M 0 q i j) S :=
    (hM i j).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hq => ⟨h₀,hq⟩)
  have hBaseF : ContDiffOn ℝ ∞ (F 0) S :=
    hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hq => ⟨h₀,hq⟩)
  have hu (i j : Index) : ContDiffOn ℝ ∞ (fun p => U.1 p i j) S := by
    intro q hq
    exact (parameterRate_contDiffAt ((hM i j).contDiffAt
      (hV.mem_nhds ⟨h₀,hq⟩))).contDiffWithinAt
  have hψ : ContDiffOn ℝ ∞ U.2 S := by
    intro q hq
    exact (parameterRate_contDiffAt (hF.contDiffAt (hV.mem_nhds ⟨h₀,hq⟩))).contDiffWithinAt
  have hB (i j : Index) : ContDiffOn ℝ ∞ (fun z => B z i j) V := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × Four => M 0 z.2 i j + z.1 * U.1 z.2 i j) V
    exact ((hBaseM i j).comp contDiff_snd.contDiffOn (fun _ hz => hz.2)).add
      (contDiff_fst.contDiffOn.mul ((hu i j).comp contDiff_snd.contDiffOn (fun _ hz => hz.2)))
  have hb : ContDiffOn ℝ ∞ b V :=
    (hBaseF.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)).add
      (contDiff_fst.contDiffOn.mul (hψ.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)))
  have hB₀ (q : Four) : B (0,q) = M 0 q := by simp [B,affineMetric]
  have hBsym : ∀ᶠ z in 𝓝 ((0 : ℝ),p), (B z).IsSymm := by
    filter_upwards [hV.mem_nhds hpV] with z hz
    have hUsym : (U.1 z.2).IsSymm := by
      apply Matrix.IsSymm.ext
      intro i j
      have h : (fun s => M s z.2 j i) =ᶠ[𝓝 0] (fun s => M s z.2 i j) :=
        Filter.mem_of_superset (hP.mem_nhds h₀) (fun s hs => (hsym s hs z.2 hz.2).apply i j)
      exact h.deriv_eq
    change (M 0 z.2 + z.1 • U.1 z.2)ᵀ = _
    rw [Matrix.transpose_add, Matrix.transpose_smul, (hsym 0 h₀ z.2 hz.2).eq, hUsym.eq]
    rfl
  have hOn (Z : (ℝ × Four) → Tensor)
      (hZ : ∀ i j, ContDiffOn ℝ ∞ (fun z => Z z i j) V) (hZ₀ : Z (0,p) = M 0 p) :
      ∀ᶠ z in 𝓝 ((0 : ℝ),p), 0 < (spatialBlock (Z z)).det ∧ (Z z).det < 0 := by
    have hD (i j : Index) := SameParameterTangent.refl hV (hZ i j)
    exact (((det fun (i j : Axis) => hD i.succ j.succ).left.contDiffAt
      (hV.mem_nhds hpV)).continuousAt.eventually
      (Ioi_mem_nhds (show 0 < (spatialBlock (Z (0,p))).det by rw [hZ₀]; exact hpos.det_pos))).and
      (((det hD).left.contDiffAt (hV.mem_nhds hpV)).continuousAt.eventually
        (Iio_mem_nhds (show (Z (0,p)).det < 0 by rw [hZ₀]; exact hneg)))
  have hBpos := posDef_of_eventually_symmetric (fun i j =>
    ((hB i.succ j.succ).contDiffAt (hV.mem_nhds hpV)).continuousAt)
    (hBsym.mono fun _ h => h.submatrix Fin.succ) (hB₀ p |>.symm ▸ hpos)
  have hV₀ : ∀ᶠ z in 𝓝 ((0 : ℝ),p), z ∈ V := hV.mem_nhds hpV
  obtain ⟨O,hsub,hO,hpO⟩ := mem_nhds_iff.mp
    (hV₀.and ((hOn A hM rfl).and ((hOn B hB (hB₀ p)).and (hBsym.and hBpos))))
  have hOV : O ⊆ V := fun _ hz => (hsub hz).1
  have hAB (i j : Index) : SameParameterTangent O (fun z => A z i j) (fun z => B z i j) := by
    refine ⟨(hM i j).mono hOV,(hB i j).mono hOV,fun q _ => ?_,fun q hq => ?_⟩
    · rw [hB₀]
    · have h := ((hM i j).contDiffAt (hV.mem_nhds (hOV hq))).comp 0
        (contDiffAt_id.prodMk (contDiffAt_const (c := q)))
      refine ⟨U.1 q i j,(h.differentiableAt (by simp)).hasDerivAt,?_⟩
      simpa only [B,affineMetric,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_mul] using
        (((hasDerivAt_id' (0 : ℝ)).mul_const (U.1 q i j)).const_add (M 0 q i j))
  have hfb : SameParameterTangent O f b := by
    refine ⟨hF.mono hOV,hb.mono hOV,fun q _ => ?_,fun q hq => ?_⟩
    · simp [f,b,affineScalar]
    · have h := (hF.contDiffAt (hV.mem_nhds (hOV hq))).comp 0
        (contDiffAt_id.prodMk (contDiffAt_const (c := q)))
      refine ⟨U.2 q,(h.differentiableAt (by simp)).hasDerivAt,?_⟩
      simpa only [b,affineScalar,one_mul] using
        (((hasDerivAt_id' (0 : ℝ)).mul_const (U.2 q)).const_add (F 0 q))
  have hMom := SameParameterTangent.momenta (c := c) (A := A) (B := B) hO hAB hfb
    (fun _ hz => (hsub hz).2.1) (fun _ hz => (hsub hz).2.2.1)
  have hNear : ∀ᶠ a : ℝ in 𝓝 0, (a,p) ∈ O :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually (hO.mem_nhds hpO)
  refine ⟨fun _ _ => rfl,fun i j => ?_,rfl,?_⟩
  · obtain ⟨d,hd,hk⟩ := (hMom.1 i j).rate p hpO
    have hk' : HasDerivAt (fun a => boundaryGeometricMomentum c (affineMetric (M 0) U.1 a) p i j)
        d 0 := hk.congr_of_eventuallyEq (hNear.mono fun a ha =>
      congrArg (fun Z : Mat3 => Z i j) (boundaryGeometricMomentum_eq_densitized c _ p
        (hsub ha).2.2.2.1 (hsub ha).2.2.2.2 (hsub ha).2.2.1.2))
    exact hk'.deriv.trans hd.deriv.symm
  · obtain ⟨_,hd,hk⟩ := hMom.2.rate p hpO
    exact hk.deriv.trans hd.deriv.symm

end QG.Scalar.Fields
