import QG.Scalar.Fields.Peierls.WaitGaugeEulerTransport
import QG.Scalar.Fields.Peierls.WaitAffineCanonicalPotential

/-! The tangent of a jointly smooth solved family is a homogeneous variation. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM
open private parameterRate_contDiffAt from QG.Scalar.Fields.Peierls.WaitAffineCanonicalPotential
open private det from QG.Scalar.Fields.Peierls.WaitEulerParameterJets

private abbrev Parameter := ℝ × Four

/-- Differentiate both spacetime fields at the same central parameter
without changing the spacetime point. -/
def solvedFamilyDirection (M : ℝ → Metric4) (F : ℝ → Function4) : Source :=
  (fun p => Matrix.of fun i j => deriv (fun s => M s p i j) 0,
   fun p => deriv (fun s => F s p) 0)

/-- The parameter derivative of a jointly smooth family of exact Einstein
solutions satisfies the affine linearized Einstein–scalar equation.
The comparison preserves the coordinate jets in the Euler equation. -/
theorem solvedFamilyDirection_homogeneous {c : Constants} {P : Set ℝ} {S : Set Four}
    (hP : IsOpen P) (h₀ : (0 : ℝ) ∈ P) (hS : IsOpen S)
    {M : ℝ → Metric4} {F : ℝ → Function4}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun z : Parameter => M z.1 z.2 i j) (P ×ˢ S))
    (hF : ContDiffOn ℝ ∞ (fun z : Parameter => F z.1 z.2) (P ×ˢ S))
    (hreg : ∀ s ∈ P, ∀ p ∈ S, (M s p).IsSymm ∧ (M s p).det ≠ 0)
    (hEq : ∀ s ∈ P, ∀ p ∈ S, fieldEq c (M s) (F s) p = 0) :
    let U := solvedFamilyDirection M F
    ContDiffOn ℝ ∞ U.1 S ∧ ContDiffOn ℝ ∞ U.2 S ∧
      ∀ p ∈ S, (U.1 p).IsSymm ∧ HasDerivAt
        (fun s : ℝ => fieldEq c (M 0 + s • U.1) (F 0 + s • U.2) p) 0 0 := by
  dsimp only
  let U := solvedFamilyDirection M F
  let O := P ×ˢ S
  have hO : IsOpen O := hP.prod hS
  have hu (i j : Index) : ContDiffOn ℝ ∞ (fun p => U.1 p i j) S := by
    intro p hp
    exact (parameterRate_contDiffAt ((hM i j).contDiffAt
      (hO.mem_nhds ⟨h₀,hp⟩))).contDiffWithinAt
  have hψ : ContDiffOn ℝ ∞ U.2 S := by
    intro p hp
    exact (parameterRate_contDiffAt (hF.contDiffAt
      (hO.mem_nhds ⟨h₀,hp⟩))).contDiffWithinAt
  have hm : ContDiffOn ℝ ∞ U.1 S := by
    intro p hp
    exact (contDiffAt_metric_iff.mpr fun i j =>
      (hu i j).contDiffAt (hS.mem_nhds hp)).contDiffWithinAt
  refine ⟨hm,hψ,fun p hp => ⟨?_,?_⟩⟩
  · apply Matrix.IsSymm.ext
    intro i j
    have h : (fun s => M s p j i) =ᶠ[𝓝 0] (fun s => M s p i j) :=
      Filter.mem_of_superset (hP.mem_nhds h₀) (fun s hs => (hreg s hs p hp).1.apply i j)
    exact h.deriv_eq
  · let A (z : Parameter) := M z.1 z.2
    let B (z : Parameter) := M 0 z.2 + z.1 • U.1 z.2
    let Ψ (z : Parameter) := F 0 z.2 + z.1 * U.2 z.2
    have hM₀ (i j : Index) : ContDiffOn ℝ ∞ (fun q => M 0 q i j) S :=
      (hM i j).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hq => ⟨h₀,hq⟩)
    have hF₀ : ContDiffOn ℝ ∞ (F 0) S :=
      hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hq => ⟨h₀,hq⟩)
    have hB (i j : Index) : ContDiffOn ℝ ∞ (fun z => B z i j) O := by
      change ContDiffOn ℝ ∞ (fun z : Parameter => M 0 z.2 i j + z.1 * U.1 z.2 i j) O
      exact ((hM₀ i j).comp contDiff_snd.contDiffOn (fun _ hz => hz.2)).add
        (contDiff_fst.contDiffOn.mul ((hu i j).comp contDiff_snd.contDiffOn (fun _ hz => hz.2)))
    have hΦ : ContDiffOn ℝ ∞ Ψ O :=
      (hF₀.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)).add
        (contDiff_fst.contDiffOn.mul (hψ.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)))
    have hDet : ContDiffOn ℝ ∞ (fun z => (B z).det) O := by
      intro z hz
      exact ((det fun i j =>
        SameParameterTangent.refl hO (hB i j)).left.contDiffAt (hO.mem_nhds hz)).contDiffWithinAt
    let D := O ∩ (fun z => (B z).det) ⁻¹' {r : ℝ | r ≠ 0}
    have hD : IsOpen D := hDet.continuousOn.isOpen_inter_preimage hO isOpen_ne
    have hDO : D ⊆ O := inter_subset_left
    have hpD : (0,p) ∈ D := ⟨⟨h₀,hp⟩,by simpa [B] using (hreg 0 h₀ p hp).2⟩
    have hc (q : Four) (hq : (0,q) ∈ D) :
        ∀ i j, HasDerivAt (fun s => A (s,q) i j) (U.1 q i j) 0 := by
      intro i j
      exact (((hM i j).contDiffAt (hO.mem_nhds (hDO hq))).comp 0
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp) |>.hasDerivAt
    have hS₁ (q : Four) (hq : (0,q) ∈ D) :
        HasDerivAt (fun s => F s q) (U.2 q) 0 :=
      (((hF.contDiffAt (hO.mem_nhds (hDO hq))).comp 0
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasDerivAt
    have hSameM (i j : Index) :
        SameParameterTangent D (fun z => A z i j) (fun z => B z i j) := by
      refine ⟨(hM i j).mono hDO, (hB i j).mono hDO, fun q _ => ?_, fun q hq => ?_⟩
      · simp [A,B]
      · refine ⟨U.1 q i j, hc q hq i j, ?_⟩
        simpa only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using
          (((hasDerivAt_id' (0 : ℝ)).mul_const (U.1 q i j)).const_add (M 0 q i j))
    have hSameF : SameParameterTangent D (fun z => F z.1 z.2) Ψ := by
      refine ⟨hF.mono hDO, hΦ.mono hDO, fun q _ => by simp [Ψ],fun q hq => ?_⟩
      refine ⟨U.2 q,hS₁ q hq,?_⟩
      simpa only [Ψ,one_mul] using
        (((hasDerivAt_id' (0 : ℝ)).mul_const (U.2 q)).const_add (F 0 q))
    have hEll : HasDerivAt (fun s : ℝ => fieldEq c (M s) (F s) p) 0 0 :=
      (hasDerivAt_const 0 (0 : Tensor × ℝ)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hP.mem_nhds h₀) fun s hs => hEq s hs p hp)
    exact hasDerivAt_Euler_of_gauge_parameter_agreement hD hSameM hSameF
      (fun z hz => (hreg z.1 (hDO hz).1 z.2 (hDO hz).2).2)
      (fun _ hz => hz.2) hpD hEll

end QG.Scalar.Fields
