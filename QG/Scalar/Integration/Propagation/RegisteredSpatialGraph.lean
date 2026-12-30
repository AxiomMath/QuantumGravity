import QG.Scalar.Fields.Occupation.DistanceAssembly
import QG.Scalar.Fields.Occupation.SpatialBlocks
import QG.Spectral.Compact
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Identification of any canonical spatial distance spectrum on simultaneous finite cuts. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel ScalarModel.BH Boson Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1000000

open private distanceCut distanceCut_product distanceCut_star distanceCut_mono distanceCut_strong
  from QG.Scalar.Fields.Occupation.DistanceAssembly

/-- On a simultaneous particle and rounded-energy cut, the canonical distance
has the sum of the outside and spatial pair blocks as its graph value. -/
theorem spatial_graph
    {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
    (g : Guard.Cut x s J) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ha : g.a = (roundedObservable c).spectral S)
    (j : ℕ) (L : Spectrum x.H) (hL : Guard.distance g j L)
    (N : ℕ) (v : x.H.E) (hvC : particleCut S N v = v) (hvR : roundedCut S c N v = v) :
    Graph L.operator v (outsideDistance S c j N v + spatialPairBlock S c j N v) := by
  let P := distanceCut S c
  let B (M : ℕ) := outsideDistance S c j M + spatialPairBlock S c j M
  have hSym := symmetricOfSelfAdjoint (L.real id measurable_id)
  have hCut (M : ℕ) (u : x.H.E) :
      particleCut S M (P M u) = P M u ∧ roundedCut S c M (P M u) = P M u := by
    let C := particleCut S M
    let A := (roundedObservable c).spectral S
    let R := roundedCut S c M
    have hComm : Commute C R :=
      shell_commute S ShellObservable.number (roundedObservable c) measurableSet_Iic measurableSet_Iic
    have hRR : R * R = R := by
      change A.P (Set.Iic (M : ℝ)) * A.P (Set.Iic (M : ℝ)) = A.P (Set.Iic (M : ℝ))
      rw [← A.inter _ _ measurableSet_Iic measurableSet_Iic, Set.inter_self]
    have hC : C * (C * R) = C * R := by
      rw [← mul_assoc, particleCut_mono S M M le_rfl]
    have hR : R * (C * R) = C * R := by
      rw [← mul_assoc, hComm.symm.eq, mul_assoc, hRR]
    change C (distanceCut S c M u) = _ ∧ R (distanceCut S c M u) = _
    simp only [P, distanceCut_product]
    exact ⟨DFunLike.congr_fun hC u, DFunLike.congr_fun hR u⟩
  have hDiag (M : ℕ) (u : x.H.E)
      (huC : particleCut S M u = u) (huR : roundedCut S c M u = u) :
      ∃ y, Graph L.operator u y ∧ ⟪u, y⟫_ℂ = ⟪u, B M u⟫_ℂ := by
    have huF : x.F.number.P (Set.Iic (M : ℝ)) u = u := by
      rw [hF]
      exact huC
    have hua : g.a.P (Set.Iic (M : ℝ)) u = u := by
      rw [ha]
      exact huR
    obtain ⟨y, hy, hsum⟩ := hL.2.2 M u huF hua
    rw [hF] at hsum
    have hBlocks := (outsideDistance_hasSum S c j M u huR).add (spatialPairBlock_hasSum S c j M u huC)
    have hRe : (⟪u, y⟫_ℂ).re = (⟪u, B M u⟫_ℂ).re := by
      simpa only [B, add_apply, inner_add_right, Complex.add_re] using
        hsum.unique hBlocks
    have hBy : IsSelfAdjoint (B M) :=
      ((outsideDistance_positive S c j M).add (spatialPairBlock_positive S c j M)).isSelfAdjoint
    have hConjL := inner_conj_symm (𝕜 := ℂ) u y
    rw [symmetricPair hSym hy hy] at hConjL
    have hConjB := inner_conj_symm (𝕜 := ℂ) u (B M u)
    have hBlockSymm := (B M).adjoint_inner_left u u
    rw [hBy.adjoint_eq] at hBlockSymm
    rw [hBlockSymm] at hConjB
    have hImL := congrArg Complex.im hConjL
    have hImB := congrArg Complex.im hConjB
    rw [Complex.conj_im] at hImL hImB
    exact ⟨y, hy, Complex.ext hRe (by linarith)⟩
  have hCompressed (M : ℕ) (u y : x.H.E) (hy : Graph L.operator (P M u) y) :
      P M y = P M (B M (P M u)) := by
    have hDom (z : x.H.E) : P M z ∈ L.operator.domain :=
      (hDiag M (P M z) (hCut M z).1 (hCut M z).2).choose_spec.1.choose
    let F := L.operator.toFun.comp ((P M).toLinearMap.codRestrict L.operator.domain hDom)
    let G := (B M).toLinearMap.comp (P M).toLinearMap
    let F' := (P M).toLinearMap.comp F
    let G' := (P M).toLinearMap.comp G
    have hf (z : x.H.E) : Graph L.operator (P M z) (F z) := ⟨hDom z, rfl⟩
    have hStar : (P M).adjoint = P M := (distanceCut_star S c M).adjoint_eq
    have hMove (a b : x.H.E) : ⟪P M a, b⟫_ℂ = ⟪a, P M b⟫_ℂ := by
      simpa only [hStar] using (P M).adjoint_inner_left b a
    have hD (z : x.H.E) : ⟪F' z, z⟫_ℂ = ⟪G' z, z⟫_ℂ := by
      obtain ⟨w, hw, hpair⟩ := hDiag M (P M z) (hCut M z).1 (hCut M z).2
      change ⟪P M (F z), z⟫_ℂ = ⟪P M (G z), z⟫_ℂ
      rw [hMove, hMove, graphUnique (hf z) hw, ← inner_conj_symm (𝕜 := ℂ) w (P M z),
        ← inner_conj_symm (𝕜 := ℂ) (G z) (P M z)]
      exact congrArg star hpair
    have hEq : F' u = G' u := by
      apply ext_inner_right ℂ
      intro z
      rw [inner_map_polarization' F' u z, inner_map_polarization' G' u z]
      simp only [hD]
    change P M (F u) = P M (B M (P M u)) at hEq
    rwa [graphUnique (hf u) hy] at hEq
  obtain ⟨y, hy, _⟩ := hDiag N v hvC hvR
  have hv : P N v = v := by
    change distanceCut S c N v = v
    rw [distanceCut_product]
    change particleCut S N (roundedCut S c N v) = v
    rw [hvR, hvC]
  have hAgree : (fun M => P M y) =ᶠ[atTop] (fun M => P M (B N v)) := by
    filter_upwards [eventually_ge_atTop N] with M hNM
    have hp := DFunLike.congr_fun (distanceCut_mono S c N M hNM) v
    change P M (P N v) = P N v at hp
    rw [hv] at hp
    have hO := DFunLike.congr_fun (outsideDistance_consistent S c j hNM) v
    change outsideDistance S c j M (roundedCut S c N v) = outsideDistance S c j N v at hO
    rw [hvR] at hO
    have hT := DFunLike.congr_fun (spatialPairBlock_consistent S c j N M hNM) v
    change spatialPairBlock S c j M (particleCut S N v) = spatialPairBlock S c j N v at hT
    rw [hvC] at hT
    have hB : B M v = B N v := by
      simp only [B, add_apply, hO, hT]
    rw [hCompressed M v y (by rwa [hp]), hp, hB]
  have hyB : y = B N v := tendsto_nhds_unique
    ((distanceCut_strong S c y).congr' hAgree) (distanceCut_strong S c (B N v))
  change Graph L.operator v (B N v)
  exact hyB ▸ hy

end QG.Scalar.Integration.RegisteredQuiet
