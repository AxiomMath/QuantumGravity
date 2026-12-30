import QG.Scalar.Geometry.Flow.ContinuousQuotients
import QG.Scalar.Geometry.Flow.ParameterSlope
import QG.Scalar.Geometry.Flow.ParameterFamily
import QG.Scalar.Geometry.Flow.FamilyContinuity
import QG.Scalar.Geometry.Flow.CurveLimit
import QG.Scalar.Geometry.Flow.JointCalculus
import QG.Scalar.Geometry.Flow.ScaleSmooth

/-! Joint first derivatives of the constructed Einstein flow. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.EinsteinFlow
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2600000

variable {c : Constants} (F : EinsteinFlow c)

/-- A single smallness threshold gives controlled signed solutions and
continuous parameter derivatives on one neighborhood of the initial datum. -/
theorem family_c1_with_directions :
    ∃ d > 0, d ≤ F.size ∧
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
        {z : P → Amp} {O : Set P} {p : P} {δ : ℝ},
        IsOpen O → p ∈ O → TangentBuffer.SmoothFamily z O → xNorm 6 (z p) ≤ δ → δ ∈ Ioc 0 d →
        ∃ ρ > 0, Metric.ball p ρ ⊆ O ∧ ∃ T > F.time / δ,
          (∀ u ∈ Metric.ball p ρ, xNorm 6 (z u) ≤ 2 * δ ∧
            solves F.radius F.gradient.grad (z u) (F.flow (z u)) T) ∧
          (∀ m, ContDiffOn ℝ 1 (fun q : P × ℝ => coordinates m (F.flow (z q.1) q.2))
            (Metric.ball p ρ ×ˢ Ioo (-T) T)) ∧
          ∀ w : P, ∃ v : P × ℝ → Amp,
            (∀ q ∈ Metric.ball p ρ ×ˢ Icc (-T) T, SmoothEnergy (v q)) ∧
            (∀ m, TendstoUniformlyOn
              (fun h (q : P × ℝ) => coordinates m (variationQuotient h
                (F.flow (z (q.1 + h • w)) q.2) (F.flow (z q.1) q.2)))
              (coordinates m ∘ v) (𝓝[≠] 0) (Metric.ball p ρ ×ˢ Icc (-T) T)) ∧
            ∀ m, ContinuousOn (coordinates m ∘ v) (Metric.ball p ρ ×ˢ Icc (-T) T) ∧
              ∀ q ∈ Metric.ball p ρ ×ˢ Icc (-T) T,
                HasDerivAt (fun h : ℝ => coordinates m (F.flow (z (q.1 + h • w)) q.2))
                  (coordinates m (v q)) 0 := by
  obtain ⟨r, hr, hrF, hlimit⟩ := F.toHamiltonianBranch.curve_limit.{0}
  obtain ⟨d, hd, hdF, hfamily⟩ := F.family_uniform_small_radius.{0} hr
  refine ⟨d, hd, hdF, ?_⟩
  intro P _ _ _ z O p δ hO hp hz hδ₆ hδ
  obtain ⟨ρ, hρ, hD, T, hT, M, hfamily⟩ := hfamily hO hp hz hδ₆ hδ
  let S := Metric.ball p (ρ / 2)
  let D := Metric.closedBall p ρ
  let J := Icc (-T) T
  let I := Ioo (-T) T
  let y (i : P) (t : ℝ) := F.flow (z i) t
  have hSD : S ⊆ D := fun i hi =>
    show dist i p ≤ ρ from (Metric.mem_ball.mp hi).le.trans (half_le_self hρ.le)
  have hSJ : S ×ˢ I ⊆ D ×ˢ J := fun q hq => ⟨hSD hq.1, Ioo_subset_Icc_self hq.2⟩
  have hT₀ : 0 ≤ T := ((div_pos F.sizes.2.1 hδ.1).trans hT).le
  have hsol (i : P) (hi : i ∈ D) := (hfamily i hi).2.1
  have hbound (i : P) (hi : i ∈ D) := (hfamily i hi).2.2
  have hy (q : P × ℝ) (hq : q ∈ D ×ˢ J) : inBall F.gradient.radius (y q.1 q.2) ∧
      SmoothEnergy (y q.1 q.2) := by
    obtain ⟨hb, hh, _⟩ := (hsol q.1 hq.1).2 q.2 hq.2
    exact ⟨⟨hb.1, hb.2.trans_le (hrF.trans F.subset)⟩, hh⟩
  have hcont (m : ℕ) : ContinuousOn (fun q : P × ℝ => coordinates m (y q.1 q.2)) (D ×ˢ J) :=
    F.toHamiltonianBranch.family_continuous hrF (fun i hi => hz.1 i (hD hi))
      ((hz.2 2).continuousOn.mono hD) hsol hbound m
  have hdir (w : P) : ∃ v : P × ℝ → Amp,
      (∀ q ∈ S ×ˢ J, SmoothEnergy (v q)) ∧
      (∀ m, TendstoUniformlyOn
        (fun h (q : P × ℝ) => coordinates m (variationQuotient h (y (q.1 + h • w) q.2) (y q.1 q.2)))
        (coordinates m ∘ v) (𝓝[≠] 0) (S ×ˢ J)) ∧
      ∀ m, ContinuousOn (coordinates m ∘ v) (S ×ˢ J) ∧
        ∀ q ∈ S ×ˢ J, HasDerivAt (fun h : ℝ => coordinates m (y (q.1 + h • w) q.2))
          (coordinates m (v q)) 0 := by
    obtain ⟨ε, hε, L, hL, hshift, hdata, hinit⟩ := parameter_slope hO hz hρ hD w
    let z' (h : ℝ) (i : P) := z (i + h • w)
    let u' (h : ℝ) (i : P) := y (i + h • w)
    obtain ⟨v, hv, hvlim⟩ := hlimit (ι := P) (S := S) (x := z') (u := u') (M := M) hT₀ hε hL
      (fun i hi h hh => hz.1 _ (hD (hshift i hi h hh))) hdata hinit
      (fun i hi h hh => hsol _ (hshift i hi h hh)) (fun i hi h hh => hbound _ (hshift i hi h hh))
    have hv' (m : ℕ) : TendstoUniformlyOn
        (fun h (q : P × ℝ) => coordinates m (variationQuotient h (y (q.1 + h • w) q.2) (y q.1 q.2)))
        (coordinates m ∘ v) (𝓝[≠] 0) (S ×ˢ J) := by
      simpa only [u', zero_smul, add_zero] using hvlim m
    exact ⟨v, hv, hv', continuous_directional_quotient hε hshift (fun q hq => (hy q hq).2) hcont hv'⟩
  refine ⟨ρ / 2, half_pos hρ, hSD.trans hD, T, hT, ?_, ?_, hdir⟩
  · intro i hi
    have hs := hsol i (hSD hi)
    refine ⟨(hfamily i (hSD hi)).1, hs.1, fun t ht => ?_⟩
    obtain ⟨hb, ht'⟩ := hs.2 t ht
    exact ⟨⟨hb.1, hb.2.trans_le hrF⟩, ht'⟩
  · intro m
    have hvel : ContDiffOn ℝ 0 (fun q : P × ℝ => coordinates m (vectorField (F.gradient.grad (y q.1 q.2))))
        (S ×ˢ I) := by
      have hc (j : ℕ) : ContDiffOn ℝ 0 (fun q : P × ℝ => coordinates j (y q.1 q.2)) (S ×ˢ I) :=
        contDiffOn_zero.mpr ((hcont j).mono hSJ)
      have hg := F.gradient.contDiffOn_grad (fun q hq => hy q (hSJ hq)) hc (m + 1)
      apply (scaleHamiltonian.contDiff.comp_contDiffOn hg).congr
      intro q hq
      exact coordinates_vectorField (F.gradient.grad_smoothEnergy (hy q (hSJ hq)).1 (hy q (hSJ hq)).2 (m + 1))
    have ho : IsOpen (S ×ˢ I) := Metric.isOpen_ball.prod isOpen_Ioo
    have hsub : S ×ˢ I ⊆ S ×ˢ J := fun q hq => ⟨hq.1, Ioo_subset_Icc_self hq.2⟩
    have hC := contDiffOn_prod_of_directions (n := 0)
      (f := fun q : P × ℝ => coordinates m (y q.1 q.2)) ho
      (fun w => by
        obtain ⟨v, _, _, hv⟩ := hdir w
        exact ⟨coordinates m ∘ v, contDiffOn_zero.mpr ((hv m).1.mono hsub), fun q hq => (hv m).2 q (hsub hq)⟩)
      ⟨_, hvel, fun q hq => solves_coordinates_hasDerivAt (hsol q.1 (hSD hq.1)) m q.2 (Ioo_subset_Icc_self hq.2)⟩
    simpa only [zero_add, Nat.cast_one] using hC

/-- The actual flow of any smooth finite-dimensional initial-data family is
jointly `C¹` in every weighted phase coordinate on an enlarged signed interval. -/
theorem family_c1 :
    ∃ d > 0, d ≤ F.size ∧
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
        {z : P → Amp} {O : Set P} {p : P} {δ : ℝ},
        IsOpen O → p ∈ O → TangentBuffer.SmoothFamily z O → xNorm 6 (z p) ≤ δ → δ ∈ Ioc 0 d →
        ∃ ρ > 0, Metric.ball p ρ ⊆ O ∧ ∃ T > F.time / δ,
          (∀ u ∈ Metric.ball p ρ, xNorm 6 (z u) ≤ 2 * δ ∧
            solves F.radius F.gradient.grad (z u) (F.flow (z u)) T) ∧
          ∀ m, ContDiffOn ℝ 1 (fun q : P × ℝ => coordinates m (F.flow (z q.1) q.2))
            (Metric.ball p ρ ×ˢ Ioo (-T) T) := by
  obtain ⟨d, hd, hdF, hfamily⟩ := F.family_c1_with_directions
  refine ⟨d, hd, hdF, ?_⟩
  intro P _ _ _ z O p δ hO hp hz hsize hδ
  obtain ⟨ρ, hρ, hsub, T, hT, hs, hC, _⟩ := hfamily hO hp hz hsize hδ
  exact ⟨ρ, hρ, hsub, T, hT, hs, hC⟩

end QG.Scalar.Geometry.EinsteinFlow
