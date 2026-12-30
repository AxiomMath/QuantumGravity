import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockPlacement
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedTransfer
import QG.Spectral.Powers

/-! Volume V, protected dates. The activation event belongs to the same
physical resolution as the rotation. Squared losses add over its dyads. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.BH.IdleLaw (Table activated)
open QG.Recognition QG.Spectral
open scoped Topology InnerProductSpace BigOperators ContDiff

namespace QG.Scalar.Microscopic.ProtectedColumns

open PhysicalClockFactor
open RadialEmissionBank (PhysicalSources FactorInputs)

variable {c : Constants} {x : Realized c} {S : PhysicalSources x} {E : FactorInputs S}
  {f : Factors x} {w : Field x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {T : Table B}

abbrev activationEvent (T : Table B) : Set PhysicalClockFactor.Label :=
  {y | activated B T y.1 y.2 ≠ 0}

/-- The exceptional projection is applied after projection onto the same
dyad on which the angle acts. -/
def tail (A : Inputs E f) (T : Table B) (j : ℕ) (v : x.H.E) : x.H.E :=
  (A.resolution j).P (activationEvent T) (Q A j v)

open private boundedSub bbSub from QG.Spectral.Continuous

private theorem fixed_of_tail_zero (A : Inputs E f)
    (hAngle : ∀ y, A.angle y = activated B T y.1 y.2) (j : ℕ) {u : x.H.E}
    (hu : Q A j u = u) (hZero : (A.resolution j).P (activationEvent T) u = 0) :
    unitary A u = u := by
  let σ := A.resolution j
  let C : PhysicalClockFactor.Label → ℂ := fun y => (Real.cos (activated B T y.1 y.2) : ℂ)
  have hC : IsBoundedBorel C := activated_cosine_borel T
  have hc : σ.bounded C u = u := by
    have h := spectral_tail_bound σ (bbSub hC bbOne) (activated_tail_measurable T)
      (fun y hy => by
        have he : activated B T y.1 y.2 = 0 := not_not.mp hy
        simp [C, he])
      (show (0 : ℝ) ≤ 2 by norm_num) (fun y => by
        exact (norm_sub_le (C y) (1 : ℂ)).trans
          (by
            rw [norm_one]
            have hc' : ‖C y‖ ≤ 1 := by
              simpa only [C, Complex.norm_real, Real.norm_eq_abs] using
                Real.abs_cos_le_one (activated B T y.1 y.2)
            linarith)) u
    rw [boundedSub σ hC bbOne, boundedOne, hZero, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have hs := activated_sine_tail T σ u
  rw [hZero, norm_zero] at hs
  have hc' : (block A j).cosine u = (block A j).source u := by
    change σ.bounded (fun y => (Real.cos (A.angle y) : ℂ)) (Q A j u) = Q A j u
    simpa only [hAngle, hu, C] using hc
  have hs' : (block A j).sine u = 0 := by
    change σ.bounded (fun y => (Real.sin (A.angle y) : ℂ)) (Q A j u) = 0
    simpa only [hAngle, hu] using norm_eq_zero.mp (le_antisymm hs (norm_nonneg _))
  have hr : u ∈ ((blocks A).block j).activeProjection.range := by
    refine ⟨u, ?_⟩
    change (block A j).activeProjection u = u
    have h := (block A j).active_columns u 0
    simpa only [map_zero, add_zero, show (block A j).source u = u from hu] using h
  rw [(blocks A).unitary_block j hr]
  change (block A j).unitary u = u
  simpa only [show (block A j).source u = u from hu] using
    ((block A j).fixes_inactive u hc' hs').1

/-- Both the good component and its tail use the compressed physical
resolution. The rotation difference has norm at most twice the tail. -/
theorem dyad_tail_bound (A : Inputs E f)
    (hAngle : ∀ y, A.angle y = activated B T y.1 y.2) (j : ℕ) (v : x.H.E) :
    ‖unitary A (Q A j v) - Q A j v‖ ≤ 2 * ‖tail A T j v‖ := by
  let P := (A.resolution j).P (activationEvent T)
  let u := Q A j v
  let e := tail A T j v
  have he : e = P u := rfl
  have hu : Q A j u = u :=
    DFunLike.congr_fun (A.defect j).sourceProjection.isIdempotentElem v
  have hQe : Q A j e = e := by
    rw [he, show Q A j (P u) = P (Q A j u) from
      by
        simpa only [mul_apply_eq_comp] using
          DFunLike.congr_fun (A.reduces j _ (activated_tail_measurable T)).eq u, hu]
  have hPe : P e = e := by
    rw [he]
    change (P * P) u = P u
    rw [show P * P = P from by
      dsimp only [P]
      rw [← (A.resolution j).inter _ _ (activated_tail_measurable T)
        (activated_tail_measurable T), Set.inter_self]]
  have h := fixed_of_tail_zero A hAngle j (u := u - e)
    (by rw [map_sub, hu, hQe]) (show P (u - e) = 0 by rw [map_sub, hPe, ← he, sub_self])
  change ‖unitary A u - u‖ ≤ 2 * ‖e‖
  rw [map_sub] at h
  have hdiff : unitary A u - u = unitary A e - e := by
    calc
      _ = (unitary A u - unitary A e) + (unitary A e - e) - (u - e) := by abel
      _ = _ := by rw [h]; abel
  rw [hdiff]
  exact (norm_sub_le _ _).trans_eq (by rw [(unitary A).norm_map, two_mul])

private theorem sum_norm_sq (A : Inputs E f) (v : x.H.E) (s : Finset ℕ) :
    ‖∑ j ∈ s, (unitary A (Q A j v) - Q A j v)‖ ^ 2 =
      ∑ j ∈ s, ‖unitary A (Q A j v) - Q A j v‖ ^ 2 := by
  let d (j : ℕ) := unitary A (Q A j v) - Q A j v
  let P (j : ℕ) := (block A j).activeProjection
  have hP (j : ℕ) : P j (d j) = d j := by
    have h₁ : P j (Q A j v) = Q A j v := by
      simpa only [map_zero, add_zero, show (block A j).source = Q A j from rfl] using (block A j).active_columns v 0
    have h₂ : unitary A (Q A j v) = (block A j).unitary (Q A j v) :=
      (blocks A).unitary_block j ⟨_, h₁⟩
    have h₃ : P j (unitary A (Q A j v)) = unitary A (Q A j v) := by
      rw [h₂, (block A j).unitary_apply]
      simpa only [map_zero, add_zero, show (block A j).source = Q A j from rfl] using (block A j).active_operator v 0
    simp only [d, map_sub, h₁, h₃]
  have ho {i j : ℕ} (hij : i ≠ j) : ⟪d i, d j⟫_ℂ = 0 := by
    calc
      ⟪d i, d j⟫_ℂ = ⟪P i (d i), P j (d j)⟫_ℂ := by rw [hP, hP]
      _ = ⟪d i, (P i * P j) (d j)⟫_ℂ := by
        rw [← (P i).adjoint_inner_right, (block A i).activeProjection_project.isSelfAdjoint.adjoint_eq]
        rfl
      _ = 0 := by rw [show P i * P j = 0 from (blocks A).apart hij, zero_apply, inner_zero_right]
  change ‖∑ j ∈ s, d j‖ ^ 2 = _
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [sum_inner, inner_sum]
  change (∑ i ∈ s, ∑ j ∈ s, ⟪d j, d i⟫_ℂ).re = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single_of_mem i hi]
  · exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  · intro j _ hji
    simp [ho hji]

/-- A uniform squared-tail budget on every finite set gives the same
factor-two estimate for the strong old-image sum. -/
theorem projected_tail_bound (A : Inputs E f)
    (hAngle : ∀ y, A.angle y = activated B T y.1 y.2)
    {v a : x.H.E} (hSum : HasSum (fun j => Q A j v) a)
    {ε : ℝ} (hε : 0 ≤ ε) (hTail : ∀ s : Finset ℕ, ∑ j ∈ s, ‖tail A T j v‖ ^ 2 ≤ ε ^ 2) :
    ‖unitary A a - a‖ ≤ 2 * ε := by
  have hs : HasSum (fun j => unitary A (Q A j v) - Q A j v) (unitary A a - a) :=
    (hSum.mapL (unitaryOp (unitary A))).sub hSum
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * ε)).mp
  apply le_of_tendsto' (hs.norm.pow 2)
  intro s
  rw [sum_norm_sq]
  calc
    _ ≤ ∑ j ∈ s, (2 * ‖tail A T j v‖) ^ 2 := Finset.sum_le_sum fun j _ =>
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (dyad_tail_bound A hAngle j v)
    _ = 4 * ∑ j ∈ s, ‖tail A T j v‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ (2 * ε) ^ 2 := by nlinarith only [hTail s]

section Installed

variable {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  (A : Inputs E f) (P : PlacementInputs A M T)

/-- The relative map on the original Hilbert space, in the exact installed
stopped and final identifications. -/
abbrev relative (f : Factors x) : Unitary x.H x.H := f.stopped.trans x.J.symm

theorem old_image_emission_fixed (v : x.H.E) :
    f.emission (P.oldImage.image v) = P.oldImage.image v := by
  have h := ((P.oldImage.original (f.occupied v)).mapL (unitaryOp f.occupied.symm))
  have hs : HasSum (fun j => f.occupied.symm (Q A j (f.occupied v))) (P.oldImage.image v) := by
    change HasSum (fun j => f.occupied.symm (Q A j (f.occupied v)))
      (f.occupied.symm (f.occupied (P.oldImage.image (f.occupied.symm (f.occupied v))))) at h
    rwa [f.occupied.symm_apply_apply, f.occupied.symm_apply_apply] at h
  apply ((hs.mapL (unitaryOp f.emission))).unique
  apply hs.congr_fun
  intro j
  change f.emission (f.occupied.symm (Q A j (f.occupied v))) =
    f.occupied.symm (Q A j (f.occupied v))
  rw [P.emission, original_fixed]

theorem reverse_difference_norm (U : Unitary x.H x.H) (v : x.H.E) :
    ‖U.symm v - v‖ = ‖U v - v‖ := by
  rw [← U.norm_map (U.symm v - v), map_sub, U.apply_symm_apply, norm_sub_rev]

/-- The rotated and unrotated old image are compared on the same input
and in the exact physical ordering of the factors. -/
theorem old_image_difference_norm (v : x.H.E) :
    ‖relative f (P.oldImage.image v) - P.oldImage.image v‖ =
      ‖unitary A (f.occupied (P.oldImage.image v)) - f.occupied (P.oldImage.image v)‖ := by
  let a := P.oldImage.image v
  have hFix : f.emission.symm a = a :=
    f.emission.symm_apply_eq.mpr (old_image_emission_fixed A P v).symm
  change ‖x.J.symm (f.stopped a) - a‖ = _
  rw [stopped_to_final P.final, P.clock]
  calc
    _ = ‖f.emission.symm (f.occupied.symm (unitary A (f.occupied a) - f.occupied a))‖ := by
      rw [map_sub, map_sub, f.occupied.symm_apply_apply, hFix]
    _ = _ := by rw [f.emission.symm.norm_map, f.occupied.symm.norm_map]

/-- The old-image portion of the stopped column, independently of the
unprojected residual, has both faces bounded by its activation tail. -/
theorem installed_old_image_tail (v : x.H.E) {ε : ℝ} (hε : 0 ≤ ε)
    (hTail : ∀ s : Finset ℕ, ∑ j ∈ s, ‖tail A T j (f.occupied v)‖ ^ 2 ≤ ε ^ 2) :
    ‖relative f (P.oldImage.image v) - P.oldImage.image v‖ ≤ 2 * ε ∧
    ‖(relative f).symm (P.oldImage.image v) - P.oldImage.image v‖ ≤ 2 * ε := by
  rw [reverse_difference_norm]
  have h := P.oldImage.original (f.occupied v)
  rw [f.occupied.symm_apply_apply] at h
  have hb := projected_tail_bound A P.activated h hε hTail
  rw [← old_image_difference_norm A P v] at hb
  exact ⟨hb, hb⟩

/-- Under the two installed identifications the remainder of the actual
field column is exactly the omitted old-image part. -/
theorem installed_old_image_remainder (v : x.H.E) :
    ‖f.stopped v - x.J (relative f (P.oldImage.image v))‖ = ‖v - P.oldImage.image v‖ := by
  change ‖f.stopped v - x.J (x.J.symm (f.stopped (P.oldImage.image v)))‖ = _
  rw [x.J.apply_symm_apply, ← map_sub, f.stopped.norm_map]

/-- The discarded old-image part of the full column appears with its
actual norm. This estimate needs a separate bound on that remainder. -/
theorem installed_full_column_tail (v : x.H.E) {ε : ℝ} (hε : 0 ≤ ε)
    (hTail : ∀ s : Finset ℕ, ∑ j ∈ s, ‖tail A T j (f.occupied v)‖ ^ 2 ≤ ε ^ 2) :
    ‖relative f v - v‖ ≤ 2 * ε + 2 * ‖v - P.oldImage.image v‖ ∧
    ‖(relative f).symm v - v‖ ≤ 2 * ε + 2 * ‖v - P.oldImage.image v‖ := by
  let a := P.oldImage.image v
  let U := relative f
  have hTail' : ‖U a - a‖ ≤ 2 * ε := (installed_old_image_tail A P v hε hTail).1
  have hSplit : U v - v = (U a - a) + (U (v - a) - (v - a)) := by rw [map_sub]; abel
  have h : ‖U v - v‖ ≤ 2 * ε + 2 * ‖v - a‖ := by
    rw [hSplit]
    exact (norm_add_le _ _).trans (add_le_add hTail'
      ((norm_sub_le _ _).trans_eq (by rw [U.norm_map, two_mul])))
  exact ⟨h, (reverse_difference_norm U v).trans_le h⟩

theorem installed_supported_old_image_fixed {v : x.H.E}
    (hImage : P.oldImage.image v = v) (hTail : ∀ j, tail A T j (f.occupied v) = 0) :
    relative f v = v ∧ (relative f).symm v = v := by
  have h := installed_full_column_tail A P v (ε := 0) le_rfl (fun s => by simp [hTail])
  rw [hImage, sub_self, norm_zero, mul_zero, add_zero] at h
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h.1 (norm_nonneg _))),
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h.2 (norm_nonneg _)))⟩

include P in
/-- Exact for any P or returned column in the actual clock complement
after occupation and in the emission complement on the original field. -/
theorem installed_complement_fixed {v : x.H.E}
    (hClock : ∀ j, Q A j (f.occupied v) = 0 ∧ (image A j).adjoint (f.occupied v) = 0)
    (hSource : ∀ k j, E.source.level k j v = 0)
    (hTarget : ∀ k j, (RadialEmissionBank.physicalLevels S true).level k j v = 0) :
    relative f v = v ∧ (relative f).symm v = v := by
  have hR := (fixes_complement A (f.occupied v) hClock).1
  have hE := (RadialEmissionBank.factorUnitary_fixes_complement E v hSource hTarget).2
  have h : relative f v = v := by
    change x.J.symm (f.stopped v) = v
    rw [stopped_to_final P.final, P.clock, hR, f.occupied.symm_apply_apply, P.emission]
    exact hE
  exact ⟨h, (relative f).symm_apply_eq.mpr h.symm⟩

end Installed

variable (f) in
/-- The frozen factor symmetries give exact vacuum identity in both
relative directions. -/
theorem installed_vacuum_fixed (hJ : x.J = f.finalMap) :
    relative f x.F.o = x.F.o ∧ (relative f).symm x.F.o = x.F.o := by
  have ho := (f.symmetries f.occupied (by simp)).1
  have hc := (f.symmetries f.clockRotation (by simp)).1
  have he := (f.symmetries f.emission (by simp)).1
  have h : relative f x.F.o = x.F.o := by
    change x.J.symm (f.stopped x.F.o) = x.F.o
    rw [stopped_to_final hJ, ho, hc, f.occupied.symm_apply_eq.mpr ho.symm,
      f.emission.symm_apply_eq.mpr he.symm]
  exact ⟨h, (relative f).symm_apply_eq.mpr h.symm⟩

/-- A measurable exceptional region with a cubic age margin off it is
sufficient, with the measure evaluated on the dyad-projected vector. -/
theorem dyad_tail_le_of_margin (A : Inputs E f) (T : Table B) (j : ℕ)
    {K : Set PhysicalClockFactor.Label} (hK : MeasurableSet K)
    {R δ : ℝ} (hR : 1 ≤ R) (hδ : 2 ≤ δ * R^2)
    (hMargin : ∀ y ∉ K, r y.1.1 ≤ 4*R ∧ y.2 + δ*R^3 < IdleLaw.opens y.1)
    (v : x.H.E) :
    ‖tail A T j v‖ ≤ ‖(A.resolution j).P K (Q A j v)‖ :=
  QG.Scalar.Binding.activation_tail_le_of_age_margin T (A.resolution j) hK hR hδ hMargin _

section Graphs

variable {G : Spectrum x.H}

/-- A rapid Hilbert norm bound is promoted to the true graph using the
higher graph bounds on both terms of the same difference. -/
theorem graph_difference_bound (hG : G.nonnegative) {p η K₁ K₂ : ℝ} (hp : 0 ≤ p)
    {u v : x.H.E} (hNorm : ‖u - v‖ ≤ η)
    (hu : G.graphBound (2*p) u K₁) (hv : G.graphBound (2*p) v K₂) :
    G.graphBound p (u - v) (Real.sqrt (η * (K₁ + K₂))) := by
  obtain ⟨a, ha, han⟩ := hu
  obtain ⟨b, hb, hbn⟩ := hv
  have hK := (norm_sub_le a b).trans (add_le_add han hbn)
  have hη := (norm_nonneg _).trans hNorm
  obtain ⟨z, hz, hzn⟩ := powerMidpoint hG (show (0 : ℝ) ≤ 2*p by positivity)
    ((powerZero G _ _).mpr rfl) (graphSub ha hb)
  rw [show (0 + 2*p)/2 = p by ring] at hz
  refine ⟨z, hz, (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_⟩
  rw [Real.sq_sqrt (mul_nonneg hη ((norm_nonneg _).trans hK))]
  exact hzn.trans (mul_le_mul hNorm hK (norm_nonneg _) hη)

/-- The same-coordinate unrotated column must lie in both true-energy
domains. Transport supplies the higher powers of the rotated columns,
with the final spectrum on the forward difference and the stopped
spectrum on the reverse difference. -/
theorem two_face_graph_difference_bound {stop final : Spectrum x.H}
    (hs : stop.nonnegative) (hf : final.nonnegative) {U : Unitary x.H x.H}
    (hU : Transported stop final U) {p η K : ℝ} (hp : 0 ≤ p) (v : x.H.E)
    (hNorm : ‖U v - v‖ ≤ η)
    (hStop : stop.graphBound (2*p) v K) (hFinal : final.graphBound (2*p) v K) :
    final.graphBound p (U v - v) (Real.sqrt (η * (K + K))) ∧
    stop.graphBound p (U.symm v - v) (Real.sqrt (η * (K + K))) := by
  have hForward := (transportBound hU (2*p) v K).mp hStop
  have hReverse : stop.graphBound (2*p) (U.symm v) K :=
    (transportBound hU (2*p) (U.symm v) K).mpr (by simpa only [U.apply_symm_apply] using hFinal)
  exact ⟨graph_difference_bound hf hp hNorm hForward hFinal,
    graph_difference_bound hs hp ((reverse_difference_norm U v).trans_le hNorm) hReverse hStop⟩

private theorem graph_budget {R : ℝ} (hR : 2 ≤ R) (m d : ℕ) :
    Real.sqrt ((4 * (R^(2*m+d+3))⁻¹) * (R^d + R^d)) ≤ (R^m)⁻¹ := by
  have hPos : 0 < R := by linarith
  have hb : 8 ≤ R^3 := by
    simpa only [show (2 : ℝ)^3 = 8 by norm_num] using
      (pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hR 3)
  have hOne : 8 * (R^3)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact hb
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity)]
  calc
    _ = (8 * (R^3)⁻¹) * ((R^m)⁻¹)^2 := by
      rw [pow_add, pow_add, pow_mul]
      field_simp
      ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne (sq_nonneg ((R^m)⁻¹))

end Graphs

section Families

variable {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  (A : Inputs E f) (P : PlacementInputs A M T)
  {ι : ℝ → Type*} (col : ∀ R, ι R → x.H.E)

/-- The two rapid bounds are uniform over every supplied column at a
scale. Forward, reversed-path and disturbed families can be supplied
independently, each with its own actual tail and remainder estimates. -/
theorem installed_rapid_graphs {stop final : Spectrum x.H}
    (hs : stop.nonnegative) (hf : final.nonnegative)
    (hTransport : Transported stop final (relative f)) {q : ℝ} (hq : 0 ≤ q)
    (hTail : ∀ k : ℕ, ∀ᶠ R in atTop, ∀ z : ι R, ∀ s : Finset ℕ,
      ∑ j ∈ s, ‖tail A T j (f.occupied (col R z))‖ ^ 2 ≤ ((R^k)⁻¹)^2)
    (hRemainder : ∀ k : ℕ, ∀ᶠ R in atTop, ∀ z : ι R,
      ‖col R z - P.oldImage.image (col R z)‖ ≤ (R^k)⁻¹)
    (hHigher : ∃ d : ℕ, ∀ᶠ R in atTop, ∀ z : ι R,
      stop.graphBound (2*q) (col R z) (R^d) ∧ final.graphBound (2*q) (col R z) (R^d))
    (m : ℕ) :
    ∀ᶠ R in atTop, ∀ z : ι R,
      final.graphBound q (relative f (col R z) - col R z) (R^m)⁻¹ ∧
      stop.graphBound q ((relative f).symm (col R z) - col R z) (R^m)⁻¹ := by
  obtain ⟨d, hd⟩ := hHigher
  let k := 2*m+d+3
  filter_upwards [eventually_ge_atTop (2 : ℝ), hTail k, hRemainder k, hd] with R hR hT hRem hD
  intro z
  have hPos : 0 < R := by linarith
  have h := (installed_full_column_tail A P (col R z) (ε := (R^k)⁻¹)
    (by positivity) (hT z)).1
  have hn : ‖relative f (col R z) - col R z‖ ≤ 4*(R^k)⁻¹ :=
    h.trans (by linarith only [hRem z])
  obtain ⟨hF, hS⟩ := two_face_graph_difference_bound hs hf hTransport hq _ hn (hD z).1 (hD z).2
  have hh := graph_budget hR m d
  obtain ⟨a, ha, han⟩ := hF
  obtain ⟨b, hb, hbn⟩ := hS
  exact ⟨⟨a, ha, han.trans hh⟩, ⟨b, hb, hbn.trans hh⟩⟩

end Families

section Occupied

variable {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  (A : Inputs E f) (P : PlacementInputs A M T)

/-- The literal Volume V protected interval for the selected pulse. -/
def protectedDates (B : QG.Canonical.BH.System w f J F) (i : Bool) (δ R : ℝ) : Set ℝ :=
  Set.Icc (QG.Canonical.BH.startTime B R - 2)
    ((QG.Canonical.BH.sourceEnd B.pair i - δ)*R^3)

/-- One input from either actual pulse at a protected date, over the
entire occupied unit ball. The lower bound supplies the original
occupation witness used by its installed path. -/
structure OccupiedDate (O : QG.Canonical.BH.Occupation B) (δ R : ℝ) where
  pulse : Bool
  scale : O.first ≤ R
  date : ℝ
  inDates : date ∈ protectedDates B pulse δ R
  input : Letters.E
  unitBall : ‖input‖ ≤ 1

def occupiedJet (O : QG.Canonical.BH.Occupation B) (n : ℕ) {δ R : ℝ}
    (z : OccupiedDate O δ R) : x.H.E :=
  iteratedDeriv n (fun t => f.stopped.symm ((O.cols z.pulse R z.scale).atTime t z.input)) z.date

theorem occupiedJet_zero (O : QG.Canonical.BH.Occupation B) {δ R : ℝ}
    (z : OccupiedDate O δ R) :
    occupiedJet O 0 z = f.stopped.symm (QG.Canonical.BH.IdleLaw.actualAt O z.pulse z.scale z.date z.input) := by
  rw [occupiedJet, iteratedDeriv_zero]
  rfl

/-- The exact physical inverse comparison used by the early occupied
test, retaining the size of the old-image omission on the same input. -/
theorem occupied_inverse_tail_bound (O : QG.Canonical.BH.Occupation B) {δ R : ℝ}
    (z : OccupiedDate O δ R) {ε : ℝ} (hε : 0 ≤ ε)
    (hTail : ∀ s : Finset ℕ, ∑ j ∈ s, ‖tail A T j (f.occupied (occupiedJet O 0 z))‖ ^ 2 ≤ ε ^ 2) :
    let u := QG.Canonical.BH.IdleLaw.actualAt O z.pulse z.scale z.date z.input
    ‖ordinary x u - f.stopped.symm u‖ ≤
      2 * ε + 2 * ‖f.stopped.symm u - P.oldImage.image (f.stopped.symm u)‖ := by
  have h := (installed_full_column_tail A P (occupiedJet O 0 z) hε hTail).1
  rw [occupiedJet_zero] at h
  simpa only [relative, LinearIsometryEquiv.trans_apply, f.stopped.apply_symm_apply, ordinary] using h

/-- The joint two-pulse consumer on the actual stopped column and each
fixed time derivative, with separate physical suppliers for the
activation tail, old-image omission and higher true-energy powers. -/
theorem occupied_rapid_graphs (O : QG.Canonical.BH.Occupation B) (n : ℕ)
    {δ : ℝ} {stop final : Spectrum x.H} (hs : stop.nonnegative) (hf : final.nonnegative)
    (hTransport : Transported stop final (relative f)) {q : ℝ} (hq : 0 ≤ q)
    (hTail : ∀ k : ℕ, ∀ᶠ R in atTop, ∀ z : OccupiedDate O δ R, ∀ s : Finset ℕ,
      ∑ j ∈ s, ‖tail A T j (f.occupied (occupiedJet O n z))‖ ^ 2 ≤ ((R^k)⁻¹)^2)
    (hRemainder : ∀ k : ℕ, ∀ᶠ R in atTop, ∀ z : OccupiedDate O δ R,
      ‖occupiedJet O n z - P.oldImage.image (occupiedJet O n z)‖ ≤ (R^k)⁻¹)
    (hHigher : ∃ d : ℕ, ∀ᶠ R in atTop, ∀ z : OccupiedDate O δ R,
      stop.graphBound (2*q) (occupiedJet O n z) (R^d) ∧
        final.graphBound (2*q) (occupiedJet O n z) (R^d))
    (m : ℕ) :
    ∀ᶠ R in atTop, ∀ z : OccupiedDate O δ R,
      let v := occupiedJet O n z
      final.graphBound q (relative f v - v) (R^m)⁻¹ ∧
      stop.graphBound q ((relative f).symm v - v) (R^m)⁻¹ :=
  installed_rapid_graphs A P (fun _ z => occupiedJet O n z) hs hf hTransport hq hTail hRemainder
    hHigher m

private theorem iteratedDeriv_continuous_map (L : x.H.E →L[ℝ] x.H.E)
    {u : ℝ → x.H.E} (hu : ContDiff ℝ ∞ u) (n : ℕ) :
    iteratedDeriv n (fun t => L (u t)) = fun t => L (iteratedDeriv n u t) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext t
    have hd := (hu.of_le (show (n + 1 : ℕ) ≤ ∞ by exact_mod_cast le_top)).differentiable_iteratedDeriv' n t
    exact (L.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv

/-- On a smooth comparison, the successive derivatives of either relative
difference are precisely the same relative differences on its jets. -/
theorem iteratedDeriv_difference (U : Unitary x.H x.H)
    {u : ℝ → x.H.E} (hu : ContDiff ℝ ∞ u) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s => U (u s) - u s) t = U (iteratedDeriv n u t) - iteratedDeriv n u t := by
  exact congrFun (iteratedDeriv_continuous_map ((unitaryOp U - 1).restrictScalars ℝ) hu n) t

end Occupied

section Return

variable {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  (A : Inputs E f) (P : PlacementInputs A M T)

/-- The returned column is formed by the successful labels first, then
the complement and incident-vacuum test in the return coordinates.
Its old summand needs zero activation tail, and its remaining summand
needs the actual clock and emission exclusions. -/
theorem tested_return_fixed {K : Hilbert}
    (success : Op K) (returnAfterSuccess : K.E →L[ℂ] x.H.E)
    (hSupport : ∀ z : K.E, ∃ old rest : x.H.E,
      returnAfterSuccess (success z) = old + rest ∧
      P.oldImage.image old = old ∧ (∀ j, tail A T j (f.occupied old) = 0) ∧
      (∀ j, Q A j (f.occupied rest) = 0 ∧ (image A j).adjoint (f.occupied rest) = 0) ∧
      (∀ k j, E.source.level k j rest = 0) ∧
      (∀ k j, (RadialEmissionBank.physicalLevels S true).level k j rest = 0)) (z : K.E) :
    relative f (returnAfterSuccess (success z)) = returnAfterSuccess (success z) ∧
    (relative f).symm (returnAfterSuccess (success z)) = returnAfterSuccess (success z) := by
  obtain ⟨old, rest, hr, hi, ht, hclock, hsource, htarget⟩ := hSupport z
  have ho := installed_supported_old_image_fixed A P hi ht
  have hc := installed_complement_fixed A P hclock hsource htarget
  rw [hr, map_add, map_add, ho.1, ho.2, hc.1, hc.2]
  exact ⟨rfl, rfl⟩

/-- Taking adjoints of the tested return identity gives equality of the
successful analyses on arbitrary inputs. -/
theorem tested_analysis_fixed {K : Hilbert} (U : Unitary x.H x.H)
    (success : Op K) (returnAfterSuccess : K.E →L[ℂ] x.H.E)
    (hReturn : ∀ z, U (returnAfterSuccess (success z)) = returnAfterSuccess (success z)) :
    (returnAfterSuccess.comp success).adjoint.comp (unitaryOp U).adjoint =
      (returnAfterSuccess.comp success).adjoint := by
  let ret := returnAfterSuccess.comp success
  have h : (unitaryOp U).comp ret = ret := by
    ext z
    exact hReturn z
  simpa only [ContinuousLinearMap.adjoint_comp, ret] using
    congrArg (fun op : K.E →L[ℂ] x.H.E => op.adjoint) h

end Return

end QG.Scalar.Microscopic.ProtectedColumns
