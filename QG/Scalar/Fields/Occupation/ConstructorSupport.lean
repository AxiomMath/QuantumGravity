import QG.Scalar.Fields.Occupation.OccupiedSoftSlabs
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationColourMotion

/-! Support laws available at the bounded local constructors. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private occupied_soft_spectral_sum_fixes from QG.Scalar.Fields.Occupation.OccupiedSoftSlabs
open private outerDyadicBoundary_succ outerDyadicBoundary_pos
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDyadicSlabs
open private exp_fixed_of_apply_zero from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationColourMotion

variable {c : Constants} {x : Realized c}

/-- For a unitary, the literal identity off a projection implies the
two-sided unitary-difference sandwich. This uses the original carrier
and applies to the full three-colour occupied product as well. -/
theorem rareReturn_occupied_sandwich_of_complement_fixed {P : Op x.H}
    (hP : Body.project P) (U : Unitary x.H x.H)
    (hOff : ∀ u, P u = 0 → U u = u) :
    ∀ u, U u - u = P (U (P u) - P u) := by
  have hIdem (u : x.H.E) : P (P u) = P u := DFunLike.congr_fun hP.2 u
  have hComp (u : x.H.E) : P (u - P u) = 0 := by rw [map_sub, hIdem, sub_self]
  have hOrth {z : x.H.E} (hz : P z = 0) (w : x.H.E) : ⟪z,P w⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hP.1.adjoint_eq, hz, inner_zero_left]
  intro u
  let y := U (P u)
  let z := y - P y
  have hPz : P z = 0 := hComp y
  have hzy : ⟪z,y⟫_ℂ = 0 := by
    have h := U.inner_map_map z (P u)
    rw [hOff z hPz, hOrth hPz] at h
    exact h
  have hz : z = 0 := inner_self_eq_zero.mp (by
    change ⟪z,y-P y⟫_ℂ = 0
    rw [inner_sub_right, hzy, hOrth hPz, sub_self])
  have hPy : P y = y := (sub_eq_zero.mp hz).symm
  have hU := hOff (u-P u) (hComp u)
  rw [U.map_sub] at hU
  change U u-u = P (y-P u)
  rw [map_sub, hPy, hIdem]
  change U u-y = u-P u at hU
  calc
    U u-u = (U u-y) + (y-u) := by abel
    _ = y-P u := by rw [hU]; abel

/-- A boundary meets exactly the two adjoining slabs. This includes
the left side of the first boundary, where the initial slab has no
lower endpoint. -/
theorem rareReturn_conversion_boundary_split {b : ℝ} (hb : 0 < b) (j : ℕ) :
    rareReturn_outerDyadicBoundaryWindow b j =
      (rareReturn_outerDyadicBoundaryWindow b j ∩ rareReturn_outerDyadicSlab b j) ∪
      (rareReturn_outerDyadicBoundaryWindow b j ∩ rareReturn_outerDyadicSlab b (j+1)) := by
  ext e
  constructor
  · intro h
    have he := h
    change 4 * rareReturn_outerDyadicBoundary b j / 5 ≤ e ∧
      e ≤ 6 * rareReturn_outerDyadicBoundary b j / 5 at he
    by_cases hBelow : e < rareReturn_outerDyadicBoundary b j
    · apply Or.inl
      refine ⟨h, ?_⟩
      cases j with
      | zero => simpa [rareReturn_outerDyadicSlab, rareReturn_outerDyadicBoundary] using hBelow
      | succ k =>
        change rareReturn_outerDyadicBoundary b k ≤ e ∧ e < rareReturn_outerDyadicBoundary b (k+1)
        rw [outerDyadicBoundary_succ b k] at he
        exact ⟨by linarith [outerDyadicBoundary_pos hb k], hBelow⟩
    · apply Or.inr
      refine ⟨h, ?_⟩
      change rareReturn_outerDyadicBoundary b j ≤ e ∧ e < rareReturn_outerDyadicBoundary b (j+1)
      rw [outerDyadicBoundary_succ b j]
      exact ⟨le_of_not_gt hBelow, by linarith [outerDyadicBoundary_pos hb j]⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1

/-- On the original boundary, the diagonal compression is the sum of
the two adjacent diagonal pieces. Thus a single full-boundary generator
kernel supplies both signed groups. -/
def conversionBoundaryDiagonal (E : Spectrum x.H) (b : ℝ) (j : ℕ)
    (K : Op x.H) : Op x.H :=
  let J := rareReturn_outerDyadicBoundaryWindow b j
  let P := E.P (J ∩ rareReturn_outerDyadicSlab b j)
  let Q := E.P (J ∩ rareReturn_outerDyadicSlab b (j+1))
  P * K * P + Q * K * Q

/-- Apply the actual bounded boundary assembly using its full local
kernel and the two diagonal compressions of the same generator. The
result retains the signed, ordered boundary difference readback. -/
theorem rareReturn_conversion_soft_boundary_construct (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {a b : ℝ} (hb : 0 < b)
    (K : ℕ → Op x.H) (hK : ∀ j, IsSelfAdjoint (K j))
    (hKernel : ∀ j v, OccupiedSoftColumn c S a v →
      x.F.energy.P (rareReturn_outerDyadicBoundaryWindow b j) v = v →
      x.F.energy.P (rareReturn_outerDyadicBoundaryWindow b j) (K j v) = 0)
    (t : ℝ) :
    let E := x.F.energy
    let J := rareReturn_outerDyadicBoundaryWindow b
    let A (j : ℕ) := E.P (J j) * K j * E.P (J j)
    let Ad (j : ℕ) := conversionBoundaryDiagonal E b j (K j)
    ∃ C : Unitary x.H x.H,
      (∀ v, HasSum (fun j =>
        let u := E.P (J j) v
        exp ((-t) • (Complex.I • Ad j)) (exp (t • (Complex.I • A j)) u) - u) (C v-v)) ∧
      ∀ v, OccupiedSoftColumn c S a v → C v = v ∧ C.symm v = v := by
  intro E J A Ad
  obtain ⟨hJ, hJd, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hb
  obtain ⟨hI, _, _, _⟩ := rareReturn_outerDyadicSlab_laws hb
  have hAd (j : ℕ) : IsSelfAdjoint (Ad j) := by
    have h₀ : IsSelfAdjoint (E.P (J j ∩ rareReturn_outerDyadicSlab b j)) :=
      E.symm _ ((hJ j).inter (hI j))
    have h₁ : IsSelfAdjoint (E.P (J j ∩ rareReturn_outerDyadicSlab b (j+1))) :=
      E.symm _ ((hJ j).inter (hI (j+1)))
    change IsSelfAdjoint (E.P (J j ∩ rareReturn_outerDyadicSlab b j) * K j *
      E.P (J j ∩ rareReturn_outerDyadicSlab b j) +
      E.P (J j ∩ rareReturn_outerDyadicSlab b (j+1)) * K j *
      E.P (J j ∩ rareReturn_outerDyadicSlab b (j+1)))
    unfold IsSelfAdjoint
    simp only [star_add, star_mul, h₀.star_eq, h₁.star_eq, (hK j).star_eq, mul_assoc]
  obtain ⟨C, _, _, hC⟩ := rareReturn_outer_boundary_stone E J hJ hJd K Ad hK hAd t
  have hSandwich (j : ℕ) : E.P (J j) * Ad j * E.P (J j) = Ad j := by
    let I := rareReturn_outerDyadicSlab b
    have hIn (i : ℕ) : E.P (J j) * E.P (J j ∩ I i) = E.P (J j ∩ I i) := by
      rw [← E.inter _ _ (hJ j) ((hJ j).inter (hI i)), inter_eq_right.mpr inter_subset_left]
    have hIn' (i : ℕ) : E.P (J j ∩ I i) * E.P (J j) = E.P (J j ∩ I i) := by
      rw [← E.inter _ _ ((hJ j).inter (hI i)) (hJ j), inter_eq_left.mpr inter_subset_left]
    change E.P (J j) * (E.P (J j ∩ I j) * K j * E.P (J j ∩ I j) +
      E.P (J j ∩ I (j+1)) * K j * E.P (J j ∩ I (j+1))) * E.P (J j) = _
    simp only [mul_add, add_mul, mul_assoc, hIn']
    rw [← mul_assoc (E.P (J j)) (E.P (J j ∩ I j)), hIn,
      ← mul_assoc (E.P (J j)) (E.P (J j ∩ I (j+1))), hIn]
    rfl
  have hRead (v : x.H.E) : HasSum (fun j =>
      let u := E.P (J j) v
      exp ((-t) • (Complex.I • Ad j)) (exp (t • (Complex.I • A j)) u) - u) (C v-v) := by
    simpa only [hSandwich, A] using hC v
  refine ⟨C, hRead, fun v hv => ?_⟩
  have hTerm (j : ℕ) :
      let u := E.P (J j) v
      exp ((-t) • (Complex.I • Ad j)) (exp (t • (Complex.I • A j)) u) - u = 0 := by
    let I := rareReturn_outerDyadicSlab b
    let u := E.P (J j) v
    change exp ((-t) • (Complex.I • Ad j)) (exp (t • (Complex.I • A j)) u) - u = 0
    have hu := hv.energyProjection S hF (hJ j)
    have hFixU : E.P (J j) u = u :=
      outer_projection_of_subset E (hJ j) (hJ j) Subset.rfl v
    have hAZero : A j u = 0 := by
      change E.P (J j) (K j (E.P (J j) u)) = 0
      rw [hFixU]
      exact hKernel j u hu hFixU
    have hPiece (i : ℕ) : E.P (J j ∩ I i) (K j (E.P (J j ∩ I i) u)) = 0 := by
      have hMeas : MeasurableSet (J j ∩ I i) := (hJ j).inter (hI i)
      have hComm : E.P (J j ∩ I i) * E.P (J j) = E.P (J j ∩ I i) := by
        rw [← E.inter _ _ hMeas (hJ j), inter_eq_left.mpr inter_subset_left]
      have hZero := hKernel j _ (hu.energyProjection S hF hMeas)
        (outer_projection_of_subset E hMeas (hJ j) inter_subset_left u)
      calc
        _ = (E.P (J j ∩ I i) * E.P (J j)) (K j (E.P (J j ∩ I i) u)) :=
          congrArg (fun T : Op x.H => T (K j (E.P (J j ∩ I i) u))) hComm.symm
        _ = 0 := by
          change E.P (J j ∩ I i) (E.P (J j) (K j (E.P (J j ∩ I i) u))) = 0
          rw [hZero, map_zero]
    have hAdZero : Ad j u = 0 := by
      change E.P (J j ∩ I j) (K j (E.P (J j ∩ I j) u)) +
        E.P (J j ∩ I (j+1)) (K j (E.P (J j ∩ I (j+1)) u)) = 0
      rw [hPiece j, hPiece (j+1), zero_add]
    have hFullExp := exp_fixed_of_apply_zero (t • (Complex.I • A j)) u (by
      simp only [smul_apply, hAZero, smul_zero])
    have hDiagExp := exp_fixed_of_apply_zero ((-t) • (Complex.I • Ad j)) u (by
      simp only [smul_apply, hAdZero, smul_zero])
    rw [hFullExp, hDiagExp, sub_self]
  have hs := hRead v
  simp only [hTerm] at hs
  have hFix := sub_eq_zero.mp (hs.unique hasSum_zero)
  exact ⟨hFix, C.symm_apply_eq.mpr hFix.symm⟩

/-- Construct the corrected conversion factor from its bounded slab
and full-boundary readbacks. The full-boundary readback alone controls
both signed boundary groups. -/
theorem rareReturn_conversion_soft_bounded_construct (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {a b : ℝ} (hb : 0 < b)
    (K L : ℕ → Op x.H) (hK : ∀ j, IsSelfAdjoint (K j)) (hL : ∀ j, IsSelfAdjoint (L j))
    (hSlab : ∀ j v, OccupiedSoftColumn c S a v →
      x.F.energy.P (rareReturn_outerDyadicSlab b j) v = v →
      x.F.energy.P (rareReturn_outerDyadicSlab b j) (K j v) = 0)
    (hBoundary : ∀ j v, OccupiedSoftColumn c S a v →
      x.F.energy.P (rareReturn_outerDyadicBoundaryWindow b j) v = v →
      x.F.energy.P (rareReturn_outerDyadicBoundaryWindow b j) (L j v) = 0)
    (t : ℝ) :
    let E := x.F.energy
    let I := rareReturn_outerDyadicSlab b
    ∃ (G : Spectrum x.H) (U : ℝ → Unitary x.H x.H) (C : Unitary x.H x.H), Stone G U ∧
      (∀ j v, E.P (I j) v = v → Graph G.operator v ((E.P (I j) * K j * E.P (I j)) v)) ∧
      ∀ v, OccupiedSoftColumn c S a v →
        (C.trans (U t)) v = v ∧ (C.trans (U t)).symm v = v := by
  intro E I
  obtain ⟨hI,hDisj,hCover,_⟩ := rareReturn_outerDyadicSlab_laws hb
  obtain ⟨G,U,hStone,_,_,hRead⟩ := rareReturn_outer_slab_stone E I hI hDisj hCover K hK
  obtain ⟨C,_,hCFix⟩ := rareReturn_conversion_soft_boundary_construct S hF hb L hL hBoundary t
  refine ⟨G,U,C,hStone,hRead,fun v hv => ?_⟩
  have hUSum := occupied_soft_spectral_sum_fixes (U t) I hI hDisj v fun j => by
    let w := E.P (I j) v
    have hProj : E.P (I j) w = w :=
      outer_projection_of_subset E (hI j) (hI j) Subset.rfl v
    have hCol : (E.P (I j) * K j * E.P (I j)) w = 0 := by
      change E.P (I j) (K j (E.P (I j) w)) = 0
      rw [hProj]
      exact hSlab j w (hv.energyProjection S hF (hI j)) hProj
    have hZero : Graph G.operator w 0 := hCol ▸ hRead j w hProj
    exact (rareReturn_outer_stone_fixes_kernel hStone hZero t).1
  change (⋃ j, I j) = univ at hCover
  rw [hCover, E.unit, one_apply_eq_self] at hUSum
  have hFix : (C.trans (U t)) v = v := (congrArg (U t) (hCFix v hv).1).trans hUSum
  exact ⟨hFix,(C.trans (U t)).symm_apply_eq.mpr hFix.symm⟩

end QG.Scalar.Fields
