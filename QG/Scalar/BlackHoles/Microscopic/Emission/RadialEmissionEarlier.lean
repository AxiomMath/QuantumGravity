import QG.Scalar.BlackHoles.Microscopic.Emission.RadialEmissionLevels

/-! Compatibility of the radial levels with the installed binding and
moving chains. The only support inputs here are the actual heads and
the earlier placement. -/

noncomputable section

open Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.Canonical
open QG.Canonical.BindingRanges QG.Scalar.Binding
open scoped InnerProductSpace

namespace QG.Scalar.Microscopic.RadialEmissionBank

private theorem projection_eq_zero_of_inner {H : Hilbert} {P : Op H}
    (hP : IsSelfAdjoint P) {v : H.E} (h : ∀ w, ⟪P w, v⟫_ℂ = 0) : P v = 0 := by
  apply ext_inner_left ℂ
  intro w
  rw [inner_zero_right, ← P.adjoint_inner_left, hP.adjoint_eq]
  exact h w

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {f : Factors x} {M : Body.Assignment f p}
  {Q : ℕ → Op x.H} {O : LateRanges.OldImage M Q}
  {D₀ second : ℕ → Op x.H} {L : LaterVacancies f D₀ second}

/-- The installed fixed and occupied heads are the only additional orthogonality premises
once the frozen vacancy separation is available. -/
theorem earlier_fixed_of_reads (D : Binding M) (E : Moving O)
    (B : Compatible D E L) {out : Bool} {j : ℕ} {v : x.H.E}
    (hv : (L.patch out j).reads v) (hFixed : M.fixed v = 0)
    (hOld : ∀ l, pullOp f.occupied (Q l) v = 0)
    (hLate : ∀ l, Q l v = 0) : f.binding v = v ∧ f.occupied v = v := by
  constructor
  · apply D.identityOutside
    · intro d m
      cases d with
      | zero =>
        rw [D.firstHead]
        have h := DFunLike.congr_fun (D.compression.fixedBelow m) v
        change D.compression.fixed m (M.fixed v) = D.compression.fixed m v at h
        simpa only [hFixed, map_zero] using h.symm
      | succ d =>
        exact projection_eq_zero_of_inner (D.firstChain.projection (d + 1) m).1
          (fun w => VacancyPatchBanks.inner_eq_zero_of_apart x _ _
            (B.laterFirstApart m d out j) (D.firstWave m d w) hv)
    · rintro d ⟨m, i⟩
      exact projection_eq_zero_of_inner (D.assignedChain.projection d (m, i)).1
        (fun w => VacancyPatchBanks.inner_eq_zero_of_apart x _ _
          (B.laterAssignedApart i m d out j) (D.assignedWave m i d w) hv)
  · apply E.identityOutside
    · intro d l
      cases d with
      | zero => exact (E.oldHead l).symm ▸ hOld l
      | succ d =>
        exact projection_eq_zero_of_inner (E.oldChain.projection (d + 1) l).1
          (fun w => VacancyPatchBanks.inner_eq_zero_of_apart x _ _
            (B.laterMovingApart (.oldCopy l d) out j) (E.oldWave l d w) hv)
    · intro d l
      cases d with
      | zero => exact E.lateHead.symm ▸ hLate l
      | succ d =>
        exact projection_eq_zero_of_inner (E.lateChain.projection (d + 1) l).1
          (fun w => VacancyPatchBanks.inner_eq_zero_of_apart x _ _
            (B.laterMovingApart (.lateCopy l d) out j) (E.lateWave l d w) hv)

/-- The physical radial copies are fixed by each earlier factor once
the placed range and the actual occupied heads have the required
support. The hypothesis on the placement remains at the exact vector. -/
theorem level_earlier_fixed (S : Sources) (D : Binding M) (E : Moving O)
    (B : Compatible D E L) (hL : ∀ out j, L.patch out j = EmissionBanks.patch x (out, j))
    (out : Bool) (d j : ℕ) (v : x.H.E)
    (hPlace : f.placement ((levels x S out).level d j v) = (levels x S out).level d j v)
    (hFixed : M.fixed ((levels x S out).level d j v) = 0)
    (hOld : ∀ l, pullOp f.occupied (Q l) ((levels x S out).level d j v) = 0)
    (hLate : ∀ l, Q l ((levels x S out).level d j v) = 0) :
    ∀ U ∈ [f.placement, f.binding, f.occupied], U ((levels x S out).level d j v) =
      (levels x S out).level d j v := by
  have hRead := EmissionBanks.patch_reads_of_depth x (out, j) d (level_reads x S out d j v)
  have h := earlier_fixed_of_reads D E B ((hL out j).symm ▸ hRead) hFixed hOld hLate
  intro U hU
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl | rfl
  · exact hPlace
  · exact h.1
  · exact h.2

end QG.Scalar.Microscopic.RadialEmissionBank
