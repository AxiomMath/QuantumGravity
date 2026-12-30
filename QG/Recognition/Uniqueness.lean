import QG.Recognition.Total

/-! Theorem 1, fixed-kernel uniqueness. Only a fixed extension determines the additional
end translations. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Recognition
open ScalarModel

variable {hbar : ℝ}

theorem oldColumn (C : Continuum hbar) (w : Words) :
    C.column (old w) = C.D.S.column w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | disp z => exact congrArg (C.D.S.act (.disp z)) ih
    | wait t =>
      change C.V (-t, 0) (C.column (old w)) = _
      rw [C.time, ih, System.column]

variable {C D : Continuum hbar} {U : Unitary C.H D.H}

theorem transportExtended (hU : ∀ w, U (C.D.S.column w) = D.D.S.column w)
    (he : C.extended = D.extended) (v : Extended) :
    U (C.column v) = D.column v := by
  apply eqByTotal (continuumTotal D)
  intro w
  have hg : ⟪C.column (old w), C.column v⟫_ℂ = ⟪D.column (old w), D.column v⟫_ℂ :=
    congrFun (congrFun he (old w)) v
  rw [oldColumn, oldColumn] at hg
  rw [← hU, U.inner_map_map, hg, hU]

theorem intertwinesOfColumns (hU : ∀ w, U (C.D.S.column w) = D.D.S.column w) :
    Intertwines C D U := by
  refine ⟨hU [], ?_, ?_⟩
  · intro b v
    have h : (C.D.S.act b).trans U = U.trans (D.D.S.act b) := by
      apply unitaryOnTotal (continuumTotal C)
      intro w
      rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hU w]
      exact hU (b :: w)
    exact DFunLike.congr_fun h v
  · intro he a v
    have h : (C.V a).trans U = U.trans (D.V a) := by
      apply unitaryOnTotal (continuumTotal C)
      intro w
      have hw := transportExtended hU he (.inr a :: old w)
      rw [Continuum.column, Continuum.column, oldColumn, oldColumn] at hw
      rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hU w]
      exact hw
    exact DFunLike.congr_fun h v

theorem uniqueAtKernel (hbar : ℝ) : UniqueAtKernel hbar := by
  intro C D hk
  obtain ⟨U, hU⟩ := totalEquiv (continuumTotal C) (continuumTotal D) hk
  refine ⟨U, intertwinesOfColumns hU, ?_⟩
  intro V hV
  apply unitaryOnTotal (continuumTotal C)
  intro w
  rw [hU]
  induction w with
  | nil => exact hV.1
  | cons b w ih => rw [System.column, System.column, hV.2.1, ih]

end QG.Recognition
