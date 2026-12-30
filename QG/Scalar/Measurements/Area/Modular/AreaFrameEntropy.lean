import QG.Scalar.Measurements.Area.Modular.AreaFrameDisplacement
import QG.Witness.Frames
import QG.Scalar.BlackHoles.Records.Memory.Algebra

/-! Entropy of a displaced ground on each original physical frame. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Recognition QG.Witness
open QG.Scalar.Records (pairWith_adjoint swapLegs)
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory

open private mem_generated_of_mem from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

private theorem split_left_mul {K R H : Hilbert} (J : Split K R H) (A B : Op K) :
    J.left.pull (A * B) = J.left.pull A * J.left.pull B := by
  apply onTotal (pairTotal J)
  rintro ⟨u,v⟩
  simp only [J.first, mul_apply_eq_comp]

private theorem split_left_unitary_of_mem {K R H : Hilbert} (J : Split K R H)
    (o : H.E) (ho : ‖o‖ = 1) (U : Unitary H H)
    (hU : unitaryOp U ∈ Set.range J.left.pull) :
    ∃ V : Unitary K K, J.left.pull (unitaryOp V) = unitaryOp U ∧
      ∀ T, J.left.pull (pullOp V T) = pullOp U (J.left.pull T) := by
  obtain ⟨A, hA⟩ := hU
  have hη : ∃ η : R.E, η ≠ 0 := by
    by_contra! h
    have hone : (1 : Op H) = 0 := by
      apply onTotal (pairTotal J)
      rintro ⟨u, v⟩
      change J.pair u v = 0
      rw [h v]
      exact (pairWith (swapLegs J) u).map_zero
    have hz : o = 0 := DFunLike.congr_fun hone o
    simp [hz] at ho
  obtain ⟨η, hη⟩ := hη
  have hinj : Function.Injective J.left.pull := by
    intro B D hBD
    apply ContinuousLinearMap.ext
    intro v
    have h := DFunLike.congr_fun hBD (J.pair v η)
    rw [J.first, J.first] at h
    have hk := congrArg (fun u => (pairWith J η).adjoint u) h
    rw [pairWith_adjoint, pairWith_adjoint] at hk
    exact smul_right_injective K.E (inner_self_ne_zero.mpr hη) hk
  have hStar : J.left.pull A.adjoint = unitaryOp U.symm := by
    rw [pullAdjoint, hA]
    exact U.adjoint_eq_symm
  have h₁ : A.adjoint.comp A = 1 := by
    change A.adjoint * A = 1
    apply hinj
    rw [split_left_mul, hStar, hA, J.left.total]
    ext u
    exact U.symm_apply_apply u
  have h₂ : A.comp A.adjoint = 1 := by
    change A * A.adjoint = 1
    apply hinj
    rw [split_left_mul, hStar, hA, J.left.total]
    ext u
    exact U.apply_symm_apply u
  let f : K.E →ₗᵢ[ℂ] K.E := ⟨A.toLinearMap,
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self A).2 h₁⟩
  let V : Unitary K K := LinearIsometryEquiv.ofSurjective f fun v =>
    ⟨A.adjoint v, DFunLike.congr_fun h₂ v⟩
  have hV : unitaryOp V = A := rfl
  have hl : J.left.pull (unitaryOp V.symm) = unitaryOp U.symm := by
    have he : (unitaryOp V).adjoint = unitaryOp V.symm := V.adjoint_eq_symm
    rw [← he, hV, hStar]
  exact ⟨V, hV ▸ hA, fun T => by
    rw [pullOp, split_left_mul, split_left_mul, hV, hl, hA, pullOp]⟩

private theorem vonNeumann_eq_inFrame {K : Hilbert} (U : Unitary K K)
    {ρ σ : State K} (h : SameState σ (inFrame U ρ)) : vonNeumann σ = vonNeumann ρ := by
  have carry {r s : State K} (V : Unitary K K) (hs : SameState s (inFrame V r)) :
      vonNeumann r ≤ vonNeumann s := by
    unfold vonNeumann
    refine iSup_le fun d => ?_
    have hd : Diagonalizes s (inFrame V d.val) := by
      refine ⟨fun T => ?_, fun i j hij => ?_⟩
      · rw [hs T, pushed, pushed, d.property.1]
      · exact (V.inner_map_map _ _).trans (d.property.2 i j hij)
    have hPreserve (i : ℕ) : wt (inFrame V d.val) i = wt d.val i := by
      simp only [wt, inFrame, Function.comp_apply, LinearIsometryEquiv.norm_map]
    have hLe := le_iSup (fun z : {z // Diagonalizes s z} =>
      ∑' i, ENNReal.ofReal (entropyWeight (wt z.val i))) ⟨inFrame V d.val, hd⟩
    simpa only [hPreserve] using hLe
  apply le_antisymm (carry U.symm ?_) (carry U h)
  intro T
  rw [pushed, h, pushed, cancelPull]

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics}

/-- On any witnessing physical frame, a displaced ground restriction has exactly
the same von Neumann entropy as the ground restriction, even when it is infinite. -/
theorem physicalFrames_displaced_vonNeumann (w : Field x) (B : FlatInverse e H I)
    (S : Set Species) {L : ℝ} (hL : 0 < L)
    (F : Corners x.H (intervalAlgebra w B S L)) (hF : physicalFrames w B S L F)
    (Y : Profile) (hY : smoothList Y I.range) (hYS : chosen S Y)
    (ω ρ : State x.H) (hω : ∀ T, ω.read T = ev x.o T) (hρ : displaced w B L Y ρ)
    (o r : ∀ n, State (F.space n)) (ho : Restriction F ω o) (hr : Restriction F ρ r) :
    ∀ n, vonNeumann (r n) = vonNeumann (o n) := by
  intro n
  obtain ⟨V, hFin, hV, hJ⟩ := hF n
  obtain ⟨Z, hZ, hRead⟩ := intervalSpan_displaced_read w B V hFin hV hL Y hY hYS
  let U := w.W (dilate L (B.test Z))
  have hU : unitaryOp U ∈ Set.range (F.view n).left.pull := by
    rw [hJ]
    exact mem_generated_of_mem ⟨Z, hZ, rfl⟩
  obtain ⟨Un, _, hPull⟩ :=
    split_left_unitary_of_mem (F.view n) x.o (Cutoffs.vacuumNorm x.D) U hU
  apply vonNeumann_eq_inFrame Un
  intro T
  rw [hr n T, hρ, hRead _ (hJ ▸ Set.mem_range_self T), pushed, ho, hPull, hω]
  have h := (rotationInner U ((F.view n).left.pull T) x.o x.o).symm
  rw [rotationPull] at h
  exact h

end QG.Scalar.Laboratory
