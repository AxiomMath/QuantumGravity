import QG.Scalar.BlackHoles.Binding.Vacancies.BindingAssignedCopies
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFirstCopies
import QG.Spectral.Transport

/-! The physical binding unitary retains the canonical Fock symmetries. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Binding.BindingEquivariance

open BindingChainAssembly (Inputs completionData unitary)
open BindingPhysicalSource (MovingSymmetries commute_apply)

private theorem adjoint_intertwines_of_inner {H : Hilbert} (T : Op H) (R : H.E → H.E)
    (φ : ℂ → ℂ) (onto : Function.Surjective R)
    (inner : ∀ v w, ⟪R v, R w⟫_ℂ = φ ⟪v, w⟫_ℂ)
    (commutes : Function.Commute T R) : Function.Commute T.adjoint R := by
  intro v
  apply ext_inner_left ℂ
  intro z
  obtain ⟨w, rfl⟩ := onto z
  rw [T.adjoint_inner_right, commutes w, inner, inner, T.adjoint_inner_right]

private theorem adjoint_intertwines_of_selfAdjoint {H : Hilbert} (T P : Op H)
    (hP : IsSelfAdjoint P) (commutes : Function.Commute T P) : Function.Commute T.adjoint P := by
  have h : T * P = P * T := ContinuousLinearMap.ext commutes
  have he : T.adjoint * P = P * T.adjoint := by
    simpa only [star_mul, hP.star_eq, star_eq_adjoint] using congrArg star h.symm
  exact fun v => DFunLike.congr_fun he v

/-- Measurable momentum events determine the spatial translation characters
through the actual spatial momentum marginal of the joint charge. -/
theorem spatial_character_of_events {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) (U : Unitary H H)
    (momentum : ∀ E : Set Space3, MeasurableSet E →
      Function.Commute U (F.charge.P (Prod.snd ⁻¹' E))) (y : Space3) (v : H.E) :
    U (F.charge.bounded (character hbar (0, y)) v) = F.charge.bounded (character hbar (0, y)) (U v) := by
  let χ : Space3 → ℂ := fun z => character hbar (0, y) (0, z)
  have hχ : IsBoundedBorel χ := by
    obtain ⟨hm, C, hC⟩ := charBB hbar (0, y)
    exact ⟨hm.comp (measurable_const.prodMk measurable_id), C, fun z => hC (0, z)⟩
  have he : character hbar (0, y) = χ ∘ Prod.snd := by
    funext p
    simp [χ, character]
  have h : Transported (marginal F.charge measurable_snd).spectral
      (marginal F.charge measurable_snd).spectral U := momentum
  rw [he, ← marginalBounded F.charge measurable_snd hχ]
  exact transportBounded h hχ v

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b} {j : ℕ}
  {G : FixedCompression.Inputs p x j} (A : Inputs G)

/-- The fixed head commutes with each of the four ambient physical actions. -/
structure HeadActions (V : Op x.H) : Prop where
  momentum : ∀ E : Set Space3, MeasurableSet E →
    Function.Commute V (x.F.charge.P (Prod.snd ⁻¹' E))
  sign : Function.Commute V x.θ.boundary.symmetry.sign
  mate : Function.Commute V x.θ.boundary.symmetry.mate
  rotation : ∀ L : Lorentz, L.L (1, 0) = (1, 0) → Function.Commute V (x.F.boost L)

/-- The two chains exclude the vacuum, and the first head sum and head norm
force the head term to vanish there. -/
theorem fixes_vacuum : unitary A x.F.o = x.F.o := by
  have hf : G.fixed x.F.o = 0 := by
    have hs := BindingChainAssembly.first_head_sum A x.F.o
    simp only [A.firstIntertwining.vacuum] at hs
    exact hs.unique hasSum_zero
  have hv : A.head x.F.o = 0 := norm_eq_zero.mp (by rw [A.headNorm, hf, norm_zero])
  change A.head x.F.o + A.assigned.shift (A.first.shift.toContinuousLinearMap.adjoint x.F.o) = x.F.o
  rw [hv, A.first.adjoint_identityOutside x.F.o A.firstIntertwining.vacuum,
    A.assigned.shift_identityOutside x.F.o A.assignedIntertwining.vacuum, zero_add]

/-- The completed binding commutes with every measurable spatial charge event. -/
theorem momentum (h : HeadActions (x := x) A.head) (E : Set Space3) (hE : MeasurableSet E) :
    Function.Commute (unitary A) (x.F.charge.P (Prod.snd ⁻¹' E)) := by
  let P := x.F.charge.P (Prod.snd ⁻¹' E)
  let T := P.toLinearMap.toAddMonoidHom
  have hP : IsSelfAdjoint P := x.F.charge.symm _ (measurable_snd hE)
  exact BindingCompletion.unitary_intertwines (completionData A) T (h.momentum E hE)
    (adjoint_intertwines_of_selfAdjoint A.first.shift.toContinuousLinearMap P hP
      (A.first.shift_intertwines T P.continuous (A.firstIntertwining.momentum E hE)))
    (A.assigned.shift_intertwines T P.continuous (A.assignedIntertwining.momentum E hE))

private theorem isometric_action (T : x.H.E →+ x.H.E) (hT : Continuous T) (φ : ℂ → ℂ)
    (onto : Function.Surjective T) (inner : ∀ v w, ⟪T v, T w⟫_ℂ = φ ⟪v, w⟫_ℂ)
    (head : Function.Commute A.head T) (first : A.first.LocalIntertwining T)
    (assigned : A.assigned.LocalIntertwining T) : Function.Commute (unitary A) T :=
  BindingCompletion.unitary_intertwines (completionData A) T head
    (adjoint_intertwines_of_inner A.first.shift.toContinuousLinearMap T φ onto inner
      (A.first.shift_intertwines T hT first))
    (A.assigned.shift_intertwines T hT assigned)

/-- The canonical completion satisfies all the frozen equivariance fields once
its head and checked physical chains supply the corresponding actions. -/
theorem equivariant (h : HeadActions (x := x) A.head) :
    x.θ.boundary.symmetry.equivariant (unitary A) := by
  let M := x.θ.boundary.symmetry
  refine ⟨fixes_vacuum A, ?_, ?_, spatial_character_of_events x.F (unitary A) (momentum A h), ?_⟩
  · exact isometric_action A M.sign.toLinearEquiv.toLinearMap.toAddMonoidHom M.sign.continuous id
      M.sign.surjective M.sign.inner_map_map h.sign A.firstIntertwining.sign A.assignedIntertwining.sign
  · let T := RowMate.mateOp M
    exact isometric_action A T.toLinearMap.toAddMonoidHom T.continuous conj
      M.involutive.surjective M.anti h.mate A.firstIntertwining.mate A.assignedIntertwining.mate
  · intro L hL
    let R := x.F.boost L
    exact isometric_action A R.toLinearEquiv.toLinearMap.toAddMonoidHom R.continuous id R.surjective
      R.inner_map_map (h.rotation L hL) (A.firstIntertwining.rotation L hL)
      (A.assignedIntertwining.rotation L hL)

open private Active row_admitted refined_active refined_inactive restrictBin depthOrthogonal
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingAssignedCopies

variable (G) (S : MovingSymmetries G)

private theorem assigned_head_action (T : x.H.E →+ x.H.E) (hT : Continuous T)
    (commutes : ∀ a, Function.Commute (BindingHeadBins.projection G a) T)
    (active : ∀ a (h : Active (j := j) a) (u : BindingHeadBins.component G a),
      T (BindingVacancyCopies.assigned G S a 0 (row_admitted h) h.2 u) =
        BindingVacancyCopies.assigned G S a 0 (row_admitted h) h.2 (restrictBin G T commutes a u)) :
    Function.Commute (BindingAssignedCopies.head G S) T := by
  intro v
  symm
  apply BindingHeadCopies.head_intertwines G (depthOrthogonal G S 0) T T hT (restrictBin G T commutes)
    commutes (fun _ _ => rfl) ?_ v
  intro a u
  by_cases h : Active (j := j) a
  · rw [refined_active G S 0 _ h]
    exact active a h u
  · rw [refined_inactive G S 0 _ h, refined_inactive G S 0 _ h, map_zero]

/-- The installed physical head satisfies all four head covariance laws using
only the moving reserve symmetry laws used to build its actual copies. -/
theorem assigned_head_actions : HeadActions (x := x) (BindingAssignedCopies.head G S) where
  momentum E hE := by
    let W := (fun z : Space3 => (c.hbar / c.length) • z) ⁻¹' E
    have hm : MeasurableSet W := ((measurable_const (a := c.hbar / c.length)).smul measurable_id) hE
    rw [← BindingFirstCopies.momentum_cut_eq x E]
    exact assigned_head_action G S (RowMomentum.cut x W).toLinearMap.toAddMonoidHom
      (RowMomentum.cut x W).continuous (fun a => commute_apply (BindingPhysicalSource.bin_momentum G S a hm))
      (fun a h u => BindingPhysicalInsert.momentum (BindingVacancyCopies.assignedPlans a 0 (row_admitted h) h.2)
        (BindingPhysicalSource.assigned G S a (row_admitted h)) hm u)
  sign :=
    assigned_head_action G S x.θ.boundary.symmetry.sign.toLinearEquiv.toLinearMap.toAddMonoidHom
      x.θ.boundary.symmetry.sign.continuous (fun a => commute_apply (BindingPhysicalSource.bin_sign G S a))
      (fun a h u => BindingPhysicalInsert.sign (BindingVacancyCopies.assignedPlans a 0 (row_admitted h) h.2)
        (BindingPhysicalSource.assigned G S a (row_admitted h)) u)
  mate :=
    assigned_head_action G S (RowMate.mateOp x.θ.boundary.symmetry).toLinearMap.toAddMonoidHom
      (RowMate.mateOp x.θ.boundary.symmetry).continuous (BindingPhysicalSource.bin_mate G S)
      (fun a h u => BindingPhysicalInsert.mate (BindingVacancyCopies.assignedPlans a 0 (row_admitted h) h.2)
        (BindingPhysicalSource.assigned G S a (row_admitted h)) u)
  rotation L hL :=
    assigned_head_action G S (x.F.boost L).toLinearEquiv.toLinearMap.toAddMonoidHom
      (x.F.boost L).continuous (fun a => commute_apply (BindingPhysicalSource.bin_rotation G S a L hL))
      (fun a h u => BindingPhysicalInsert.rotation (BindingVacancyCopies.assignedPlans a 0 (row_admitted h) h.2)
        (BindingPhysicalSource.assigned G S a (row_admitted h)) L hL u)

end QG.Scalar.Binding.BindingEquivariance
