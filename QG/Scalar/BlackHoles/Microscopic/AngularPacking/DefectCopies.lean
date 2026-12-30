import QG.Scalar.BlackHoles.Binding.Vacancies.BindingCompletion
import QG.Scalar.Fields.Energy.Traces.RoundedResidual

/-! Volume V, `sp:V:bothwaves` and `sp:V:placement` and `sp:V:last-two`. The common-wave
contraction is completed at the defect head, and the whole enclosure is moved to the second
reserve. -/

noncomputable section

open ContinuousLinearMap QG.ScalarModel
open scoped InnerProductSpace

namespace QG.Scalar.Microscopic

variable {H : Hilbert}

/-- `admitted` is the supported post-test contraction. `reserve` is
the first vacancy embedding, at ordinary price `8r` in the application. -/
structure DefectData (H : Hilbert) where
  source : Op H
  sourceProjection : IsStarProjection source
  admitted : Op H
  supported : admitted * source = admitted
  contraction : ‖admitted‖ ≤ 1
  reserve : Op H
  reserveSource : reserve.adjoint * reserve = source
  apart : admitted.adjoint * reserve = 0

namespace DefectData

variable (D : DefectData H)

theorem admitted_norm (v : H.E) : ‖D.admitted v‖ ≤ ‖D.source v‖ := by
  rw [← DFunLike.congr_fun D.supported v]
  exact (D.admitted.le_opNorm (D.source v)).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right D.contraction (norm_nonneg _))

theorem adjoint_mul_le : D.admitted.adjoint * D.admitted ≤ D.source := by
  apply ContinuousLinearMap.le_def.mpr
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro v
  have hs : ⟪D.source v, v⟫_ℂ = ⟪D.source v, D.source v⟫_ℂ := by
    calc
      _ = ⟪D.source (D.source v), v⟫_ℂ :=
        congrArg (fun w : H.E => ⟪w, v⟫_ℂ)
          (DFunLike.congr_fun D.sourceProjection.isIdempotentElem v).symm
      _ = _ := by
        simpa only [D.sourceProjection.isSelfAdjoint.adjoint_eq] using
          D.source.adjoint_inner_left v (D.source v)
  have ha : ⟪(D.admitted.adjoint * D.admitted) v, v⟫_ℂ =
      ⟪D.admitted v, D.admitted v⟫_ℂ := by
    change ⟪D.admitted.adjoint (D.admitted v), v⟫_ℂ = _
    rw [D.admitted.adjoint_inner_left]
  rw [sub_apply, inner_sub_left, hs, ha]
  have hs' (u : H.E) : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K u
  rw [hs', hs', ← Complex.ofReal_sub]
  change ((Complex.ofReal (‖D.source v‖ ^ 2 - ‖D.admitted v‖ ^ 2)).re : ℂ) = _ ∧ _
  simp only [Complex.ofReal_re]
  exact ⟨True.intro, sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (D.admitted_norm v) 2)⟩

/-- The square root is taken on the projected entrance, so it is zero on
its perpendicular complement. -/
def root : Op H := Fields.roundedResidual D.source D.admitted

theorem root_nonnegative : 0 ≤ D.root := Fields.roundedResidual_nonnegative _ _

theorem root_sq : D.root * D.root = D.source - D.admitted.adjoint * D.admitted :=
  Fields.roundedResidual_sq _ _ D.adjoint_mul_le

theorem root_supported : D.root * D.source = D.root ∧ D.source * D.root = D.root :=
  Fields.roundedResidual_projection _ _ D.sourceProjection.isSelfAdjoint
    D.sourceProjection.isIdempotentElem D.supported D.adjoint_mul_le

/-- The common physical contraction plus its omitted norm in the 8r vacancy. -/
def second : Op H := D.admitted + D.reserve * D.root

theorem second_supported : D.second * D.source = D.second := by
  rw [second, add_mul, D.supported, mul_assoc, D.root_supported.1]

theorem second_initial : D.second.adjoint * D.second = D.source := by
  change star (D.admitted + D.reserve * D.root) * (D.admitted + D.reserve * D.root) = _
  have hR : star D.root = D.root := D.root_nonnegative.isSelfAdjoint.star_eq
  have hDA : D.reserve.adjoint * D.admitted = 0 := by
    change star D.reserve * D.admitted = 0
    simpa only [star_mul, star_star, star_zero] using
      congrArg star (show star D.admitted * D.reserve = 0 from D.apart)
  simp only [star_add, star_mul, hR, add_mul, mul_add, star_eq_adjoint]
  rw [← mul_assoc D.admitted.adjoint D.reserve, D.apart, zero_mul, mul_assoc D.root,
    hDA, mul_zero, mul_assoc D.root, ← mul_assoc D.reserve.adjoint D.reserve,
    D.reserveSource, D.root_supported.2, D.root_sq]
  abel

/-- The completed column preserves the complete entrance norm, including
failed tests and the zero column. -/
theorem second_norm (v : H.E) : ‖D.second v‖ = ‖D.source v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    ← D.second.adjoint_inner_right, ← D.source.adjoint_inner_right,
    D.sourceProjection.isSelfAdjoint.adjoint_eq]
  exact congrArg (fun T : Op H => (⟪v, T v⟫_ℂ).re)
    (D.second_initial.trans D.sourceProjection.isIdempotentElem.eq.symm)

theorem second_rangeProjection : IsStarProjection (D.second * D.second.adjoint) := by
  refine ⟨?_, ?_⟩
  · change (D.second * D.second.adjoint) * (D.second * D.second.adjoint) =
      D.second * D.second.adjoint
    rw [mul_assoc, ← mul_assoc D.second.adjoint, D.second_initial, ← mul_assoc, D.second_supported]
  · simp only [IsSelfAdjoint, ← star_eq_adjoint, star_mul, star_star]

theorem second_intertwines (T : H.E →+ H.E)
    (ha : ∀ v, D.admitted (T v) = T (D.admitted v))
    (hr : ∀ v, D.reserve (T v) = T (D.reserve v))
    (hd : ∀ v, D.root (T v) = T (D.root v)) (v : H.E) :
    D.second (T v) = T (D.second v) := by
  change D.admitted (T v) + D.reserve (D.root (T v)) = T (D.admitted v + D.reserve (D.root v))
  rw [ha, hd, hr, T.map_add]

/-- The completed column lands in the whole source enclosure when that
enclosure contains its admitted and defect parts. -/
theorem enclosure_second (Z : Op H) (ha : Z * D.admitted = D.admitted)
    (hr : Z * D.reserve = D.reserve) : Z * D.second = D.second := by
  rw [second, mul_add, ha, ← mul_assoc, hr]

end DefectData

namespace EmissionCompletion

open QG.Scalar.Binding BindingCompletion

variable {ι κ : Type}

/-- Move the entire source enclosure by the specified `16r` vacancy
embedding and complete it using the two unilateral chains. -/
def data (Z V : Op H) (hZ : IsStarProjection Z) (hV : ∀ v, ‖V v‖ = ‖Z v‖)
    (IZ : ShiftLevels H ι) (IB : ShiftLevels H κ)
    (hIZ : ∀ v, HasSum (fun i => IZ.level 0 i v) (Z v))
    (hIB : ∀ v, HasSum (fun i => IB.level 0 i v) ((V * V.adjoint) v)) :
    BindingCompletion.Data H :=
  BindingCompletion.ofShifts Z V hZ hV IZ IB hIZ hIB

/-- Both the head and its inverse act on the completed clock, rather than
only on the part that passes the contraction tests. -/
theorem transported_second (E : BindingCompletion.Data H) (D : DefectData H)
    (h : E.fixed * D.second = D.second) (v : H.E) :
    unitary E (D.second v) = E.head (D.second v) ∧
    (unitary E).symm (E.head (D.second v)) = D.second v := by
  have hv := unitary_eq_head E (DFunLike.congr_fun h v)
  exact ⟨hv, (unitary E).symm_apply_eq.mpr hv.symm⟩

/-- The adjoint head and the reverse shifts give the inverse on every
ambient vector, including both infinite chain complements. -/
theorem inverse_apply (E : BindingCompletion.Data H) (v : H.E) :
    (unitary E).symm v = E.head.adjoint v + E.first (E.second.toContinuousLinearMap.adjoint v) := by
  have he : (unitaryOp (unitary E)).adjoint = unitaryOp (unitary E).symm :=
    (unitary E).adjoint_eq_symm
  rw [unitaryOp_eq E] at he
  have h := DFunLike.congr_fun he v
  change (E.head + E.second.toContinuousLinearMap * E.first.toContinuousLinearMap.adjoint).adjoint v =
    (unitary E).symm v at h
  rw [← star_eq_adjoint, star_add, star_mul, ← star_eq_adjoint, star_star] at h
  exact h.symm

/-- A vector annihilated by both sets of copy levels is fixed in both
directions. This includes a low-number sector once those exclusions have
been established for the physical chains. -/
theorem fixes_complement (Z V : Op H) (hZ : IsStarProjection Z) (hV : ∀ v, ‖V v‖ = ‖Z v‖)
    (IZ : ShiftLevels H ι) (IB : ShiftLevels H κ)
    (hIZ : ∀ v, HasSum (fun i => IZ.level 0 i v) (Z v))
    (hIB : ∀ v, HasSum (fun i => IB.level 0 i v) ((V * V.adjoint) v))
    (v : H.E) (hz : ∀ j i, IZ.level j i v = 0) (hb : ∀ j i, IB.level j i v = 0) :
    let U := unitary (data Z V hZ hV IZ IB hIZ hIB)
    U v = v ∧ U.symm v = v := by
  let E := data Z V hZ hV IZ IB hIZ hIB
  have h0 : Z v = 0 := (hIZ v).unique (by simpa only [hz] using hasSum_zero)
  have hv : unitary E v = v := by
    rw [(completion E).2.2]
    change unitary E (Z v) + IB.shift (IZ.shift.toContinuousLinearMap.adjoint v) = v
    rw [h0, map_zero, zero_add, IZ.adjoint_identityOutside v hz, IB.shift_identityOutside v hb]
  exact ⟨hv, (unitary E).symm_apply_eq.mpr hv.symm⟩

end EmissionCompletion

end QG.Scalar.Microscopic
