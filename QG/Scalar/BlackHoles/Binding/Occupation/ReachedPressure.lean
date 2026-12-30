import QG.Scalar.BlackHoles.Binding.Pressure.PressurePass
import QG.Boson.Vacuum
import QG.Canonical.BlackHoles.Counts
import QG.Canonical.BlackHoles.ReachedInverse
import QG.Witness.Dilation

/-! The pressure effect of the canonical returned field and its auxiliary
reading on the same normal density. The original summand is selected before
the vacancy and label tests. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexOrder InnerProductSpace Topology

namespace QG.Scalar.Binding

open QG.ScalarModel QG.ScalarModel.BH QG.Witness

private theorem annulusEmpty_vacuum {c : Constants} (x : Realized c) (e : ℝ) :
    annulusEmpty x e x.o := by
  intro n
  by_cases hn : n = 0
  · subst n
    exact ae_of_all _ fun _ ⟨j, _⟩ => Fin.elim0 j
  · rw [show x.o = x.F.o from x.Q.vacuum]
    filter_upwards [QG.Boson.vacuum_positive x.F hn] with k hk
    exact fun _ => hk

namespace ReachedPressure

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}
  {i l : Bool} {R ε : ℝ}

variable (I : QG.Canonical.BH.IdleLaw.Inverse B a i l R ε)

/-- Remove the vacuum direction from the vacant annulus. -/
theorem vacancy_projection : IsStarProjection (I.vac - QG.ScalarModel.outer x.o x.o) := by
  let O := QG.ScalarModel.outer x.o x.o
  have hv : I.vac x.o = x.o := (I.annulus.2 _).2 (annulusEmpty_vacuum x a.e)
  have hs := I.annulus.1.1
  have hoAdj : O.adjoint = O := InnerProductSpace.adjoint_rankOne _ _
  have hone : ‖x.o‖ = 1 := by
    have h := congrArg Complex.re x.D.S.normalized
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at h
    change ‖x.o‖ ^ 2 = 1 at h
    nlinarith [norm_nonneg x.o]
  have ho : O * O = O := (InnerProductSpace.isIdempotentElem_rankOne_self hone).eq
  have hvo : I.vac * O = O := by
    ext y
    change I.vac (⟪x.o, y⟫_ℂ • x.o) = ⟪x.o, y⟫_ℂ • x.o
    rw [map_smul, hv]
  have hov : O * I.vac = O := by
    ext y
    change ⟪x.o, I.vac y⟫_ℂ • x.o = ⟪x.o, y⟫_ℂ • x.o
    rw [← hs.adjoint_eq, I.vac.adjoint_inner_right, hv]
  change IsStarProjection (I.vac - O)
  refine ⟨?_, ?_⟩
  · change (I.vac - O) * (I.vac - O) = I.vac - O
    rw [sub_mul, mul_sub, mul_sub, I.annulus.1.2, hvo, hov, ho, sub_self, sub_zero]
  · apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    rw [map_sub, hs.adjoint_eq, hoAdj]

/-- The vacancy restriction and event each contract on the full inverse space. -/
theorem vacancy_norm : ‖I.Q‖ ≤ 1 := by
  rw [I.flags]
  exact (pullNorm I.split.left.toOperation _).trans ((vacancy_projection I).norm_le _)

theorem event_projection : IsStarProjection (I.G.P I.event) := by
  refine ⟨?_, I.G.symm I.event I.successful.1⟩
  change I.G.P I.event * I.G.P I.event = I.G.P I.event
  rw [← I.G.inter I.event I.event I.successful.1 I.successful.1, Set.inter_self]

/-- The auxiliary map is applied after the optional original-summand cut. -/
def afterCut : Op I.H := (I.G.P I.event).comp I.Q

theorem afterCut_norm : ‖afterCut I‖ ≤ 1 := by
  unfold afterCut
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul ((event_projection I).norm_le _) (vacancy_norm I) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))

/-- The pulled-back original-summand effect. The physical positive inverse
may be an isometry into a larger carrier. -/
def original : Op x.H := I.U.toContinuousLinearMap.adjoint.comp (I.P.comp I.U.toContinuousLinearMap)

/-- Keep the reached state in the positive inverse carrier, preserving all
weights of its normal presentation. -/
def inverseDensity (ρ : State x.H) : State I.H where
  vec j := I.U (ρ.vec j)
  trace_one := by simpa only [LinearIsometry.norm_map] using ρ.trace_one

theorem inverseDensity_read (ρ : State x.H) (T : Op I.H) :
    (inverseDensity I ρ).read T =
      ρ.read (I.U.toContinuousLinearMap.adjoint.comp (T.comp I.U.toContinuousLinearMap)) := by
  unfold Density.read inverseDensity
  congr 1
  funext j
  exact (I.U.toContinuousLinearMap.adjoint_inner_right (ρ.vec j) (T (I.U (ρ.vec j)))).symm

private theorem inverseDensity_read_effect {K : Hilbert} (ρ : State x.H) (A : Between I.H K) :
    (inverseDensity I ρ).read (A.adjoint.comp A) =
      ρ.read ((A.comp I.U.toContinuousLinearMap).adjoint.comp (A.comp I.U.toContinuousLinearMap)) := by
  rw [inverseDensity_read, ContinuousLinearMap.adjoint_comp]
  congr 1

/-- Auxiliary analysis of the ordinary reached state, in the same chart. -/
def auxiliary : Between x.H I.H := (afterCut I).comp I.U.toContinuousLinearMap

theorem auxiliary_norm : ‖auxiliary I‖ ≤ 1 := by
  unfold auxiliary
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (afterCut_norm I) I.U.norm_toContinuousLinearMap_le
       (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

/-- The exact order of the three tests after the positive inverse. -/
def selected : Between x.H I.H := ((afterCut I).comp I.P).comp I.U.toContinuousLinearMap

@[simp] theorem selected_apply (v : x.H.E) :
    selected I v = I.G.P I.event (I.Q (I.P (I.U v))) := rfl

def effect : Op x.H := (selected I).adjoint.comp (selected I)

theorem effect_expectation (v : x.H.E) :
    (ev v (effect I)).re = QG.Canonical.BH.Body.success B (.bare i l) R ε (x.J v) := by
  unfold ev effect
  rw [ContinuousLinearMap.comp_apply, (selected I).adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re, selected_apply]
  exact I.measurement v

/-- The canonical test takes the physical field vector. Its selected map
incorporates the ordinary-coordinate identification before the inverse. -/
def fieldSelected : Between x.H I.H := (selected I).comp x.J.symm.toLinearIsometry.toContinuousLinearMap

def fieldEffect : Op x.H := (fieldSelected I).adjoint.comp (fieldSelected I)

theorem is_pressureEffect :
    QG.Canonical.BH.Body.pressureEffect B i l R ε (fieldEffect I) := by
  have hp : 0 ≤ fieldEffect I := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self (fieldSelected I))
  have hproj : ‖I.P‖ ≤ 1 :=
    IsStarProjection.norm_le _ ⟨I.original.1.2, I.original.1.1⟩
  have hordered : ‖(afterCut I).comp I.P‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (afterCut_norm I) hproj (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hnorm : ‖selected I‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hordered I.U.norm_toContinuousLinearMap_le (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _))
  have hf : ‖fieldSelected I‖ ≤ 1 := by
    unfold fieldSelected
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hnorm x.J.symm.toLinearIsometry.norm_toContinuousLinearMap_le
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  refine ⟨hp, (CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mp ?_, ?_⟩
  · unfold fieldEffect
    rw [ContinuousLinearMap.norm_adjoint_comp_self]
    simpa only [one_mul] using mul_le_mul hf hf (norm_nonneg _) zero_le_one
  · intro v
    unfold ev fieldEffect
    rw [ContinuousLinearMap.comp_apply, (fieldSelected I).adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    change ‖selected I (ordinary x v)‖ ^ 2 = _
    rw [selected_apply, I.measurement, ordinary, LinearIsometryEquiv.apply_symm_apply]

/-- Auxiliary equality uses the same input at the two identifications,
without inserting the original-summand projection. -/
theorem auxiliary_eq_prior : auxiliary I = (afterCut I).comp I.prior.toContinuousLinearMap := by
  ext v
  exact I.auxiliary v

theorem ordered_bound (ρ : State x.H) :
    Real.sqrt (ρ.read (effect I)).re ≤
      min ((1 + Real.sqrt (ρ.read ((auxiliary I).adjoint.comp (auxiliary I))).re) / 2)
        (Real.sqrt (ρ.read ((auxiliary I).adjoint.comp (auxiliary I))).re +
          Real.sqrt (1 - (ρ.read (original I)).re)) :=
  by
    have hP : IsStarProjection I.P := ⟨I.original.1.2, I.original.1.1⟩
    have h := ordered_pressure_density I.P hP (afterCut I) (afterCut_norm I) (inverseDensity I ρ)
    dsimp only at h
    rw [inverseDensity_read_effect, inverseDensity_read_effect, inverseDensity_read] at h
    exact h

variable {S : QG.Canonical.IncidentCalibration.OnInputs a}

/-- The same ordered event has the squared norm of the successful ambient
reading, by the canonical rejection of unused and outside components. -/
theorem applied_readback (A : QG.Canonical.ReachedInverse.Applied S I) (v : x.H.E) :
    (ev v (effect I)).re = ‖A.read (selected I v)‖ ^ 2 := by
  rw [effect_expectation, selected_apply, ← A.successNorm, ← I.measurement]

end ReachedPressure
end QG.Scalar.Binding
