import QG.Scalar.Geometry.Radial.Regularity.RadialRateFreeWords
import QG.Scalar.Geometry.Radial.Regularity.RadialRateZeroAlgebra
import QG.Scalar.Geometry.Radial.Regularity.RadialHighTensorMetricRates
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Primitive value and derivative readouts on the continuous family of selected rays. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped ENNReal Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet.RateContinuity

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open private sliceProfile from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ} {t : ℝ} {w : Amp}

structure LocalDirections (A : Canonical.BH.Continuation g J) (K : Set ℝ) (C t : ℝ) (w : Amp) where
  direction : ℝ → SelectedScalarDirection A K C
  date : ∀ᶠ s in 𝓝 t, (direction s).t = s
  vector : ∀ᶠ s in 𝓝 t, (direction s).w = w

abbrev Coeff (t : ℝ) := ContinuousPhysicalRay t False
abbrev Rate (t : ℝ) := ContinuousPhysicalRay t True

theorem aux_words (hK : IsCompact K) (D : LocalDirections A K C t w)
    (q : AuxiliarySlot) (l : List Axis) (hl : l.length ≤ 2) :
    ContinuousPhysicalRay t (0 < l.length)
      (fun s u => spatialDerivative (auxiliarySlot ((D.direction s).aux u) q) l) := by
  have hw : SmoothEnergy w := (Filter.Eventually.self_of_nhds D.vector) ▸ (D.direction t).hw
  obtain ⟨b,v,hNative,hWords⟩ := radial_selected_auxiliary_physical_words_continuousAt A t w hw 2
  let d (s : ℝ) := spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement (v s)) q) l
  have hd := hWords true q l hl
  have hb := hWords false q l hl
  have hBase : (fun s => spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement (b s)) q) l) =ᶠ[𝓝 t]
      (fun s => spatialDerivative (auxiliarySlot ((D.direction s).aux 0) q) l) := by
    filter_upwards [hNative,D.date] with s hs he
    rw [hs.1, ((D.direction s).stationary hK).1,he]
  refine ⟨d,⟨?_, (.congr hb.1 hBase),hd.1, ?_,?_⟩⟩
  · filter_upwards [hNative,D.date,D.vector] with s hs hsD hsW
    intro x
    let r := D.direction s
    have hv (a : AuxiliarySlot) : auxiliarySlot (nativeAuxiliaryIncrement r.v) a =
        auxiliarySlot (nativeAuxiliaryIncrement (v s)) a := by
      funext y
      have h := r.jet a [] (by simp) y
      change HasDerivAt (fun u : ℝ => auxiliarySlot (A.solve r.t (A.y r.t + u • r.w)) a y)
        (auxiliarySlot (nativeAuxiliaryIncrement r.v) a y) 0 at h
      rw [show r.t = s from hsD,show r.w = w from hsW] at h
      exact h.unique (hs.2 a y)
    have h := r.jet q l (hl.trans (by decide)) x
    change HasDerivAt _ (spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement r.v) q) l x) 0 at h
    rw [hv q] at h
    exact h
  · intro h
    exact (show ContinuousLpRepresentativeAt 2 _ t from hb.2 h).congr hBase
  · exact hd.2

theorem aux_value (hK : IsCompact K) (D : LocalDirections A K C t w) (q : AuxiliarySlot) :
    Coeff t (fun s u => auxiliarySlot ((D.direction s).aux u) q) := by
  simpa only [List.length_nil,lt_irrefl,spatialDerivative,List.foldr_nil] using
    aux_words hK D q [] (by simp)

theorem aux_gradient (hK : IsCompact K) (D : LocalDirections A K C t w) (q : AuxiliarySlot) (k : Axis) :
    Rate t (fun s u => partialD (auxiliarySlot ((D.direction s).aux u) q) k) := by
  simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.zero_lt_succ,spatialDerivative,
    List.foldr_cons,List.foldr_nil] using aux_words hK D q [k] (by simp)

theorem aux_second (hK : IsCompact K) (D : LocalDirections A K C t w)
    (q : AuxiliarySlot) (k l : Axis) :
    Rate t (fun s u => partialD (partialD (auxiliarySlot ((D.direction s).aux u) q) l) k) := by
  simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.zero_lt_succ,spatialDerivative,
    List.foldr_cons,List.foldr_nil] using aux_words hK D q [k,l] (by simp)

theorem free_words (D : LocalDirections A K C t w) (c : Component) (k : List Axis)
    (hk : k.length ≤ 2) (pos : Bool) :
    ContinuousPhysicalRay t (pos = false ∨ 0 < k.length)
      (fun s u => spatialDerivative (if pos then position ((D.direction s).free u) c
        else velocity ((D.direction s).free u) c) k) := by
  have hw : SmoothEnergy w := (Filter.Eventually.self_of_nhds D.vector) ▸ (D.direction t).hw
  have hBase : (fun s => spatialDerivative (if pos then position (A.y s) c else velocity (A.y s) c) k)
      =ᶠ[𝓝 t] (fun s => spatialDerivative (if pos then position ((D.direction s).free 0) c
        else velocity ((D.direction s).free 0) c) k) := by
    filter_upwards [D.date] with s hs
    rw [SelectedScalarDirection.free_zero,hs]
  obtain ⟨⟨B,hB,hBE⟩,hY⟩ := radial_free_centre_physical_words_continuousAt A t c k pos
  let d := spatialDerivative (if pos then position w c else velocity w c) k
  refine ⟨fun _ => d,⟨?_, (show HasContinuousBoundedWord _ t from
    ⟨B,hB,.of_forall hBE⟩).congr hBase, ?_, ?_, ?_⟩⟩
  · filter_upwards [D.vector] with s hs
    intro x
    cases pos
    · simpa only [Bool.false_eq_true,ite_false,d,← hs] using (D.direction s).free_velocity_word c k x
    · simpa only [ite_true,d,← hs] using (D.direction s).free_position_word c k x
  · have hk' : k.length ≤ 4 := hk.trans (by decide)
    cases pos
    · exact ⟨fun _ => phaseSixVelocityDerivativeBounded k hk' c (coordinates 6 w),
        continuousAt_const,.of_forall fun _ => phaseSixVelocityDerivativeBounded_value k hk' c hw⟩
    · exact ⟨fun _ => phaseSixPositionDerivativeBounded k (hk.trans (by decide)) c (coordinates 6 w),
        continuousAt_const,.of_forall fun _ => phaseSixPositionDerivativeBounded_value k _ c hw⟩
  · intro h
    obtain ⟨Y,hC,hE⟩ := hY h
    exact (show ContinuousLpRepresentativeAt 2 _ t from ⟨Y,hC,.of_forall hE⟩).congr hBase
  · intro h
    have hm : MemLp d 2 volume := by
      cases pos
      · exact (radial_velocity_word_l2 k hk hw c).1
      · have h' : 0 < k.length := h.resolve_left (by decide)
        exact (radial_position_word_l2 k h' hk hw c).1
    exact ⟨fun _ => hm.toLp d,continuousAt_const,.of_forall fun _ => hm.coeFn_toLp⟩

theorem free_velocity (D : LocalDirections A K C t w) (c : Component) (k : List Axis)
    (hk : k.length ≤ 2) :
    Rate t (fun s u => spatialDerivative (velocity ((D.direction s).free u) c) k) := by
  simpa only [Bool.false_eq_true,ite_false,or_true,true_or] using free_words D c k hk false

theorem free_position (D : LocalDirections A K C t w) (c : Component) (k : List Axis)
    (hk₀ : 0 < k.length) (hk : k.length ≤ 2) :
    Rate t (fun s u => spatialDerivative (position ((D.direction s).free u) c) k) := by
  simpa only [ite_true,hk₀,or_true] using free_words D c k hk true

theorem free_scalar_profile (D : LocalDirections A K C t w) (q : Option Axis)
    (l : List Axis) (hl : l.length ≤ 1) :
    Rate t (fun s u => spatialDerivative (sliceProfile ((D.direction s).free u) q) l) := by
  cases q with
  | none => exact free_velocity D sc l (hl.trans (by decide))
  | some j =>
    simpa only [sliceProfile,spatialDerivative,List.foldr_append,List.foldr_cons,List.foldr_nil]
      using free_position D sc (l ++ [j]) (by simp) (by simp; omega)

theorem metric_value (hK : IsCompact K) (D : LocalDirections A K C t w) (i j : Axis) :
    Coeff t (fun s u x => (D.direction s).metric u x i j) := by
  have hp : Coeff t (fun s u => position ((D.direction s).free u) (tt i j)) := by
    simpa only [List.length_nil,lt_irrefl,or_false,Bool.true_eq_false,ite_true,
      spatialDerivative,List.foldr_nil] using free_words D (tt i j) [] (by simp) true
  have hu := aux_value hK D (false,none)
  have h := ((ContinuousPhysicalRay.const (t := t) 1).add hu).scale (kr i j)
  apply (h.add (hp.scale units.kappa)).eventuallyEq
  exact .of_forall fun s x => .of_forall fun u => by
    change kr i j * (1 + ((D.direction s).aux u).1.1 x) +
      units.kappa * position ((D.direction s).free u) (tt i j) x =
      (1 + ((D.direction s).aux u).1.1 x) * kr i j +
      units.kappa * position ((D.direction s).free u) (tt i j) x
    ring

theorem metric_word (hK : IsCompact K) (D : LocalDirections A K C t w)
    (l : List Axis) (hl₀ : 0 < l.length) (hl : l.length ≤ 2) (i j : Axis) :
    Rate t (fun s u => spatialDerivative (fun x => (D.direction s).metric u x i j) l) := by
  have ha : Rate t (fun s u => spatialDerivative (auxiliarySlot ((D.direction s).aux u) (false,none)) l) := by
    simpa only [hl₀] using aux_words hK D (false,none) l hl
  refine ((ha.scale (kr i j)).add ((free_position D (tt i j) l hl₀ hl).scale units.kappa)).eventuallyEq ?_
  refine .of_forall fun s x => ?_
  let r := D.direction s
  filter_upwards [(r.stationary hK).2] with u hu
  exact (congrFun (r.metric_word_of_pos u l hl₀
    (hu.regular _ (auxiliarySlot_mem _ (false,none))).1 i j) x).symm

theorem metric_gradient (hK : IsCompact K) (D : LocalDirections A K C t w) (k i j : Axis) :
    Rate t (fun s u x => matD ((D.direction s).metric u) k x i j) :=
  metric_word hK D [k] (by simp) (by simp) i j

end QG.Scalar.Geometry.Dirichlet.RateContinuity
