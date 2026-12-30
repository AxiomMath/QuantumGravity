import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingTensorParseval
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularGram
import QG.Scalar.BlackHoles.Evaporation.Observations.EarModes
import QG.Scalar.Scattering.SoftLimits.Packets.Dilation

/-! The finite odd projection in the exact StationSources band convention. -/

noncomputable section
open MeasureTheory Set Matrix
open scoped Classical

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Boson Canonical.StationSources
open QG.Scalar.Barriers (modes tensorHarmonic_orthogonal)
open private screenedCoefficient from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingTensorParseval
open private tensorModeExtension tensorModeExtension_smooth tensorModeExtension_eq
  from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingScreenAdjoint
open private tensorHarmonic_screen from QG.Scalar.BlackHoles.Evaporation.Observations.EarModes
open private mode_eq_iff from QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngular
open private grazingOddIndexMode from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingTensorAngularTail

set_option autoImplicit false
set_option maxHeartbeats 2500000

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance
local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private def tensorFibre (j : ModeIndex) (x : Space3) : Fibre :=
  Sum.elim (fun ij => (tensorHarmonic modes j x ij.1 ij.2 : ℂ)) (fun _ => 0)

private theorem tensorFibre_continuous (j : ModeIndex) (a b : Axis) :
    Continuous (fun n : Angle => tensorFibre j n.val (tt a b)) := by
  change Continuous (fun n : Angle => (tensorHarmonic modes j n.val a b : ℂ))
  simp_rw [← tensorModeExtension_eq j]
  exact (Complex.ofRealCLM.continuous.comp (tensorModeExtension_smooth j a b).continuous).comp
    continuous_subtype_val

private theorem tensorFibre_screen (j : ModeIndex) (n : Angle) :
    Screen n.val (tensorFibre j n.val) := by
  let A := tensorHarmonic modes j n.val
  obtain ⟨hs, ht, hm⟩ := tensorHarmonic_screen modes j (mem_sphere_zero_iff_norm.mp n.property)
  have hx (i b : Axis) : A i b = A b i := (congrArg (fun M : Mat3 => M i b) hs).symm
  refine ⟨fun i b => congrArg Complex.ofReal (hx i b), ?_, fun b => ?_⟩
  · change (∑ i, (A i i : ℂ)) = 0
    rw [← Complex.ofReal_sum]
    exact_mod_cast ht
  · change (∑ i, (n.val i : ℂ) * (A i b : ℂ)) = 0
    simp_rw [hx _ b, mul_comm (↑(n.val _) : ℂ), ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    exact_mod_cast congrFun hm b

private theorem screen_finsetSum {I : Type*} (s : Finset I) (f : I → Fibre) (x : Space3)
    (h : ∀ i ∈ s, Screen x (f i)) : Screen x (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using screen_zero x
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact screen_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private def tensorCoeff (j : ModeIndex) (U : Angle → Fibre) : ℂ :=
  grazingTensorAngularCoefficient j (fun n a b => U n (tt a b))

private theorem tensorCoeff_integrable (j : ModeIndex) {U : Angle → Fibre}
    (hU : ∀ a b, Continuous (fun n => U n (tt a b))) :
    Integrable (fun n : Angle => ∑ a : Axis, ∑ b : Axis,
      tensorFibre j n.val (tt a b) * U n (tt a b)) solid :=
  (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (tensorFibre_continuous j a b).mul (hU a b)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem tensorCoeff_sub (j : ModeIndex) {U V : Angle → Fibre}
    (hU : ∀ a b, Continuous (fun n => U n (tt a b)))
    (hV : ∀ a b, Continuous (fun n => V n (tt a b))) :
    tensorCoeff j (U - V) = tensorCoeff j U - tensorCoeff j V := by
  unfold tensorCoeff grazingTensorAngularCoefficient
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  exact integral_sub (tensorCoeff_integrable j hU) (tensorCoeff_integrable j hV)

private def tensorBandProjection (s : Finset ModeIndex) (c : ModeIndex → ℂ) (n : Angle) : Fibre :=
  ∑ j ∈ s, c j • tensorFibre j n.val

private theorem tensorBandProjection_continuous (s : Finset ModeIndex) (c : ModeIndex → ℂ)
    (a b : Axis) : Continuous (fun n => tensorBandProjection s c n (tt a b)) := by
  simp only [tensorBandProjection, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (tensorFibre_continuous j a b)

private theorem tensorCoeff_single (i j : ModeIndex) (hi : i.type ≠ .scalar)
    (hj : j.type ≠ .scalar) (c : ℂ) :
    tensorCoeff i (fun n => c • tensorFibre j n.val) = if i = j then c else 0 := by
  unfold tensorCoeff grazingTensorAngularCoefficient
  have he (n : Angle) : (∑ a : Axis, ∑ b : Axis,
      (tensorHarmonic modes i n.val a b : ℂ) * (c • tensorFibre j n.val) (tt a b)) =
      c * (dot3 (tensorHarmonic modes i n.val) (tensorHarmonic modes j n.val) : ℝ) := by
    simp only [dot3, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      change (tensorHarmonic modes i n.val a b : ℂ) *
        (c * (tensorHarmonic modes j n.val a b : ℂ)) = _
      ring
  simp_rw [he]
  rw [integral_const_mul, integral_complex_ofReal, tensorHarmonic_orthogonal modes i j hi hj]
  by_cases h : i = j
  · subst j; simp
  · simp [← mode_eq_iff, h]

private theorem tensorCoeff_projection (s : Finset ModeIndex) (hs : ∀ j ∈ s, j.type ≠ .scalar)
    (c : ModeIndex → ℂ) (i : ModeIndex) (hi : i.type ≠ .scalar) :
    tensorCoeff i (tensorBandProjection s c) = if i ∈ s then c i else 0 := by
  have he :
      tensorCoeff i (tensorBandProjection s c) =
        ∑ j ∈ s, tensorCoeff i (fun n => c j • tensorFibre j n.val) := by
    unfold tensorCoeff grazingTensorAngularCoefficient tensorBandProjection
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      refine ae_of_all _ fun n => ?_
      simp only [Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm (s := s)]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact Finset.sum_comm
    · intro j _
      exact tensorCoeff_integrable i (fun a b => continuous_const.mul (tensorFibre_continuous j a b))
  rw [he]
  calc
    _ = ∑ j ∈ s, if i = j then c j else 0 :=
      Finset.sum_congr rfl fun j hj => tensorCoeff_single i j hi (hs j hj) (c j)
    _ = _ := by rw [Finset.sum_ite_eq]

private def grazingBandEmbedding (A : Annulus) :
    (Σ l : {x // x ∈ A.band}, Fin (2*l.val+1)) ↪ ModeIndex where
  toFun i := ⟨.odd, i.1.val, i.2, fun _ => A.degrees.1.trans (Finset.mem_Icc.mp i.1.property).1⟩
  inj' := by
    rintro ⟨⟨l, hl⟩, j⟩ ⟨⟨l', hl'⟩, j'⟩ h
    have he : l = l' := congrArg ModeIndex.degree h
    subst l'
    have hj : j = j' := Fin.ext ((mode_eq_iff _ _).mp h).2.2
    subst j'
    rfl

private def grazingBandModes (A : Annulus) : Finset ModeIndex :=
  (A.band.attach.sigma fun l => (Finset.univ : Finset (Fin (2*l.val+1)))).map
    (grazingBandEmbedding A)

private theorem mem_grazingBandModes (A : Annulus) (i : ModeIndex) :
    i ∈ grazingBandModes A ↔ i.type = .odd ∧ i.degree ∈ A.band := by
  rw [grazingBandModes, Finset.mem_map]
  constructor
  · rintro ⟨⟨⟨l, hl⟩, j⟩, -, rfl⟩
    exact ⟨rfl, hl⟩
  · rintro ⟨hi, hd⟩
    refine ⟨⟨⟨i.degree, hd⟩, i.component⟩, ?_, ?_⟩
    · simp
    · exact (mode_eq_iff _ _).2 ⟨hi.symm, rfl, rfl⟩

private theorem tensorBandProjection_attach (A : Annulus) (c : ModeIndex → ℂ) (n : Angle)
    (a b : Axis) :
    tensorBandProjection (grazingBandModes A) c n (tt a b) =
      ∑ l ∈ A.band.attach, ∑ j : Fin (2*l.val+1),
        c ⟨.odd, l.val, j, fun _ => A.degrees.1.trans (Finset.mem_Icc.mp l.property).1⟩ *
        (tensorHarmonic modes
          ⟨.odd, l.val, j, fun _ => A.degrees.1.trans (Finset.mem_Icc.mp l.property).1⟩
          n.val a b : ℂ) := by
  simp only [tensorBandProjection, grazingBandModes, Finset.sum_map, Finset.sum_sigma',
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, grazingBandEmbedding]
  rfl

private def oddModeEquiv : GrazingOddIndex ≃ {j : ModeIndex // j.type = .odd} where
  toFun i := ⟨grazingOddIndexMode i, rfl⟩
  invFun j := ⟨⟨j.val.degree, j.val.component⟩, j.val.high (by simp [j.property])⟩
  left_inv := fun i => by cases i; rfl
  right_inv := fun j => Subtype.ext ((mode_eq_iff _ _).2 ⟨j.property.symm, rfl, rfl⟩)

theorem grazingOddProjection_energy (A : Annulus) {U : Angle → Fibre}
    (hU : ∀ a b, Continuous (fun n => U n (tt a b))) (hScreen : ∀ n, Screen n.val (U n))
    (hPolar : ∀ j, j.type = .polar → tensorCoeff j U = 0)
    {tail : GrazingOddIndex → ℝ} (hTail : Summable tail)
    (hDom : ∀ i : GrazingOddIndex,
      (if i.val.1 ∈ A.band then 0 else ‖tensorCoeff (grazingOddIndexMode i) U‖^2) ≤ tail i) :
    let P := tensorBandProjection (grazingBandModes A) (fun j => tensorCoeff j U)
    (∫ n : Angle, ∑ a : Axis, ∑ b : Axis, ‖(U n - P n) (tt a b)‖^2 ∂solid) ≤ ∑' i, tail i := by
  intro P
  let V : Angle → Fibre := U - P
  let sqCoeff := fun j : ModeIndex => ‖screenedCoefficient V j‖^2
  have hP := tensorBandProjection_continuous (grazingBandModes A) (fun j => tensorCoeff j U)
  have hSP (n : Angle) : Screen n.val (P n) := by
    exact screen_finsetSum _ _ _ fun j _ => screen_smul _ (tensorFibre_screen j n)
  have h := grazingScreenedTensor_parseval (U := V) (fun a b => (hU a b).sub (hP a b))
    (fun n => screen_add (hScreen n) (by simpa only [neg_one_smul] using screen_smul (-1) (hSP n)))
  have hSub (j : ModeIndex) (hj : j.type ≠ .scalar) :
      screenedCoefficient V j = if j ∈ grazingBandModes A then 0 else tensorCoeff j U := by
    simp only [screenedCoefficient, hj, ite_false]
    change tensorCoeff j (U-P) = _
    have hs (i : ModeIndex) (hi : i ∈ grazingBandModes A) : i.type ≠ .scalar := by
      rw [(mem_grazingBandModes A i).mp hi |>.1]
      decide
    rw [tensorCoeff_sub j hU hP, tensorCoeff_projection _ hs _ j hj]
    split <;> simp
  have hZero (j : ModeIndex) (hj : ¬ j.type = .odd) : sqCoeff j = 0 := by
    cases ht : j.type with
    | scalar => simp [sqCoeff, screenedCoefficient, ht]
    | odd => exact (hj ht).elim
    | polar => simp [sqCoeff, hSub j (by simp [ht]), mem_grazingBandModes, hPolar j ht, ht]
  have hEq : (∑' i : GrazingOddIndex, sqCoeff (grazingOddIndexMode i)) = ∑' j, sqCoeff j := by
    change (∑' i, (fun j : {j : ModeIndex // j.type = .odd} => sqCoeff j.val) (oddModeEquiv i)) = _
    rw [Equiv.tsum_eq oddModeEquiv (fun j : {j : ModeIndex // j.type = .odd} => sqCoeff j.val)]
    refine (tsum_subtype {j : ModeIndex | j.type = .odd} sqCoeff).trans ?_
    exact tsum_congr fun j => by by_cases hj : j.type = .odd <;> simp [hj, hZero j]
  change (∫ n : Angle, ∑ a : Axis, ∑ b : Axis, ‖V n (tt a b)‖^2 ∂solid) ≤ _
  rw [← h.tsum_eq]
  change (∑' j, sqCoeff j) ≤ _
  rw [← hEq]
  refine Summable.tsum_le_tsum ?_ ?_ hTail
  · intro i
    have hm : grazingOddIndexMode i ∈ grazingBandModes A ↔ i.val.1 ∈ A.band := by
      simp [mem_grazingBandModes, grazingOddIndexMode]
    change ‖screenedCoefficient V (grazingOddIndexMode i)‖^2 ≤ _
    rw [hSub _ (by simp [grazingOddIndexMode])]
    by_cases hi : i.val.1 ∈ A.band <;> simpa [hm, hi] using hDom i
  · exact h.summable.comp_injective (Subtype.val_injective.comp oddModeEquiv.injective)

end QG.Scalar.Laboratory.NativePilotAdmission
