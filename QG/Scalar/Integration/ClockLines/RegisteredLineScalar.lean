import QG.Scalar.Integration.ClockLines.RegisteredLineSections
import QG.Scalar.Integration.ClockLines.RegisteredLineAxes
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedScalar

/-! The scalar sign action on the original line coefficient. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.MovingProduct (Cell)
open Canonical.ReleasedColumn (JointIndex)
open QG.Scalar.Binding.MovingCellInternal (Allowed basis complement split internal)
open QG.Scalar.Binding.MovingReleaseFibre (extension)
open QG.Scalar.Binding.OccupiedScreen (Carrier)
open QG.Scalar.Binding.OccupiedTravel (cut)
open private lineSection from QG.Scalar.Integration.ClockLines.RegisteredLineExtraction
open private lineSections_ae from QG.Scalar.Integration.ClockLines.RegisteredLineSections
open private cut_sign reverseAxis from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedScalar
open private curryIsometry from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedPack
open private travelSign from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentSign

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} (x : Realized c) (μ : Measure Front.Fine) [IsFiniteMeasure μ]
    (S : Split x.H x.H x.H)

local notation "sign" => x.θ.boundary.symmetry.sign
local notation "base" => (volume : Measure (ℝ × Space3))
local notation "axis" => (μ.prod (volume : Measure ℝ))
local notation "joint" => (μ.prod (volume : Measure (ℝ × ℝ × Space3)))

private theorem lineReverseAxis_preserving (hrev : MeasurePreserving Front.reverse μ μ) :
    MeasurePreserving (reverseAxis hrev.measurable) axis axis :=
  hrev.prod (MeasurePreserving.id (volume : Measure ℝ))

private theorem lineRightCutSign
    (hpair : ∀ q t, sign (S.pair q t) = S.pair (sign q) (sign t))
    (a : Cell) (d : ℝ) (P : Space3) (v : x.H.E) :
    S.right.pull (cut x a d P) (sign v) = sign (S.right.pull (cut x a d P) v) := by
  let K := S.right.pull (cut x a d P)
  let T := unitaryOp sign
  have h : K.comp T = T.comp K := by
    apply ContinuousLinearMap.ext_on S.full
    rintro _ ⟨q, t, rfl⟩
    change K (sign (S.pair q t)) = sign (K (S.pair q t))
    simp only [K, hpair, S.second, cut_sign]
  exact DFunLike.congr_fun h v

private theorem lineSection_sign (hrev : MeasurePreserving Front.reverse μ μ)
    (hpair : ∀ q t, sign (S.pair q t) = S.pair (sign q) (sign t))
    (a : Cell) (b : ℝ) (u u' : Carrier x μ)
    (hu : ∀ᵐ p : JointIndex ∂joint, u' p = sign (u (Front.reverse p.1, p.2))) :
    ∀ᵐ z ∂base, ∀ᵐ e ∂axis,
      lineSection x μ S a b u' z e = sign (lineSection x μ S a b u z (Front.reverse e.1, e.2)) := by
  have hR := (lineReverseAxis_preserving μ hrev).quasiMeasurePreserving
  filter_upwards [lineSection_ae x μ S a b u, lineSection_ae x μ S a b u',
    lineSections_ae μ hu] with z h h' hz
  filter_upwards [hR.ae h, h', hz] with e he he' hsign
  change a.phase b z.1 • lineSection x μ S a b u z (Front.reverse e.1, e.2) =
    (if e.1.1.1 = a.dyad ∧ a.good z.1 e.2 then
      S.right.pull (cut x a z.1 z.2) (u (Front.reverse e.1, z.1, e.2, z.2)) else 0) at he
  change u' (e.1, z.1, e.2, z.2) = sign (u (Front.reverse e.1, z.1, e.2, z.2)) at hsign
  apply smul_right_injective x.H.E (show a.phase b z.1 ≠ 0 from Complex.exp_ne_zero _)
  change a.phase b z.1 • lineSection x μ S a b u' z e =
    a.phase b z.1 • sign (lineSection x μ S a b u z (Front.reverse e.1, e.2))
  rw [← map_smul sign, he', he]
  by_cases hcell : e.1.1.1 = a.dyad ∧ a.good z.1 e.2
  · simp only [ite_eq_left hcell, hsign, lineRightCutSign x S hpair]
  · simp only [ite_eq_right hcell, map_zero]

private theorem lineAdjoint_sign (hrev : MeasurePreserving Front.reverse μ μ)
    (hpair : ∀ q t, sign (S.pair q t) = S.pair (sign q) (sign t))
    {N : ℕ} (read : (complement N).E →ₗᵢ[ℂ] Lp x.H.E 2 axis) (a : Cell)
    (hread : ∀ i : Allowed N, ∀ᵐ e ∂axis,
      sign (read (basis N i) (Front.reverse e.1, e.2)) = (-1 : ℂ) ^ a.hardCount • read (basis N i) e)
    (v v' : Lp x.H.E 2 axis) (hv : ∀ᵐ e ∂axis, v' e = sign (v (Front.reverse e.1, e.2)))
    (i : Allowed N) :
    (extension (split x.H N) S read).toContinuousLinearMap.adjoint v' i =
      (-1 : ℂ) ^ a.hardCount • sign ((extension (split x.H N) S read).toContinuousLinearMap.adjoint v i) := by
  let V := (extension (split x.H N) S read).toContinuousLinearMap
  let s := (-1 : ℂ) ^ a.hardCount
  have hsconj : conj s = s := by simp [s]
  have hss : s * s = 1 := by rw [← mul_pow]; simp
  change V.adjoint v' i = s • sign (V.adjoint v i)
  apply ext_inner_left ℂ
  intro t
  let g (e : Front.Fine × ℝ) := s * ⟪S.pair (read (basis N i) e) ((sign).symm t), v e⟫_ℂ
  calc
    _ = ∫ e, ⟪S.pair (read (basis N i) e) t, v' e⟫_ℂ ∂axis :=
      lineAxis_test x μ S read i t v'
    _ = ∫ e, g (Front.reverse e.1, e.2) ∂axis := by
      apply integral_congr_ae
      filter_upwards [hread i, hv] with e he hve
      let e' := (Front.reverse e.1, e.2)
      have hp : sign (S.pair (read (basis N i) e') ((sign).symm t)) =
          s • S.pair (read (basis N i) e) t := by
        rw [hpair, (sign).apply_symm_apply, he]
        exact (QG.Witness.pairWith S t).map_smul s _
      have hp' : S.pair (read (basis N i) e) t =
          s • sign (S.pair (read (basis N i) e') ((sign).symm t)) := by
        rw [hp, smul_smul, hss, one_smul]
      change ⟪S.pair (read (basis N i) e) t, v' e⟫_ℂ = g e'
      rw [hve, hp', inner_smul_left, hsconj, (sign).inner_map_map]
    _ = ∫ e, g e ∂axis := (lineReverseAxis_preserving μ hrev).integral_comp' g
    _ = s * ⟪(sign).symm t, V.adjoint v i⟫_ℂ := by
      dsimp only [g, V]
      rw [integral_const_mul, lineAxis_test x μ S read i ((sign).symm t) v]
    _ = _ := by
      rw [inner_smul_right, ← (sign).inner_map_map ((sign).symm t) (V.adjoint v i), (sign).apply_symm_apply]

/-- The signed label reversal acts on the packed line coefficient by the
travelling sign with the hard parity of the complementary axes. -/
theorem lineCoefficient_sign {N : ℕ} (read : (complement N).E →ₗᵢ[ℂ] Lp x.H.E 2 axis)
    (a : Cell) (b : ℝ) (first : ℕ) (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty)
    (hrev : MeasurePreserving Front.reverse μ μ)
    (hpair : ∀ q t, sign (S.pair q t) = S.pair (sign q) (sign t))
    (hread : ∀ i : Allowed N, ∀ᵐ e ∂axis,
      sign (read (basis N i) (Front.reverse e.1, e.2)) = (-1 : ℂ) ^ a.hardCount • read (basis N i) e)
    (u u' : Carrier x μ)
    (hu : ∀ᵐ p : JointIndex ∂joint, u' p = sign (u (Front.reverse p.1, p.2))) :
    lineCoefficient x μ S a b read first u' =
      QG.Scalar.Binding.MovingAttachmentSign.input (lineCoefficient x μ S a b read first u) := by
  let v := lineCoefficient x μ S a b read first u
  let v' := lineCoefficient x μ S a b read first u'
  let V := (extension (split x.H N) S read).toContinuousLinearMap
  apply (curryIsometry x a first N).injective
  change QG.Scalar.Binding.MovingCellSections.curry x v' = QG.Scalar.Binding.MovingCellSections.curry x (QG.Scalar.Binding.MovingAttachmentSign.input v)
  apply Lp.ext
  filter_upwards [lineCoefficient_curry x μ S a b read first hfirst hband u,
    lineCoefficient_curry x μ S a b read first hfirst hband u',
    lineSection_sign x μ S hrev hpair a b u u' hu, QG.Scalar.Binding.MovingAttachmentSign.curry_input x v]
    with z hv hv' hsect hz
  apply lp.ext
  funext i
  let eval (t : (internal x.H N).E) := t i
  calc
    _ = V.adjoint (lineSection x μ S a b u' z) i := congrArg eval hv'
    _ = travelSign x a (V.adjoint (lineSection x μ S a b u z) i) :=
      lineAdjoint_sign x μ S hrev hpair read a hread _ _ hsect i
    _ = _ := (congrArg (fun t => travelSign x a (eval t)) hv).symm.trans (hz i).symm

end QG.Scalar.Integration.RegisteredClockBlocks
