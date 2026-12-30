import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedAxisTest
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedExtract
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentSign

/-! Scalar sign covariance of the occupied coefficient read. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (JointIndex Placement)
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.OccupiedScalar

set_option maxHeartbeats 1000000

open MovingCellInternal (Allowed basis)
open OccupiedExtract (MeasureAxis Read embed coefficient)
open OccupiedFourier (Carrier JointMeasure)
open OccupiedSection (sectionMap)
open private curryIsometry from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedPack
open private travelSign from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentSign

variable {c : Constants} {x : Realized c}

local notation "sign" => x.θ.boundary.symmetry.sign

private theorem cut_sign (a : Cell) (d : ℝ) (P : Space3) (v : x.H.E) :
    OccupiedTravel.cut x a d P (sign v) = sign (OccupiedTravel.cut x a d P v) := by
  apply (RowTableSpectrum.sectors x).ext
  intro n
  filter_upwards [OccupiedTravel.wave x a d P n v, OccupiedTravel.wave x a d P n (sign v),
    RowSign.wave_sign x.θ.boundary.symmetry n v,
    RowSign.wave_sign x.θ.boundary.symmetry n (OccupiedTravel.cut x a d P v)]
    with k hv hsignv hsign hsigncut
  funext σ
  change x.F.wave n (OccupiedTravel.cut x a d P (sign v)) k σ =
    x.F.wave n (sign (OccupiedTravel.cut x a d P v)) k σ
  rw [hsignv, hsigncut σ, hv]
  by_cases h : a.enlarged d P n k c <;> simp [h, hsign σ]

variable {f : Factors x} {w : Field x} {J : ℝ} {F : Barrier}
    {B : QG.Canonical.BH.System w f J F} (I : QG.Canonical.BH.Inputs B) (j : ℕ)

local notation "residual" => (Placement.residual (I.released.placement (r j)))
local notation "labels" => (Placement.labelMeasure (I.released.placement (r j)))
local notation "baseMeasure" => (volume : Measure (ℝ × Space3))

private def reverseAxis (h : Measurable (Front.reverse : Front.Fine → Front.Fine)) :
    (Front.Fine × ℝ) ≃ᵐ (Front.Fine × ℝ) where
  toFun e := (Front.reverse e.1, e.2)
  invFun e := (Front.reverse e.1, e.2)
  left_inv e := Prod.ext (Front.reversal e.1) rfl
  right_inv e := Prod.ext (Front.reversal e.1) rfl
  measurable_toFun := h.prodMap measurable_id
  measurable_invFun := h.prodMap measurable_id

private theorem reverseAxis_preserving [SFinite (I.released.placement (r j)).labelMeasure]
    (hrev : MeasurePreserving Front.reverse labels labels) :
    MeasurePreserving (reverseAxis hrev.measurable) (MeasureAxis I j) (MeasureAxis I j) :=
  hrev.prod (MeasurePreserving.id (volume : Measure ℝ))

private theorem right_cut_sign
    (pair_sign : ∀ v t, sign ((residual).pair v t) = (residual).pair (sign v) (sign t))
    (a : Cell) (d : ℝ) (P : Space3) (v : x.H.E) :
    (residual).right.pull (OccupiedTravel.cut x a d P) (sign v) =
      sign ((residual).right.pull (OccupiedTravel.cut x a d P) v) := by
  let A := (residual).right.pull (OccupiedTravel.cut x a d P)
  let T := unitaryOp sign
  have h : A.comp T = T.comp A := by
    apply ContinuousLinearMap.ext_on (residual).full
    rintro _ ⟨q, t, rfl⟩
    change A (sign ((residual).pair q t)) = sign (A ((residual).pair q t))
    simp only [A, pair_sign, (residual).second, cut_sign]
  exact DFunLike.congr_fun h v

private theorem section_sign [SFinite (I.released.placement (r j)).labelMeasure]
    (hrev : MeasurePreserving Front.reverse labels labels)
    (pair_sign : ∀ v t, sign ((residual).pair v t) = (residual).pair (sign v) (sign t))
    (a : Cell) (ha : a.dyad = j) (b : ℝ) (u u' : Carrier I j)
    (hu : ∀ᵐ p : JointIndex ∂JointMeasure I j, u' p = sign (u (Front.reverse p.1, p.2))) :
    ∀ᵐ z ∂baseMeasure, ∀ᵐ e ∂MeasureAxis I j,
      sectionMap I j a b u' z e = sign (sectionMap I j a b u z (Front.reverse e.1, e.2)) := by
  have hpres := OccupiedReindex.reorder_measurePreserving (I.released.placement (r j)).labelMeasure
  have hjoint := Measure.ae_ae_of_ae_prod (hpres.quasiMeasurePreserving.ae hu)
  have hR := (reverseAxis_preserving I j hrev).quasiMeasurePreserving
  filter_upwards [OccupiedSection.section_ae I j a b ha u,
    OccupiedSection.section_ae I j a b ha u', hjoint] with z h h' hz
  filter_upwards [hR.ae h, h', hz] with e he he' hsign
  change a.phase b z.1 • sectionMap I j a b u z (Front.reverse e.1, e.2) =
    (if e.1.1.1 = j ∧ a.good z.1 e.2 then
      (residual).right.pull (OccupiedTravel.cut x a z.1 z.2) (u (Front.reverse e.1, z.1, e.2, z.2))
    else 0) at he
  change u' (e.1, z.1, e.2, z.2) = sign (u (Front.reverse e.1, z.1, e.2, z.2)) at hsign
  apply smul_right_injective x.H.E (show a.phase b z.1 ≠ 0 from Complex.exp_ne_zero _)
  change a.phase b z.1 • sectionMap I j a b u' z e =
    a.phase b z.1 • sign (sectionMap I j a b u z (Front.reverse e.1, e.2))
  rw [← map_smul sign, he', he]
  by_cases hcell : e.1.1.1 = j ∧ a.good z.1 e.2
  · simp only [ite_eq_left hcell, hsign, right_cut_sign I j pair_sign]
  · simp only [ite_eq_right hcell, map_zero]

private theorem adjoint_sign [SFinite (I.released.placement (r j)).labelMeasure]
    (hrev : MeasurePreserving Front.reverse labels labels)
    (pair_sign : ∀ v t, sign ((residual).pair v t) = (residual).pair (sign v) (sign t))
    {N : ℕ} (read : Read I j N) (a : Cell)
    (read_sign : ∀ i : Allowed N, ∀ᵐ e ∂MeasureAxis I j,
      sign (read (basis N i) (Front.reverse e.1, e.2)) = (-1 : ℂ)^a.hardCount • read (basis N i) e)
    (v v' : Lp x.H.E 2 (MeasureAxis I j))
    (hv : ∀ᵐ e ∂MeasureAxis I j, v' e = sign (v (Front.reverse e.1, e.2)))
    (i : Allowed N) :
    (embed I j read).adjoint v' i = (-1 : ℂ)^a.hardCount • sign ((embed I j read).adjoint v i) := by
  let s := (-1 : ℂ)^a.hardCount
  have hsconj : conj s = s := by simp [s]
  have hss : s * s = 1 := by rw [← mul_pow]; simp
  apply ext_inner_left ℂ
  intro t
  let g (e : Front.Fine × ℝ) := s * ⟪(residual).pair (read (basis N i) e) ((sign).symm t), v e⟫_ℂ
  calc
    _ = ∫ e, ⟪(residual).pair (read (basis N i) e) t, v' e⟫_ℂ ∂MeasureAxis I j :=
      OccupiedAxisTest.adjoint_axis_test I j read i t v'
    _ = ∫ e, g (Front.reverse e.1, e.2) ∂MeasureAxis I j := by
      apply integral_congr_ae
      filter_upwards [read_sign i, hv] with e he hve
      let e' := (Front.reverse e.1, e.2)
      have hp : sign ((residual).pair (read (basis N i) e') ((sign).symm t)) =
          s • (residual).pair (read (basis N i) e) t := by
        rw [pair_sign, (sign).apply_symm_apply, he]
        exact (QG.Witness.pairWith residual t).map_smul s _
      have hp' : (residual).pair (read (basis N i) e) t =
          s • sign ((residual).pair (read (basis N i) e') ((sign).symm t)) := by
        rw [hp, smul_smul, hss, one_smul]
      change ⟪(residual).pair (read (basis N i) e) t, v' e⟫_ℂ = g e'
      rw [hve, hp', inner_smul_left, hsconj, (sign).inner_map_map]
    _ = ∫ e, g e ∂MeasureAxis I j := (reverseAxis_preserving I j hrev).integral_comp' g
    _ = s * ⟪(sign).symm t, (embed I j read).adjoint v i⟫_ℂ := by
      dsimp only [g]
      rw [integral_const_mul, OccupiedAxisTest.adjoint_axis_test I j read i ((sign).symm t) v]
    _ = _ := by
      rw [inner_smul_right, ← (sign).inner_map_map ((sign).symm t) ((embed I j read).adjoint v i),
        (sign).apply_symm_apply]

/-- The scalar sign reverses the signed prompt and acts on the extracted coefficient
by the travelling sign and the hard scalar parity supplied by the occupied axes. -/
theorem coefficient_sign [SFinite (I.released.placement (r j)).labelMeasure]
    (hrev : MeasurePreserving Front.reverse labels labels)
    (pair_sign : ∀ v t, sign ((residual).pair v t) = (residual).pair (sign v) (sign t))
    {N : ℕ} (read : Read I j N) (b : ℝ) (a : Cell) (ha : a.dyad = j) (first : ℕ)
    (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty)
    (read_sign : ∀ i : Allowed N, ∀ᵐ e ∂MeasureAxis I j,
      sign (read (basis N i) (Front.reverse e.1, e.2)) = (-1 : ℂ)^a.hardCount • read (basis N i) e)
    (u u' : Carrier I j)
    (hu : ∀ᵐ p : JointIndex ∂JointMeasure I j, u' p = sign (u (Front.reverse p.1, p.2))) :
    coefficient I j read b a first u' = MovingAttachmentSign.input (coefficient I j read b a first u) := by
  let v := coefficient I j read b a first u
  let v' := coefficient I j read b a first u'
  have hRead (g : Carrier I j) : ∀ᵐ z ∂baseMeasure,
      MovingCellSections.curry x (coefficient I j read b a first g) z =
        (embed I j read).adjoint (sectionMap I j a b g z) := by
    rw [OccupiedExtract.recover I j read b a first hfirst hband g]
    exact OccupiedExtract.readSection_ae I j read b a g
  apply (curryIsometry x a first N).injective
  change MovingCellSections.curry x v' = MovingCellSections.curry x (MovingAttachmentSign.input v)
  apply Lp.ext
  filter_upwards [hRead u, hRead u', section_sign I j hrev pair_sign a ha b u u' hu,
    MovingAttachmentSign.curry_input x v] with z hv hv' hsect hz
  change MovingCellSections.curry x v' z = MovingCellSections.curry x (MovingAttachmentSign.input v) z
  apply lp.ext
  funext i
  let eval (t : (MovingCellInternal.internal x.H N).E) := t i
  calc
    _ = (embed I j read).adjoint (sectionMap I j a b u' z) i := congrArg eval hv'
    _ = travelSign x a ((embed I j read).adjoint (sectionMap I j a b u z) i) :=
      adjoint_sign I j hrev pair_sign read a read_sign _ _ hsect i
    _ = _ := (congrArg (fun t => travelSign x a (eval t)) hv).symm.trans (hz i).symm

end QG.Scalar.Binding.OccupiedScalar
