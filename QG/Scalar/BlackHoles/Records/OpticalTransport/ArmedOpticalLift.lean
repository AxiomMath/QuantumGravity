import QG.Scalar.BlackHoles.Records.OpticalTransport.CappedOccupationLift
import QG.Scalar.BlackHoles.Records.OpticalTransport.ArmingProjection
import QG.Scalar.BlackHoles.Records.OpticalTransport.FreshCountExactPulses
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms

/-! The actual belt generator and its armed, positively shifted kit action. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open QG.Canonical.BH.Driven QG.Canonical.RelayBank

section Belt

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {H : ScalarModel.Null.Harmonics} {δ : ℝ}

private def beltRegisterSplit (L : Route t) :
    Split (Register ↥d.list) (Dits L.light.n) (Register (BeltIndex L)) :=
  registerSplit (Equiv.refl (BeltIndex L))

open private optical_energy_conj from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms

/-- The correction law makes the radial belt generator self-adjoint. -/
theorem beltGenerator_selfAdjoint (B : Belt x H L δ) (q : ℝ) :
    IsSelfAdjoint (B.generator q) := by
  let P := L.light.H
  let Y := L.light.Z.bounded (forward 1 (L.m q))
  have hP (u v : (Dits L.light.n).E) : ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ := by
    rw [← inner_conj_symm, (L.light.forms v u).1, (L.light.forms u v).1]
    exact optical_energy_conj (L.light.V u) (L.light.V v)
  have hY (u v : (Dits L.light.n).E) :
      ⟪Y (P (Y.adjoint u)), v⟫_ℂ = ⟪u, Y (P (Y.adjoint v))⟫_ℂ := by
    rw [← Y.adjoint_inner_right, ← Y.adjoint_inner_left, hP]
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  obtain ⟨a, ha, hu⟩ := B.correction q u
  obtain ⟨b, hb, hv⟩ := B.correction q v
  change B.generator q u = Y (P (Y.adjoint u)) + deriv L.m q • a - P u at hu
  change B.generator q v = Y (P (Y.adjoint v)) + deriv L.m q • b - P v at hv
  have hZ := QG.Spectral.symmetricPair (realSymmetric L.light.Z measurable_id) ha hb
  have hZscaled : ⟪deriv L.m q • a, v⟫_ℂ = ⟪u, deriv L.m q • b⟫_ℂ := by
    have hz : ⟪((deriv L.m q : ℝ) : ℂ) • a, v⟫_ℂ = ⟪u, ((deriv L.m q : ℝ) : ℂ) • b⟫_ℂ := by
      simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hZ]
    simpa only [Complex.coe_smul] using hz
  change ⟪B.generator q u, v⟫_ℂ = ⟪u, B.generator q v⟫_ℂ
  simp only [hu, hv, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hP, hY,
    hZscaled]

/-- The angular copies of the belt use the same radial generator. -/
def beltOneBody (B : Belt x H L δ) (q : ℝ) : Op (Register (BeltIndex L)) :=
  (beltRegisterSplit L).right.pull (B.generator q)

theorem beltOneBody_entry (B : Belt x H L δ) (q : ℝ) (i j : BeltIndex L) :
    ⟪ket i, beltOneBody B q (ket j)⟫_ℂ = B.entry q i j := by
  have hp (k : BeltIndex L) : (beltRegisterSplit L).pair (ket k.1) (ket k.2) = ket k :=
    registerSplit_ket (Equiv.refl (BeltIndex L)) k
  rw [← hp i, ← hp j]
  unfold beltOneBody Belt.entry
  rw [(beltRegisterSplit L).second, (beltRegisterSplit L).inner, ket_inner, ite_mul, one_mul,
    zero_mul]
  by_cases hij : i.1 = j.1 <;> simp [hij]

theorem beltOneBody_norm_le (B : Belt x H L δ) (q : ℝ) :
    ‖beltOneBody B q‖ ≤ ‖B.generator q‖ :=
  pullNorm (beltRegisterSplit L).right.toOperation (B.generator q)

theorem beltOneBody_selfAdjoint (B : Belt x H L δ) (q : ℝ) :
    IsSelfAdjoint (beltOneBody B q) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  unfold beltOneBody
  rw [← pullAdjoint, (beltGenerator_selfAdjoint B q).adjoint_eq]

/-- Charge only the literal belt occupations within the full number guard. -/
def cappedBeltGenerator (B : Belt x H L δ) (q : ℝ) : Op x.H :=
  cappedOccupationLift B.frame (QG.Canonical.RelayBank.guard d R) (beltOneBody B q)

theorem cappedBeltGenerator_norm_le (B : Belt x H L δ) (q : ℝ) :
    ‖cappedBeltGenerator B q‖ ≤ (QG.Canonical.RelayBank.guard d R : ℝ) * ‖B.generator q‖ :=
  (cappedOccupationLift_norm _ _ _).trans
    (mul_le_mul_of_nonneg_left (beltOneBody_norm_le B q) (Nat.cast_nonneg _))

theorem cappedBeltGenerator_selfAdjoint (B : Belt x H L δ) (q : ℝ) :
    IsSelfAdjoint (cappedBeltGenerator B q) :=
  cappedOccupationLift_selfAdjoint _ _ (beltOneBody_selfAdjoint B q)

theorem cappedBeltGenerator_apply (B : Belt x H L δ) (q : ℝ) (n : BeltIndex L → ℕ)
    (v : B.frame.rem.E) :
    cappedBeltGenerator B q (B.frame.V n v) =
      if (∑ i, n i) ≤ QG.Canonical.RelayBank.guard d R then lifted B.frame (B.entry q) n v else 0 := by
  have hentry : (fun i j : BeltIndex L => ⟪ket i, beltOneBody B q (ket j)⟫_ℂ) = B.entry q := by
    funext i j
    exact beltOneBody_entry B q i j
  rw [cappedBeltGenerator, cappedOccupationLift_apply, hentry]
  rfl

end Belt

section Arm

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R} {T : Ports E t}

private abbrev placedSplit (E : Base x d R) :=
  transportSplit E.kit.split E.placed.symm

private theorem canonicalArm_star (Z : PortBank T) : IsStarProjection (canonicalArmingOperator Z) :=
  ⟨(canonicalArmingProjection Z).1.2, (canonicalArmingProjection Z).1.1⟩

/-- The scalar acts on the entire armed space, independently of the cutoff
in the supplied field operator. -/
def armedOpticalLift (Z : PortBank T) (S : Op x.H) (cost scale : ℝ) : Op E.kit.H :=
  let A := canonicalArmingOperator Z
  let L := (placedSplit E).left.pull S
  scale • (A * (L + cost • (1 : Op E.kit.H)) * A)

theorem armedOpticalLift_apply (Z : PortBank T) (S : Op x.H) (cost scale : ℝ)
    (a b : Bool) (r : PortOccupations t) (z : Z.spectators.E) (y : E.frame.body.E)
    (v : x.H.E) :
    armedOpticalLift Z S cost scale (placed E v (Z.sector a b r z) y) =
      if a then scale • placed E (S v + cost • v) (Z.sector a b r z) y else 0 := by
  let A := canonicalArmingOperator Z
  let J := placedSplit E
  let P := pairWith J (E.extras.pair (Z.sector a b r z) y)
  have hP (w : x.H.E) : P w = placed E w (Z.sector a b r z) y := by
    change E.placed.symm.symm (E.kit.split.pair w _) = _
    simp [placed]
  have hA (w : x.H.E) : A (P w) = if a then P w else 0 := by
    rw [hP]
    exact (canonicalArmingProjection Z).2 a b r w z y
  have hL : (J.left.pull S + cost • (1 : Op E.kit.H)) (P v) = P (S v + cost • v) := by
    change J.left.pull S (J.pair v _) + cost • P v = _
    rw [J.first]
    change P (S v) + cost • P v = P (S v + cost • v)
    rw [map_add]
    change P (S v) + cost • P v = P (S v) + (P.restrictScalars ℝ) (cost • v)
    rw [map_smul]
    rfl
  change scale • A ((J.left.pull S + cost • (1 : Op E.kit.H)) (A (P v))) = _
  rw [hA]
  cases a
  · simp
  · simp only [ite_true]
    rw [hL, hA, hP]
    simp

theorem armedOpticalLift_sandwich (Z : PortBank T) (S : Op x.H) (cost scale : ℝ) :
    armedOpticalLift Z S cost scale =
      canonicalArmingOperator Z * armedOpticalLift Z S cost scale * canonicalArmingOperator Z := by
  let A := canonicalArmingOperator Z
  let L := (placedSplit E).left.pull S + cost • (1 : Op E.kit.H)
  change scale • (A * L * A) = A * (scale • (A * L * A)) * A
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  calc
    _ = (A * A) * L * (A * A) := by rw [(canonicalArm_star Z).isIdempotentElem.eq]
    _ = _ := by noncomm_ring

theorem armedOpticalLift_nonneg (Z : PortBank T) {S : Op x.H} (hS : IsSelfAdjoint S)
    {cost scale : ℝ} (hcost : ‖S‖ ≤ cost) (hscale : 0 ≤ scale) :
    0 ≤ armedOpticalLift Z S cost scale := by
  let A := canonicalArmingOperator Z
  let J := placedSplit E
  let L := J.left.pull S
  have hL : IsSelfAdjoint L := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    change (J.left.pull S).adjoint = J.left.pull S
    rw [← pullAdjoint, hS.adjoint_eq]
  have hlower : -(‖L‖ : ℝ) • (1 : Op E.kit.H) ≤ L := by
    simpa only [Algebra.algebraMap_eq_smul_one, neg_smul] using hL.neg_algebraMap_norm_le_self
  have hbound : ‖L‖ ≤ cost := (pullNorm J.left.toOperation S).trans hcost
  have hm : (-cost : ℝ) • (1 : Op E.kit.H) ≤ -(‖L‖ : ℝ) • (1 : Op E.kit.H) :=
    smul_le_smul_of_nonneg_right (neg_le_neg hbound) zero_le_one
  have hp : 0 ≤ L + cost • (1 : Op E.kit.H) := by
    have hh := sub_nonneg.mpr (hm.trans hlower)
    rwa [neg_smul, sub_neg_eq_add] at hh
  apply smul_nonneg hscale
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp hp).adjoint_conj A
  change 0 ≤ A * (L + cost • (1 : Op E.kit.H)) * A
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  have hsA : A.adjoint = A := (canonicalArm_star Z).isSelfAdjoint.adjoint_eq
  rw [hsA] at hpos
  rwa [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]

theorem armedOpticalLift_norm_le (Z : PortBank T) (S : Op x.H)
    {cost scale : ℝ} (hcost : 0 ≤ cost) (hscale : 0 ≤ scale) :
    ‖armedOpticalLift Z S cost scale‖ ≤ scale * (‖S‖ + cost) := by
  let A := canonicalArmingOperator Z
  let L := (placedSplit E).left.pull S
  let X := L + cost • (1 : Op E.kit.H)
  have hA : ‖A‖ ≤ 1 := (canonicalArm_star Z).norm_le
  have hX : ‖X‖ ≤ ‖S‖ + cost := by
    refine (norm_add_le _ _).trans (add_le_add (pullNorm _ _) ?_)
    rw [norm_smul, Real.norm_of_nonneg hcost]
    have hone : ‖(1 : Op E.kit.H)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w => by simp)
    exact (mul_le_mul_of_nonneg_left hone hcost).trans_eq (mul_one _)
  change ‖scale • (A * X * A)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hscale]
  apply mul_le_mul_of_nonneg_left _ hscale
  calc
    _ ≤ ‖A * X‖ * ‖A‖ := norm_mul_le _ _
    _ ≤ (‖A‖ * ‖X‖) * ‖A‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * (‖S‖ + cost)) * 1 := by gcongr
    _ = _ := by simp

end Arm

section BeltArm

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {H : ScalarModel.Null.Harmonics} {δ : ℝ}
variable {E : Base x d R} {T : Ports E t}

/-- The armed belt operator with the scheduled ramp and the cost from the
book's common scalar on every armed field state. -/
def armedBeltGenerator (B : Belt x H L δ) (Z : PortBank T) (scalar : ℝ)
    (ramp : ℝ → ℝ) (q : ℝ) : Op E.kit.H :=
  armedOpticalLift Z (cappedBeltGenerator B q) (scalar * QG.Canonical.RelayBank.guard d R * bandwidth R) (ramp q)

theorem armedBeltGenerator_onStock (B : Belt x H L δ) (Z : PortBank T) (scalar : ℝ)
    (ramp : ℝ → ℝ) (q : ℝ) :
    B.onStock Z (armedBeltGenerator B Z scalar ramp) q
      (scalar * QG.Canonical.RelayBank.guard d R * bandwidth R) (ramp q) := by
  intro b r z y n v
  simp only [armedBeltGenerator, armedOpticalLift_apply, ite_true,
    cappedBeltGenerator_apply]

theorem armedBeltGenerator_opticalControl (B : Belt x H L δ) (Z : PortBank T) {η scalar C : ℝ}
    {ramp : ℝ → ℝ} {q : ℝ}
    (hband : 0 ≤ bandwidth R) (hsize : ‖B.generator q‖ ≤ η * bandwidth R)
    (hη : η ≤ scalar) (hC : η + scalar ≤ C) (hramp : ramp q ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ armedBeltGenerator B Z scalar ramp q ∧
      armedBeltGenerator B Z scalar ramp q =
        canonicalArmingOperator Z * armedBeltGenerator B Z scalar ramp q * canonicalArmingOperator Z ∧
      ‖armedBeltGenerator B Z scalar ramp q‖ ≤ C * QG.Canonical.RelayBank.guard d R * bandwidth R := by
  let cap : ℝ := QG.Canonical.RelayBank.guard d R
  let cost := scalar * cap * bandwidth R
  have hcap : 0 ≤ cap := Nat.cast_nonneg _
  have hk : ‖cappedBeltGenerator B q‖ ≤ η * cap * bandwidth R := by
    calc
      _ ≤ cap * ‖B.generator q‖ := cappedBeltGenerator_norm_le B q
      _ ≤ cap * (η * bandwidth R) := mul_le_mul_of_nonneg_left hsize hcap
      _ = _ := by ring
  have hcost : ‖cappedBeltGenerator B q‖ ≤ cost := hk.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη hcap) hband)
  refine ⟨armedOpticalLift_nonneg Z (cappedBeltGenerator_selfAdjoint B q) hcost hramp.1,
    armedOpticalLift_sandwich _ _ _ _, ?_⟩
  calc
    _ ≤ ramp q * (‖cappedBeltGenerator B q‖ + cost) :=
      armedOpticalLift_norm_le Z _ ((norm_nonneg _).trans hcost) hramp.1
    _ ≤ ‖cappedBeltGenerator B q‖ + cost :=
      mul_le_of_le_one_left (add_nonneg (norm_nonneg _) ((norm_nonneg _).trans hcost)) hramp.2
    _ ≤ η * cap * bandwidth R + cost := add_le_add hk le_rfl
    _ = (η + scalar) * cap * bandwidth R := by dsimp [cost]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hcap) hband

end BeltArm

section Guide

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ}
variable {w : ScalarModel.Field x} {J : ℝ} {F : Barrier} {f : Factors x}
variable {B : QG.Canonical.BH.System w f J F} {i : Bool} {b : Radius} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

open private onRegisteredColumns registeredCeiling_apply from QG.Scalar.BlackHoles.Records.OpticalTransport.FreshCountExactPulses

theorem armedOpticalLift_commutes_guideCeiling (V : Run Q r) (u : Q.timing.Port)
    (S : Op x.H) (cost scale : ℝ) :
    Commute (kitGuideCeiling V u) (armedOpticalLift V.commands.portBank S cost scale) := by
  apply onRegisteredColumns V ((totalSpan _).mpr (by simp : Dense
    (Submodule.span ℂ (Set.range (id : x.H.E → x.H.E)) : Set x.H.E)))
  intro v a b n m w z y
  simp only [id_eq, mul_apply_eq_comp]
  rw [registeredCeiling_apply, armedOpticalLift_apply, armedOpticalLift_apply]
  cases a
  · simp
  · simp only [ite_true]
    change ((kitGuideCeiling V u).restrictScalars ℝ) (scale • _) = _
    rw [map_smul]
    change scale • kitGuideCeiling V u _ = _
    rw [registeredCeiling_apply]

theorem armedBeltGenerator_commutes_guideCeiling (V : Run Q r) (u : Q.timing.Port)
    (belt : Belt x B.H Q.route δ) (scalar : ℝ) (ramp : ℝ → ℝ) (q : ℝ) :
    Commute (kitGuideCeiling V u) (armedBeltGenerator belt V.commands.portBank scalar ramp q) :=
  armedOpticalLift_commutes_guideCeiling V u (cappedBeltGenerator belt q) _ _

end Guide

end QG.Scalar.Records
