import QG.Scalar.Geometry.CalibrationNative.PhysicalFitOrdinaryOrbit
import QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer

/-! Translate the exact finite-mesh coherent integral by an arbitrary
physical displacement, retaining the original spectator sector. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry.PhysicalAntiWickDisplacement
open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Scalar.Fields
open NativeAntiWickCoherent PhysicalNumberOrbitGraph
open private spectatorSpan spectator_projection_exp modeProject_valid modeProject_pair
  modeVector_valid spectator_pair_project
  from QG.Scalar.Fields.Energy.Traces.RegularCoherentProjection
open private pairSubRight from QG.Scalar.Geometry.Normalization.DifferenceCalculus
open private projection_diag operator_pair from QG.Scalar.Geometry.CalibrationNative.NativeAntiWickOperator
open private physicalWeyl_eq from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer

variable {H : Hilbert} {hbar : ℝ}

private theorem spectator_displacement_commutes (S : Sectors H) (P : DS.Modes)
    {f : Amp} (hf : Amplitude f) (horth : ∀ i, pairAmp (P.b i) f = 0) (v : H.E) :
    let Q := (spectatorSpan S P).topologicalClosure.starProjection
    Q (S.displacement f v) = S.displacement f (Q v) := by
  intro Q
  let D := unitaryOp (S.displacement f)
  have hOp : Q * D = D * Q := by
    apply onTotal S.total
    rintro ⟨g,hg⟩
    change Q (S.displacement f (S.expVec g)) = S.displacement f (Q (S.expVec g))
    have hg₀ := amplitude_sub hg (modeProject_valid P g)
    have hproj : P.project (f+g) = P.project g := by
      unfold DS.Modes.project
      apply Finset.sum_congr rfl
      intro i _
      rw [pair_add_right hf hg (P.valid i), horth, zero_add]
    have hCoeff : shiftCoeff f g = shiftCoeff f (g - P.project g) := by
      unfold shiftCoeff
      rw [pairSubRight hg (modeProject_valid P g) hf, spectator_pair_project P hf horth, sub_zero]
    rw [S.ordinary hf hg, map_smul, spectator_projection_exp S P (amplitude_add hf hg),
      spectator_projection_exp S P hg, S.ordinary hf hg₀, hproj, hCoeff, add_sub_assoc]
  exact DFunLike.congr_fun hOp v

private theorem norm_ordinaryPhase (f g : Amp) : ‖ordinaryPhase f g‖ = 1 := by
  unfold ordinaryPhase
  rw [neg_mul, mul_comm Complex.I, ← neg_mul, ← Complex.ofReal_neg]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem projection_column_norm (S : Sectors H) (P : DS.Modes)
    (z : MeshSpace P) (v : H.E) :
    let Q := (spectatorSpan S P).topologicalClosure.starProjection
    ‖regularCoherentProjection S P z v‖ = ‖Q (S.displacement (-P.vector z) v)‖ := by
  intro Q
  let D := S.displacement (P.vector z)
  change ‖D (Q ((unitaryOp D).adjoint v))‖ = _
  have hD : (unitaryOp D).adjoint = unitaryOp D.symm := D.adjoint_eq_symm
  rw [D.norm_map, hD, S.displacement_symm (modeVector_valid P z)]
  rfl

private theorem vector_sub (P : DS.Modes) (u v : MeshSpace P) :
    P.vector (u-v) = P.vector u - P.vector v := by
  simp only [DS.Modes.vector, PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib]

private theorem projection_displacement_norm (S : Sectors H) (P : DS.Modes)
    {f : Amp} (hf : Amplitude f) (z : MeshSpace P) (v : H.E) :
    ‖regularCoherentProjection S P z (S.displacement f v)‖ =
      ‖regularCoherentProjection S P (z - label P f) v‖ := by
  let Q := (spectatorSpan S P).topologicalClosure.starProjection
  let g := f - P.project f
  let b := - P.vector (z - label P f)
  have hg : Amplitude g := amplitude_sub hf (modeProject_valid P f)
  have hb : Amplitude b := amplitude_neg (modeVector_valid P _)
  have horth (i : Fin P.d) : pairAmp (P.b i) g = 0 := by
    dsimp only [g]
    rw [pairSubRight hf (modeProject_valid P f) (P.valid i), modeProject_pair P i, sub_self]
  have hEq : -P.vector z + f = g + b := by
    dsimp only [g,b]
    rw [vector_sub, show P.vector (label P f) = P.project f from rfl]
    abel
  rw [projection_column_norm, projection_column_norm]
  change ‖Q (S.displacement (-P.vector z) (S.displacement f v))‖ = ‖Q (S.displacement b v)‖
  rw [S.displacement_mul (amplitude_neg (modeVector_valid P z)) hf, map_smul, norm_smul,
    norm_ordinaryPhase, one_mul, hEq]
  have h := congrArg (fun w => ‖Q w‖) (S.displacement_mul hg hb v)
  rw [map_smul, norm_smul, norm_ordinaryPhase, one_mul,
    spectator_displacement_commutes S P hg horth, LinearIsometryEquiv.norm_map] at h
  exact h.symm

/-- Translating the complete coherent projection moves just the mesh
centre. The complementary Weyl displacement commutes with its spectator
projection. -/
theorem coherent_projection_displacement_diagonal (F : Fock H hbar) (P : DS.Modes)
    {f : Amp} (hf : Amplitude f) (z : MeshSpace P) (v : H.E) :
    let S := NativeAntiWickOperator.sectors F
    ⟪F.D f v, regularCoherentProjection S P z (F.D f v)⟫_ℂ =
      ⟪v, regularCoherentProjection S P (z - label P f) v⟫_ℂ := by
  intro S
  rw [physicalWeyl_eq F hf]
  change ⟪S.displacement f v, regularCoherentProjection S P z (S.displacement f v)⟫_ℂ = _
  let T := S.fock 1
  have hLeft := projection_diag T P z (S.displacement f v)
  have hRight := projection_diag T P (z - label P f) v
  change ⟪S.displacement f v, regularCoherentProjection S P z (S.displacement f v)⟫_ℂ =
    (‖regularCoherentProjection S P z (S.displacement f v)‖ ^ 2 : ℝ) at hLeft
  change ⟪v, regularCoherentProjection S P (z - label P f) v⟫_ℂ =
    (‖regularCoherentProjection S P (z - label P f) v‖ ^ 2 : ℝ) at hRight
  rw [hLeft, hRight, projection_displacement_norm S P hf]

/-- The exact coherent integral after displacement is the anti-Wick
operator with its symbol translated by the projected displacement. -/
theorem coherent_operator_displacement (F : Fock H hbar) (P : DS.Modes)
    {f : Amp} (hf : Amplitude f) {B : MeshSpace P → ℝ} (hB : Continuous B)
    (hK : HasCompactSupport B)
    (hK' : HasCompactSupport (fun z => B (z + label P f))) :
    let T := (NativeAntiWickOperator.sectors F).fock 1
    conjugate (F.D f).symm (NativeAntiWickOperator.operator T P B hB hK) =
      NativeAntiWickOperator.operator T P (fun z => B (z + label P f))
        (hB.comp (continuous_id.add continuous_const)) hK' := by
  intro T
  apply operatorDiag
  intro v
  let D := F.D f
  let M := NativeAntiWickOperator.operator T P B hB hK
  let M' := NativeAntiWickOperator.operator T P (fun z => B (z + label P f))
    (hB.comp (continuous_id.add continuous_const)) hK'
  change ⟪v, D.symm (M (D v))⟫_ℂ = ⟪v, M' v⟫_ℂ
  rw [← D.inner_map_map v (D.symm (M (D v))), D.apply_symm_apply]
  show ⟪D v, M (D v)⟫_ℂ = ⟪v, M' v⟫_ℂ
  rw [operator_pair T P hB hK, operator_pair T P _ hK']
  let S := NativeAntiWickOperator.sectors F
  change (∫ z, (B z / Real.pi ^ P.d) •
    ⟪F.D f v, regularCoherentProjection S P z (F.D f v)⟫_ℂ) =
    ∫ z, (B (z + label P f) / Real.pi ^ P.d) • ⟪v, regularCoherentProjection S P z v⟫_ℂ
  have hDiag (z : MeshSpace P) :
      ⟪F.D f v, regularCoherentProjection S P z (F.D f v)⟫_ℂ =
        ⟪v, regularCoherentProjection S P (z - label P f) v⟫_ℂ :=
    coherent_projection_displacement_diagonal F P hf z v
  let I (z : MeshSpace P) : ℂ := (B z / Real.pi ^ P.d) •
    ⟪v, regularCoherentProjection S P (z - label P f) v⟫_ℂ
  calc
    _ = ∫ z, I z := integral_congr_ae <| Filter.Eventually.of_forall fun z => by
      rw [hDiag z]
    (∫ z, I z) = ∫ z, I (z + label P f) := (integral_add_right_eq_self I _).symm
    _ = _ := by simp [I]

end QG.Scalar.Geometry.PhysicalAntiWickDisplacement
