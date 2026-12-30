import QG.Scalar.Fields.Energy.Traces.RegularEnergyProbeSymmetry
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCover

/-! The finite sign and momentum-reversal orbit on the same coherent mesh.
Selected probe reality is used only for the original canonical weight. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
  QG.Scalar.Geometry.DifferenceProof
open ScalarModel.BH (Schedule)

open private regularEnergy_scalar_sign regularEnergy_scalar_mate
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyProbeSymmetry
open private regularEnergyTranslatedCoordinates regularEnergyTranslatedCoordinates_continuous
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyActiveCoordinates
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

/-- First scalar sign, then momentum reversal, with the original action
on every component of the Fourier amplitude. -/
def regularEnergySignMate : Bool × Bool → Amp → Amp
  | (false, false), z => z
  | (false, true), z => realMate z
  | (true, false), z => signAmp z
  | (true, true), z => realMate (signAmp z)

private theorem regularEnergySignMate_amplitude (g : Bool × Bool) {z : Amp} (hz : Amplitude z) :
    Amplitude (regularEnergySignMate g z) := by
  rcases g with ⟨b, d⟩
  cases b <;> cases d
  exacts [hz, mate_valid hz, sign_valid hz, mate_valid (sign_valid hz)]

private theorem regularEnergySignMate_affine (g : Bool × Bool) {m : ℕ}
    (z : Amp) (v : Fin m → Amp) (p : Fin m → ℝ) :
    regularEnergySignMate g (z + ∑ i, p i • v i) =
      regularEnergySignMate g z + ∑ i, p i • regularEnergySignMate g (v i) := by
  let S : Amp →ₗ[ℝ] Amp :=
    { toFun := signAmp
      map_add' := sign_add
      map_smul' := by
        intro r z
        funext k a
        by_cases h : a = sc <;> simp [signAmp, h] }
  let M : Amp →ₗ[ℝ] Amp :=
    { toFun := realMate
      map_add' := mate_add_apply
      map_smul' := by
        intro r z
        funext k a
        simp [realMate, Complex.real_smul] }
  let L : Amp →ₗ[ℝ] Amp :=
    (if g.2 then M else LinearMap.id).comp (if g.1 then S else LinearMap.id)
  have h (y : Amp) : L y = regularEnergySignMate g y := by
    rcases g with ⟨b, d⟩
    cases b <;> cases d <;> rfl
  simp only [← h, map_add, map_sum, map_smul]

private theorem regularEnergy_pair_neg (p z : Amp) : pairAmp p (-z) = -pairAmp p z := by
  simp only [pairAmp, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, integral_neg]

private theorem regularEnergyStageProject_scalar_sign {s : Schedule} {j : ℕ}
    (S : Stage s j) (z : Amp) :
    scalar (S.project (signAmp z)) = scalar (signAmp (S.project z)) := by
  have hneg (w : Amp) : S.project (-w) = -S.project w := by
    simp only [Stage.project, meshProject, regularEnergy_pair_neg, ← Pi.neg_def,
      Matrix.mulVec_neg, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  have hProject (w : Amp) : scalar (S.project w) = scalar (S.project (scalar w)) :=
    S.projectScalar w
  have hscalar (w : Amp) : scalar (-w) = -scalar w := by
    funext k a
    cases a <;> simp [scalar]
  rw [hProject (signAmp z), regularEnergy_scalar_sign z, hneg, hscalar, ← hProject z,
    regularEnergy_scalar_sign (S.project z)]

private theorem regularEnergyStagePower_congr {s : Schedule} {j : ℕ} (S : Stage s j)
    {z w : Amp} (h : scalar z =ᵐ[volume] scalar w) :
    probePower S.probe z = probePower S.probe w := by
  unfold probePower
  exact Finset.sum_congr rfl fun i _ => by
    rw [realFrame_pair_congr EventuallyEq.rfl h]

private theorem regularEnergyStageWeight_congr {s : Schedule} {j : ℕ} (S : Stage s j)
    {z w : Amp} (h : scalar z =ᵐ[volume] scalar w) :
    weight S.probe S.cutoff z = weight S.probe S.cutoff w := by
  funext y
  unfold weight
  congr 1
  apply regularEnergyStagePower_congr S
  rw [scalar_translate, scalar_translate]
  filter_upwards [h] with k hk
  funext a
  simp only [DS.translate, Pi.smul_apply, hk]

/-- Projected activation is exactly the same at each displacement on
the four canonical sign/mate inputs. The projection is the original
stage matrix, and reversal uses its existing scalar reality law. -/
theorem regularEnergyStageProjectedPower_signMate {s : Schedule} {j : ℕ}
    (S : Stage s j) (π : Equiv.Perm (Fin S.count))
    (hProbe : ∀ i, realMate (S.probe i) = S.probe (π i))
    (g : Bool × Bool) {z : Amp} (hz : Amplitude z) (y : Space3) :
    probePower S.probe (S.project (DS.translate y (regularEnergySignMate g z))) =
      probePower S.probe (S.project (DS.translate y z)) := by
  have hSign (w : Amp) :
      probePower S.probe (S.project (DS.translate y (signAmp w))) =
        probePower S.probe (S.project (DS.translate y w)) := by
    rw [regularEnergy_translate_sign, regularEnergyStagePower_congr S
      (.of_forall fun k => congrFun (regularEnergyStageProject_scalar_sign S _) k),
      regularEnergyCanonicalProbePower_sign]
  have hMate {w : Amp} (hw : Amplitude w) :
      probePower S.probe (S.project (DS.translate y (realMate w))) =
        probePower S.probe (S.project (DS.translate y w)) := by
    rw [regularEnergy_translate_mate]
    have h := S.reality (DS.translate y w) (amplitude_translated hw y)
    change scalar (S.project (realMate (DS.translate y w))) =ᵐ[volume]
      realMate (scalar (S.project (DS.translate y w))) at h
    rw [← regularEnergy_scalar_mate] at h
    rw [regularEnergyStagePower_congr S h, regularEnergyCanonicalProbePower_mate _ π hProbe]
  rcases g with ⟨b, d⟩
  cases b <;> cases d
  exacts [rfl, hMate hz, hSign z, (hMate (sign_valid hz)).trans (hSign z)]

/-- The *whole weight profile* at a projected translate, hence both
its Lebesgue normalizer and its first moment, is identical on the finite
sign/mate orbit. -/
theorem regularEnergyStageProjectedWeight_signMate {s : Schedule} {j : ℕ}
    (S : Stage s j) (π : Equiv.Perm (Fin S.count))
    (hProbe : ∀ i, realMate (S.probe i) = S.probe (π i))
    (g : Bool × Bool) {z : Amp} (hz : Amplitude z) (y : Space3) :
    weight S.probe S.cutoff (S.project (DS.translate y (regularEnergySignMate g z))) =
      weight S.probe S.cutoff (S.project (DS.translate y z)) := by
  have hSign (w : Amp) :
      weight S.probe S.cutoff (S.project (DS.translate y (signAmp w))) =
        weight S.probe S.cutoff (S.project (DS.translate y w)) := by
    rw [regularEnergy_translate_sign, regularEnergyStageWeight_congr S
      (.of_forall fun k => congrFun (regularEnergyStageProject_scalar_sign S _) k),
      regularEnergyStageWeight_sign]
  have hMate {w : Amp} (hw : Amplitude w) :
      weight S.probe S.cutoff (S.project (DS.translate y (realMate w))) =
        weight S.probe S.cutoff (S.project (DS.translate y w)) := by
    rw [regularEnergy_translate_mate]
    have h := S.reality (DS.translate y w) (amplitude_translated hw y)
    change scalar (S.project (realMate (DS.translate y w))) =ᵐ[volume]
      realMate (scalar (S.project (DS.translate y w))) at h
    rw [← regularEnergy_scalar_mate] at h
    rw [regularEnergyStageWeight_congr S h, regularEnergyStageWeight_mate S π hProbe]
  rcases g with ⟨b, d⟩
  cases b <;> cases d
  exacts [rfl, hMate hz, hSign z, (hMate (sign_valid hz)).trans (hSign z)]

/-- A single compact set covers all four active sign/mate inputs on the
original finite mesh. The original closed translation ball is enough.
The Lebesgue normalizer retains the same positive lower bound as on
the bounded undisplaced family of translated labels. -/
theorem regularEnergyCompact_signMate_active {m : ℕ} {s : Schedule} {j : ℕ}
    (S : Stage s j) (π : Equiv.Perm (Fin S.count))
    (hProbe : ∀ i, realMate (S.probe i) = S.probe (π i))
    (z : Amp) (v : Fin m → Amp) (hz : Amplitude z) (hv : ∀ i, Amplitude (v i))
    {J : Set (Fin m → ℝ)} (hJ : IsCompact J) (H lower : ℝ)
    (hRadius : ∀ p ∈ J, ∀ y : Space3,
      let w := z + ∑ i, p i • v i
      S.edge < probePower S.probe (S.project (DS.translate y w)) → y ∈ closedBall 0 H)
    (hD : ∀ p ∈ J, ∀ y ∈ closedBall (0 : Space3) H,
      let w := z + ∑ i, p i • v i
      lower ≤ normalization S.probe S.cutoff (S.project (DS.translate y w))) :
    ∃ K : Set (EuclideanSpace ℂ (Fin S.modes.d)), IsCompact K ∧
      (∀ c ∈ K, lower ≤ regularEnergyMeshLocal S.modes S.mesh
        (regularEnergyNormalization S.probe S.cutoff) c) ∧
      ∀ g p, p ∈ J → ∀ y : Space3,
        let w := regularEnergySignMate g (z + ∑ i, p i • v i)
        let c := WithLp.toLp 2 (fun i => pairAmp (S.modes.b i) (DS.translate y w))
        (y ∈ closedBall (0 : Space3) H → c ∈ K) ∧
        (S.edge < probePower S.probe (S.project (DS.translate y w)) → c ∈ K) := by
  let C (g : Bool × Bool) (py : (Fin m → ℝ) × Space3) :=
    regularEnergyTranslatedCoordinates S.modes
      (regularEnergySignMate g (z + ∑ i, py.1 i • v i)) py.2
  let B := J ×ˢ closedBall (0 : Space3) H
  have hB : IsCompact B := hJ.prod (isCompact_closedBall _ _)
  have hC (g : Bool × Bool) : Continuous (C g) := by
    unfold C
    simp_rw [regularEnergySignMate_affine]
    exact regularEnergyTranslatedCoordinates_continuous S.modes _ _
      (regularEnergySignMate_amplitude g hz) (fun i => regularEnergySignMate_amplitude g (hv i))
  let K := ⋃ g, C g '' B
  have hK : IsCompact K := isCompact_iUnion fun g => hB.image (hC g)
  have hw (p : Fin m → ℝ) : Amplitude (z + ∑ i, p i • v i) :=
    amplitude_add hz (amplitudeSum _ fun i _ => amplitudeReal _ (hv i))
  refine ⟨K, hK, ?_, ?_⟩
  · intro c hc
    obtain ⟨g, hc⟩ := mem_iUnion.mp hc
    obtain ⟨⟨p, y⟩, ⟨hp, hy⟩, rfl⟩ := hc
    change lower ≤ regularEnergyMeshLocal S.modes S.mesh (regularEnergyNormalization S.probe S.cutoff)
      (WithLp.toLp 2 (fun i => pairAmp (S.modes.b i)
        (DS.translate y (regularEnergySignMate g (z + ∑ i, p i • v i)))))
    rw [regularEnergyMeshLocal_at_label, regularEnergyNormalization_eq_stage]
    change lower ≤ ∫ a, weight S.probe S.cutoff
      (S.project (DS.translate y (regularEnergySignMate g (z + ∑ i, p i • v i)))) a
    rw [regularEnergyStageProjectedWeight_signMate S π hProbe g (hw p) y]
    exact hD p hp y hy
  · intro g p hp y
    have h (hy : y ∈ closedBall (0 : Space3) H) : C g (p, y) ∈ K :=
      mem_iUnion.mpr ⟨g, ⟨(p, y), ⟨hp, hy⟩, rfl⟩⟩
    refine ⟨h, fun ha => h (hRadius p hp y ?_)⟩
    exact (regularEnergyStageProjectedPower_signMate S π hProbe g (hw p) y) ▸ ha

end QG.Scalar.Fields
