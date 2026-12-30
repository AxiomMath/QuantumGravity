import QG.Scalar.Fields.Energy.Traces.RegularEnergyFiniteOrbit
import QG.Scalar.Laboratory.NewtonMomentumReversal
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeStageAssembly

/-! Covariance of the exact centred radial preparation and its stationary
canonical action on the finite scalar-sign and momentum-reversal orbit. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ComplexConjugate Pointwise

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.FractionSymbol
  QG.Canonical.BH.RegularFlow QG.Scalar.Geometry
open ScalarModel.BH (Schedule units)

open private regularEnergy_scalar_sign regularEnergy_scalar_mate
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyProbeSymmetry
open private regularEnergyStageProject_scalar_sign regularEnergyStageWeight_congr
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyFiniteOrbit
open private reverseAux stationary_mate action_mate
  from QG.Scalar.Laboratory.NewtonMomentumReversal
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option maxHeartbeats 700000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

private def regularEnergyAntipodal : Angle ≃ₜ Angle :=
  { toEquiv := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
    continuous_toFun := continuous_neg
    continuous_invFun := continuous_neg }

private theorem regularEnergyAntipodal_measurePreserving :
    MeasurePreserving regularEnergyAntipodal solid solid := by
  let N := regularEnergyAntipodal
  let μ : Measure Space3 := volume
  refine ⟨N.measurable, ?_⟩
  ext s hs
  change Measure.map N μ.toSphere s = μ.toSphere s
  rw [Measure.map_apply N.measurable hs, μ.toSphere_apply' (N.measurable hs), μ.toSphere_apply' hs]
  have hs' : Ioo (0 : ℝ) 1 • (Subtype.val '' (N ⁻¹' s)) =
      (fun k : Space3 => -k) ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext k
    simp only [mem_preimage, Set.mem_smul, mem_image]
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨r, hr, ↑(-x : Angle), ⟨-x, hx, rfl⟩, by simp⟩
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, he⟩
      refine ⟨r, hr, ↑(-x : Angle), ⟨-x, ?_, rfl⟩, ?_⟩
      · change -(-x) ∈ s
        rwa [neg_neg]
      · simpa only [coe_neg_sphere, smul_neg, neg_neg] using congrArg Neg.neg he
  rw [hs']
  have hNeg : MeasurableEmbedding (fun k : Space3 => -k) :=
    (Homeomorph.neg Space3).measurableEmbedding
  rw [← hNeg.map_apply, (Measure.measurePreserving_neg μ).map_eq]

private theorem regularEnergy_spherical_sign (z : Amp) :
    spherical (signAmp z) = signAmp (spherical z) := by
  funext k a
  cases a <;> simp [spherical, signAmp, sc, integral_neg, neg_div]

private theorem regularEnergy_spherical_mate (z : Amp) :
    spherical (realMate z) = realMate (spherical z) := by
  funext k a
  cases a with
  | inl q => simp [spherical, realMate]
  | inr u =>
    cases u
    change (∫ n : Angle, conj (z (-(‖k‖ • n.val)) sc) ∂solid) / ↑(4 * Real.pi) =
      conj ((∫ n : Angle, z (‖-k‖ • n.val) sc ∂solid) / ↑(4 * Real.pi))
    rw [norm_neg, map_div₀, Complex.conj_ofReal, ← integral_conj]
    congr 1
    have h (n : Angle) : (regularEnergyAntipodal n : Space3) = -(n : Space3) := rfl
    simpa only [Function.comp_apply, h, smul_neg] using regularEnergyAntipodal_measurePreserving.integral_comp
        regularEnergyAntipodal.measurableEmbedding (fun n : Angle => conj (z (‖k‖ • n.val) sc))

private theorem regularEnergy_weighted_sign (z : Amp) (f : Space3 → ℝ) :
    weightedAmp (signAmp z) f = signAmp (weightedAmp z f) := by
  funext k a
  by_cases h : a = sc <;> simp [weightedAmp, signAmp, h]

private theorem regularEnergy_weighted_mate (z : Amp) (f : Space3 → ℝ)
    (hf : ∀ k, f (-k) = f k) :
    weightedAmp (realMate z) f = realMate (weightedAmp z f) := by
  funext k a
  simp [weightedAmp, realMate, hf, Complex.real_smul]

private theorem regularEnergyStageRadialData_congr {s : Schedule} {j : ℕ} (S : Stage s j)
    {z w : Amp} (h : scalar z = scalar w) : S.radialData z = S.radialData w := by
  have hW := regularEnergyStageWeight_congr S (Filter.EventuallyEq.of_eq h)
  have hc : centre S.probe S.cutoff z = centre S.probe S.cutoff w := by
    simp only [centre, normalization, hW]
  have he (k : Space3) : z k sc = w k sc :=
    congrFun (congrFun h k) sc
  funext k a
  cases a <;> simp [Stage.radialData, hc, spherical, weightedAmp, DS.translate, he]

theorem regularEnergyStageRadialData_sign {s : Schedule} {j : ℕ} (S : Stage s j) (z : Amp) :
    S.radialData (signAmp z) = signAmp (S.radialData z) := by
  have hW := regularEnergyStageWeight_sign S z
  have hc : centre S.probe S.cutoff (signAmp z) = centre S.probe S.cutoff z := by
    simp only [centre, normalization, hW]
  simp only [Stage.radialData, hc, regularEnergy_translate_sign, regularEnergy_weighted_sign,
    regularEnergy_spherical_sign]

theorem regularEnergyStageRadialData_mate {s : Schedule} {j : ℕ} (S : Stage s j)
    (π : Equiv.Perm (Fin S.count)) (hProbe : ∀ i, realMate (S.probe i) = S.probe (π i))
    (z : Amp) :
    S.radialData (realMate z) = realMate (S.radialData z) := by
  have hW := regularEnergyStageWeight_mate S π hProbe z
  have hc : centre S.probe S.cutoff (realMate z) = centre S.probe S.cutoff z := by
    simp only [centre, normalization, hW]
  simp only [Stage.radialData, hc, regularEnergy_translate_mate]
  rw [regularEnergy_weighted_mate _ (fun k => S.taper ‖k‖) (fun k => by rw [norm_neg]),
    regularEnergy_spherical_mate]

private theorem regularEnergy_toEnergy_sign (c : Constants) (z : Amp) :
    toEnergy c (signAmp z) = signAmp (toEnergy c z) :=
  regularEnergy_weighted_sign z _

private theorem regularEnergy_toEnergy_mate (c : Constants) (z : Amp) :
    toEnergy c (realMate z) = realMate (toEnergy c z) :=
  regularEnergy_weighted_mate z _ (fun k => by rw [norm_neg])

private theorem regularEnergy_sign_reflect (z : Amp) : signAmp z = ScalarParity.reflect z := by
  funext k a
  rcases a with ⟨i, j⟩ | ⟨⟩ <;> simp [signAmp, ScalarParity.reflect, sc]

/-- The paired action on the auxiliary lift leaves the lift unchanged
under scalar sign and reverses both longitudinal vectors under mate. -/
def regularEnergySignMateAux (g : Bool × Bool) (a : Aux) : Aux :=
  if g.2 then reverseAux a else a

/-- Both exact discrete actions transport stationarity at zero source
while preserving the value of the literal canonical action. -/
theorem regularEnergyStationary_signMate (g : Bool × Bool)
    {c : Constants} {z : Amp} {a : Aux} (h : Energy.Stationary c z 0 a) :
    Energy.Stationary c (regularEnergySignMate g z) 0 (regularEnergySignMateAux g a) ∧
      Energy.action c (regularEnergySignMate g z) 0 (regularEnergySignMateAux g a) =
        Energy.action c z 0 a := by
  have hs : Energy.Stationary c (signAmp z) 0 a := by
    rw [regularEnergy_sign_reflect]
    exact ScalarParity.stationary_reflect h
  have hS : Energy.action c (signAmp z) 0 a = Energy.action c z 0 a := by
    rw [regularEnergy_sign_reflect]
    exact ScalarParity.action_reflect c z 0 a
  rcases g with ⟨b, d⟩
  cases b <;> cases d
  exacts [⟨h, rfl⟩, ⟨stationary_mate h, action_mate c z a⟩, ⟨hs, hS⟩,
    ⟨stationary_mate hs, (action_mate c (signAmp z) a).trans hS⟩]

/-- The exact installed native matrix transports both discrete
symmetries through projection, the canonical probe centre, and the
actual tapered spherical preparation. -/
theorem regularEnergyStageProjectedPreparation_signMate {s : Schedule} {j : ℕ}
    (S : Stage s j) (hNative : ∀ w, Amplitude w → S.project w = nativeRadialPhysicalProject s j w)
    (π : Equiv.Perm (Fin S.count)) (hProbe : ∀ i, realMate (S.probe i) = S.probe (π i))
    (g : Bool × Bool) {z : Amp} (hz : Amplitude z) (y : Space3) :
    toEnergy units (S.radialData (S.project (DS.translate y (regularEnergySignMate g z)))) =
      regularEnergySignMate g (toEnergy units (S.radialData (S.project (DS.translate y z)))) := by
  have hSign (w : Amp) :
      toEnergy units (S.radialData (S.project (DS.translate y (signAmp w)))) =
        signAmp (toEnergy units (S.radialData (S.project (DS.translate y w)))) := by
    rw [regularEnergy_translate_sign, regularEnergyStageRadialData_congr S
      (regularEnergyStageProject_scalar_sign S _), regularEnergyStageRadialData_sign,
      regularEnergy_toEnergy_sign]
  have hMate {w : Amp} (hw : Amplitude w) :
      toEnergy units (S.radialData (S.project (DS.translate y (realMate w)))) =
        realMate (toEnergy units (S.radialData (S.project (DS.translate y w)))) := by
    rw [regularEnergy_translate_mate]
    have hv : Amplitude (DS.translate y w) := amplitude_translated hw y
    have hEq : S.project (realMate (DS.translate y w)) = realMate (S.project (DS.translate y w)) := by
      rw [hNative _ (mate_valid hv), hNative _ hv, nativeRadialPhysicalProject_mate s j hv]
    rw [hEq, regularEnergyStageRadialData_mate S π hProbe, regularEnergy_toEnergy_mate]
  rcases g with ⟨b, d⟩
  cases b <;> cases d
  exacts [rfl, hMate hz, hSign z, (hMate (sign_valid hz)).trans (congrArg realMate (hSign z))]

/-- A stationary lift for the actual radial preparation yields the
corresponding stationary lift and the exact same action on each projected
sign/mate input of the common mesh. -/
theorem regularEnergyStageProjectedStationary_signMate {s : Schedule} {j : ℕ}
    (S : Stage s j) (hNative : ∀ w, Amplitude w → S.project w = nativeRadialPhysicalProject s j w)
    (π : Equiv.Perm (Fin S.count)) (hProbe : ∀ i, realMate (S.probe i) = S.probe (π i))
    (g : Bool × Bool) {z : Amp} (hz : Amplitude z) (y : Space3) {a : Aux}
    (h : Energy.Stationary units (toEnergy units (S.radialData (S.project (DS.translate y z)))) 0 a) :
    let u := toEnergy units (S.radialData (S.project (DS.translate y z)))
    let u' := toEnergy units (S.radialData (S.project (DS.translate y (regularEnergySignMate g z))))
    let a' := regularEnergySignMateAux g a
    Energy.Stationary units u' 0 a' ∧ Energy.action units u' 0 a' = Energy.action units u 0 a := by
  dsimp only
  rw [regularEnergyStageProjectedPreparation_signMate S hNative π hProbe g hz y]
  exact regularEnergyStationary_signMate g h

end QG.Scalar.Fields
