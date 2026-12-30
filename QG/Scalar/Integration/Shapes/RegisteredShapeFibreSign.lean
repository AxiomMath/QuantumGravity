import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign
import QG.Scalar.Geometry.Normalization.Blocks
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalPrecut

/-! Scalar reflection reduces the original old multiplet band and the physical precut fibre. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.Precut
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic.PhysicalOldBand (fockSpace oldBand)
open private oldMode_smul oldTest_smul from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOldBand
open private commute_of_preserves preserve_span from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOldBandFock

set_option autoImplicit false

private def modeSign (j : Null.ModeIndex) : ℂ := if j.type = .scalar then -1 else 1

private theorem sign_oldMode (c : Constants) (H : Null.Harmonics) (j : Null.ModeIndex)
    (g : Wave) : signAmp (oldMode c H j g) = oldMode c H j (modeSign j • g) := by
  rw [oldMode_smul]
  funext k i
  rcases i with i | ⟨⟩ <;> by_cases h : j.type = .scalar <;>
    simp [modeSign, signAmp, oldMode, dilate, mode, angularFiber, sc, h, Pi.smul_apply, smul_eq_mul]

private theorem oldAmplitude_sign {c : Constants} {H : Null.Harmonics}
    {s : IdleLaw.Setting} {L : Finset Multiplet} {f : Amp} (hf : oldAmplitude c H s L f) :
    oldAmplitude c H s L (signAmp f) := by
  intro ε hε
  obtain ⟨n, j, g, hg, he⟩ := hf ε hε
  refine ⟨n, j, fun k => modeSign (j k) • g k,
    fun k => ⟨oldTest_smul s L (hg k).1 _, ?_⟩, ?_⟩
  · rw [← sign_oldMode]
    exact sign_valid (hg k).2
  · simp_rw [← sign_oldMode]
    change normAmp (Geometry.signAmpLinear f -
      ∑ k, Geometry.signAmpLinear (oldMode c H (j k) (g k))) ≤ ε
    rw [← map_sum, ← map_sub]
    change normAmp (signAmp (f - ∑ k, oldMode c H (j k) (g k))) ≤ ε
    simpa only [normAmp, sign_pair] using he

variable {c : Constants}

/-- The old multiplet projection commutes with scalar reflection on the full Fock space. -/
theorem oldBand_sign (x : Realized c) (H : Null.Harmonics) (s : IdleLaw.Setting)
    (L : Finset Multiplet) :
    Commute (oldBand x H s L) (unitaryOp x.θ.boundary.symmetry.sign) := by
  let T := x.θ.boundary.symmetry
  have h := show ∀ v ∈ fockSpace x H s L, unitaryOp T.sign v ∈ fockSpace x H s L by
    apply preserve_span
    intro f hf ho
    change T.sign (x.F.expVec f) ∈ fockSpace x H s L
    rw [T.onSign f hf]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨_, ⟨sign_valid hf, oldAmplitude_sign ho⟩, rfl⟩)
  apply commute_of_preserves x H s L _ h
  rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp (QG.Scalar.Binding.RowSign.sign_selfAdjoint T)]
  exact h

private theorem diagonal_commutes_sign (x : Realized c) (A : Op x.H)
    (selected : ∀ n, Shell n → Prop)
    (hA : ∀ n v, ∀ᵐ k ∂volume,
      x.F.wave n (A v) k = if selected n k then x.F.wave n v k else 0) :
    Commute A (unitaryOp x.θ.boundary.symmetry.sign) := by
  let T := x.θ.boundary.symmetry
  apply ContinuousLinearMap.ext
  intro v
  change A (T.sign v) = T.sign (A v)
  apply (QG.Scalar.Binding.RowTableSpectrum.sectors x).ext
  intro n
  filter_upwards [hA n (T.sign v), hA n v, QG.Scalar.Binding.RowSign.wave_sign T n v,
    QG.Scalar.Binding.RowSign.wave_sign T n (A v)] with k h₁ h₂ hs ht
  funext σ
  change x.F.wave n (A (T.sign v)) k σ = x.F.wave n (T.sign (A v)) k σ
  rw [h₁, ht σ, h₂]
  by_cases h : selected n k <;> simp only [h, ite_true, ite_false, hs, Pi.zero_apply, mul_zero]

private theorem energyCut_sign (x : Realized c) (s : IdleLaw.Setting) (price : ℝ) :
    Commute (energyCut x s price) (unitaryOp x.θ.boundary.symmetry.sign) := by
  let E : Set ℝ := {e | |e / c.mass - price| ≤ (r s.1) ^ (1 / 4 : ℝ)}
  have hE : MeasurableSet E :=
    measurableSet_le ((continuous_id.div_const _).sub continuous_const).abs.measurable
      measurable_const
  change Commute (x.F.energy.P E) _
  rw [x.F.totalEnergy E hE]
  exact diagonal_commutes_sign x _ (fun _ k => freeTotal c.hbar k ∈ Prod.fst ⁻¹' E)
    (x.F.particles _ (measurable_fst hE))

private theorem numberCut_sign (x : Realized c) (s : IdleLaw.Setting) :
    Commute (numberCut x s) (unitaryOp x.θ.boundary.symmetry.sign) :=
  diagonal_commutes_sign x _ (fun n _ => (n : ℝ) ∈ Icc 0 (r s.1 ^ (17 / 8 : ℝ)))
    (x.F.count _ measurableSet_Icc)

/-- Scalar reflection commutes with all three cuts in the selected physical precut fibre. -/
theorem precut_fibre_sign {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
    (P : QG.Canonical.BH.IdleLaw.Opening B s) :
    Commute (QG.Scalar.Microscopic.PhysicalPrecut.openingData P).fibre (unitaryOp x.θ.boundary.symmetry.sign) := by
  change Commute (energyCut x s _ * numberCut x s * oldBand x B.H s _) _
  exact ((energyCut_sign x s _).mul_left (numberCut_sign x s)).mul_left (oldBand_sign x B.H s _)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
