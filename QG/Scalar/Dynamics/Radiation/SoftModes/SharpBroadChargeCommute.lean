import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadSymmetry

/-! Products of two weighted charge generators on the joint energy core. -/

noncomputable section

open Filter
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral
open private weightAmp_of_bound from QG.Scalar.Integration.Calibration.WeightedAnnihilationParseval
open private newtonChargeWeight_abs_le_cap from QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling
open private broad_weighted_displacement_commute from QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadSymmetry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The two charge insertions from a common amplitude commute as endomorphisms
of the joint core. -/
theorem broad_charge_commute (c : Constants) {L B t u : ℝ} {f : Amp} (hf : Amplitude f) :
    let S := completedSectors
    let J := S.jointEnergy c.hbar 1
    ∀ R T : Module.End ℂ (movingEnergyCore J),
      (∃ X : Spectrum completedHilbert,
        Stone X (fun s => S.displacement (s • (Complex.I • weightAmp (newtonChargeWeight c L B t) f))) ∧
        ∀ v, Graph X.operator v.1 (R v).1) →
      (∃ Y : Spectrum completedHilbert,
        Stone Y (fun s => S.displacement (s • (Complex.I • weightAmp (newtonChargeWeight c L B u) f))) ∧
        ∀ v, Graph Y.operator v.1 (T v).1) →
      R*T = T*R := by
  intro S J R T hR hT
  obtain ⟨X,hX,hR⟩ := hR
  obtain ⟨Y,hY,hT⟩ := hT
  let Core := movingEnergyCore J
  let U (s : ℝ) := S.displacement (s • (Complex.I • weightAmp (newtonChargeWeight c L B t) f))
  let W (q : ℝ) := S.displacement (q • (Complex.I • weightAmp (newtonChargeWeight c L B u) f))
  have hAmplitude (a : ℝ) : Amplitude (weightAmp (newtonChargeWeight c L B a) f) :=
    weightAmp_of_bound hf (newtonChargeWeight_measurable c L B a) (sq_nonneg (L*a))
      (newtonChargeWeight_abs_le_cap c L B a)
  have hComm (s q : ℝ) (z : completedHilbert.E) : U s (W q z) = W q (U s z) :=
    broad_weighted_displacement_commute S (hAmplitude t) (hAmplitude u) s q z
  have hTransport (q : ℝ) (v : Core) : Graph X.operator (W q v.1) (W q (R v).1) := by
    have hd := ((unitaryOp (W q)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      ((hX.2 _ _).mpr (hR v))
    change HasDerivAt (fun s => W q (U s v.1)) (W q (Complex.I • (R v).1)) 0 at hd
    rw [map_smul] at hd
    exact (hX.2 _ _).mp (hd.congr_of_eventuallyEq (.of_forall fun s => hComm s q v.1))
  have hSym := symmetricOfSelfAdjoint (X.real id measurable_id)
  have hOrder (a v : Core) : ⟪(R a).1, (T v).1⟫_ℂ = ⟪a.1, (T (R v)).1⟫_ℂ := by
    have hPair (q : ℝ) : ⟪(R a).1, W q v.1⟫_ℂ = ⟪a.1, W q (R v).1⟫_ℂ :=
      symmetricPair hSym (hR a) (hTransport q v)
    have h₁ := ((innerSL ℂ (R a).1).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      ((hY.2 _ _).mpr (hT v))
    have h₂ := ((innerSL ℂ a.1).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      ((hY.2 _ _).mpr (hT (R v)))
    change HasDerivAt (fun q => ⟪(R a).1, W q v.1⟫_ℂ)
      ⟪(R a).1, Complex.I • (T v).1⟫_ℂ 0 at h₁
    change HasDerivAt (fun q => ⟪a.1, W q (R v).1⟫_ℂ)
      ⟪a.1, Complex.I • (T (R v)).1⟫_ℂ 0 at h₂
    have he := (h₁.congr_of_eventuallyEq (.of_forall fun q => (hPair q).symm)).unique h₂
    simp only [inner_smul_right] at he
    exact mul_left_cancel₀ Complex.I_ne_zero he
  apply LinearMap.ext
  intro v
  change R (T v) = T (R v)
  let a := R (T v) - T (R v)
  have hZero : ⟪a.1,a.1⟫_ℂ = 0 := by
    change ⟪a.1,(R (T v) - T (R v)).1⟫_ℂ = 0
    rw [Submodule.coe_sub, inner_sub_right]
    exact sub_eq_zero.mpr ((symmetricPair hSym (hR a) (hR (T v))).symm.trans (hOrder a v))
  exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hZero))

end QG.Scalar.Dynamics.Radiation
