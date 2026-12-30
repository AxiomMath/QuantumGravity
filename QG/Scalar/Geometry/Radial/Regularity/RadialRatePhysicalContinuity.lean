import QG.Scalar.Geometry.Radial.Evolution.RadialCompletedGenerator

/-! Strong continuity recovered from the ordinary ADM derivative words. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow QG.Approximation
open private physicalRows physicalRows_antilipschitz from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalPhaseLimit
open private strong_readout_eq from QG.Scalar.Geometry.Radial.Evolution.RadialLinearPhaseTime
open private projected_spatial_word_weak from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricFull

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

abbrev NativeRateRows := Option Axis → ScalarModel.Component → Function3

private def nativeWordL2 (N : NativeRateRows)
    (hN : ∀ a c, SpatialLpJets 2 6 (N a c))
    (a : Option Axis) (c : ScalarModel.Component) (l : List Axis) (hl : l.length ≤ 6) : RealL2 :=
  match c with
  | .inr _ => ((hN a sc).mem l hl).toLp (spatialDerivative (N a sc) l)
  | .inl (i,j) => (spatialTT.starProjection
    (spatialTensorL2 (fun x => Matrix.of fun p q => spatialDerivative (N a (tt p q)) l x)
      (fun p q => (hN a (tt p q)).mem l hl))) (i,j)

private theorem native_word_eq (A : Canonical.BH.Continuation g J)
    (s : ℝ) (w : Amp) (F : Phase) (hF : RadialAffinePhaseRate A s w F)
    (N : NativeRateRows) (hN : ∀ a c, SpatialLpJets 2 6 (N a c))
    (hScalar : ∀ a x, HasDerivAt (fun u => radialAffineScalarRate A s w a u x) (N a sc x) 0)
    (hMomentum : ∀ p q x, HasDerivAt (fun u => units.kappa * (radialAffineGenerator A s w u x).momentum p q)
      (N none (tt p q) x) 0)
    (hGradient : ∀ a p q x, HasDerivAt (fun u =>
      partialD (fun y => units.kappa⁻¹ * (radialAffineGenerator A s w u y).metric p q) a x)
      (N (some a) (tt p q) x) 0) :
    ∀ a c l hl, radialLinearWord F c a l hl = nativeWordL2 N hN a c l hl := by
  intro a c l hl
  rcases c with ⟨p,q⟩ | ⟨⟩
  · apply radial_linear_word_eq_of_zero F (tt p q) a (nativeWordL2 N hN a (tt p q)) _ _ l hl
    · cases a with
      | none =>
        exact congrArg (fun U : TensorL2 => U (p,q)) (hF.momentum _ (fun i j => hN none (tt i j)) hMomentum)
      | some a =>
        exact hF.gradient a _ (fun i j => (hN (some a) (tt i j)).value) (hGradient a) p q
    · exact projected_spatial_word_weak (fun i j => hN a (tt i j)) p q
  · exact radial_linear_word_eq_of_spatial F sc a (N a sc) (hN a sc)
      (hF.scalar a _ (hN a sc).value (hScalar a)) l hl

/-- Completion and physical TT screening preserve strong temporal
continuity of the literal uncommuted rates and their ordered words. -/
theorem radial_affine_phase_rate_continuousAt_of_native_words
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (F : ℝ → Phase)
    (hF : ∀ᶠ s in 𝓝 t, F s ∈ freeSpace ∧ RadialAffinePhaseRate A s w (F s))
    (N : ℝ → NativeRateRows) (hN : ∀ s a c, SpatialLpJets 2 6 (N s a c))
    (hRate : ∀ᶠ s in 𝓝 t,
      (∀ a x, HasDerivAt (fun u => radialAffineScalarRate A s w a u x) (N s a sc x) 0) ∧
      (∀ p q x, HasDerivAt
        (fun u => units.kappa * (radialAffineGenerator A s w u x).momentum p q)
        (N s none (tt p q) x) 0) ∧
      (∀ a p q x, HasDerivAt (fun u =>
        partialD (fun y => units.kappa⁻¹ * (radialAffineGenerator A s w u y).metric p q) a x)
        (N s (some a) (tt p q) x) 0))
    (hWords : ∀ a c l hl, ContinuousAt
      (fun s => ((hN s a c).mem l hl).toLp (spatialDerivative (N s a c) l)) t) :
    ContinuousAt F t := by
  let Q (s : ℝ) : freeSpace := projectToFree (F s)
  have hQread : (fun s => (Q s : Phase)) =ᶠ[𝓝 t] F :=
    hF.mono fun s hs => freeProjection_eq_of_mem hs.1
  have hNative (a : Option Axis) (c : ScalarModel.Component) (l : List Axis) (hl : l.length ≤ 6) :
      ContinuousAt (fun s => nativeWordL2 (N s) (hN s) a c l hl) t := by
    rcases c with ⟨p,q⟩ | ⟨⟩
    · let Z (s : ℝ) := spatialTensorL2 (fun x => Matrix.of fun i j => spatialDerivative (N s a (tt i j)) l x)
        (fun i j => (hN s a (tt i j)).mem l hl)
      have hZ : ContinuousAt Z t := by
        change ContinuousAt
          ((WithLp.toLp 2) ∘ fun s : ℝ => fun ij : Axis × Axis =>
            ((hN s a (tt ij.1 ij.2)).mem l hl).toLp (spatialDerivative (N s a (tt ij.1 ij.2)) l)) t
        exact (PiLp.continuous_toLp 2 _).continuousAt.comp
          (continuousAt_pi.mpr fun ij => hWords a (tt ij.1 ij.2) l hl)
      let R := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Axis × Axis => RealL2) (p,q) ∘L
        spatialTT.starProjection
      exact R.continuous.continuousAt.comp hZ
    · exact hWords a sc l hl
  have hRows : ContinuousAt (fun s => physicalRows (Q s)) t := by
    apply continuousAt_pi.mpr
    intro i
    rcases i with ⟨⟨l,c⟩,a⟩
    have hl : (List.ofFn l.2).length ≤ 6 := by
      simpa only [List.length_ofFn,Nat.lt_succ_iff] using l.1.isLt
    apply (hNative a c (List.ofFn l.2) hl).congr_of_eventuallyEq
    filter_upwards [hRate,hF,hQread] with s hs hsF hsQ
    change radialRawProfileSixCLM ((l,c),a) (Q s : Phase) =
      nativeWordL2 (N s) (hN s) a c (List.ofFn l.2) hl
    rw [show (Q s : Phase) = F s from hsQ, strong_readout_eq]
    exact native_word_eq A s w (F s) hsF.2 (N s) (hN s) hs.1 hs.2.1 hs.2.2 a c _ hl
  have hQ : ContinuousAt Q t :=
    (physicalRows_antilipschitz.isUniformEmbedding physicalRows.uniformContinuous).isEmbedding.tendsto_nhds_iff.mpr hRows
  exact (continuous_subtype_val.continuousAt.comp hQ).congr_of_eventuallyEq hQread.symm

end QG.Scalar.Geometry.Dirichlet
