import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAction
import QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth

/-! The Volume IV quotient on a registered compact native orbit chart. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.FractionSymbol
  QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (Schedule units)
open private taper_interval from QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

/-- The free term of the native fit uses the literal taper on both
quadratic slots. -/
def regularEnergyNativeFree {s : Schedule} {j : ℕ} (S : Stage s j) (z : Amp) : ℝ :=
  BH.e₀ (toEnergy units (weightedAmp z fun k => S.taper ‖k‖))

theorem regularEnergyNativeFree_contDiff {s : Schedule} {j : ℕ} (S : Stage s j) :
    ContDiff ℝ ∞ (regularEnergyMeshLocal S.modes S.mesh (regularEnergyNativeFree S)) := by
  let w (k : Space3) := Real.sqrt (units.hbar * ‖k‖) * S.taper ‖k‖
  have ht : Continuous S.taper := by
    have h : Continuous (fun t => 1 - (1 - S.taper t)) :=
      continuous_const.sub (S.taperStep.2.1 0).continuous
    simpa only [sub_sub_cancel] using h
  have hw : Measurable w := by unfold w; fun_prop
  have hbound (k : Space3) : |w k| ≤ Real.sqrt (units.hbar * s.band j) * bracket k ^ 0 := by
    rw [pow_zero, mul_one]
    by_cases hk : s.band j ≤ ‖k‖
    · have hzero : S.taper ‖k‖ = 0 := by linarith [S.taperStep.2.2.2.2 _ hk]
      simp only [w, hzero, mul_zero, abs_zero]
      exact Real.sqrt_nonneg _
    · have htaper := taper_interval S ‖k‖
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) htaper.1)]
      exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) htaper.2).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_of_not_ge hk) units.quantum.le))
  have hValid (i : Fin S.modes.d) : X 0 (S.modes.b i) := by
    have he : xWeight 0 (S.modes.b i) = S.modes.b i := by
      funext k
      simp [xWeight, weightedAmp]
    unfold X
    rw [he]
    exact S.modes.valid i
  have hW (i : Fin S.modes.d) : Amplitude (weightedAmp (S.modes.b i) w) :=
    (weighted_amplitude_of_X (hValid i) hw hbound).1
  have he (z : Amp) : regularEnergyNativeFree S z = 1 * BH.e₀ (weightedAmp z w) := by
    simp only [regularEnergyNativeFree, one_mul]
    congr 1
    funext k
    exact smul_smul _ _ _
  rw [show regularEnergyNativeFree S = (fun z => 1 * BH.e₀ (weightedAmp z w)) from funext he]
  exact regularEnergyWeightedFree_contDiff_mesh S.modes S.mesh w 1 hW

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Once the full inverse-shear inputs are registered on an open chart of
the selected solve, the positive native normalizer on the compact orbit
gives a compact extension of the prescribed quotient. On covered inputs
the resulting fit agrees after the original average. -/
theorem regularEnergyInverseShearCompactFit_exists {G : Type*} [MeasurableSpace G]
    (μ : Measure G) (orbit : G → Amp)
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {s : Schedule} {j : ℕ} (S : Stage s j) (inverseShear : Amp → Amp) {scale : ℝ}
    (hScale : 0 < scale) (n : ℕ) (hn : n ≠ 0)
    {d : ℝ} {B : ℕ → ℝ} (hBranch : onBranch (A.y t) (A.a t) 6 d B (A.solve t)) :
    ∃ ε > (0 : ℝ), ∀ {K U : Set (EuclideanSpace ℂ (Fin S.modes.d))},
      let y := fun c => dilatedEnergy scale⁻¹
        (regularEnergyInverseShearPrepare S inverseShear (S.project (S.modes.vector c)))
      let x := fun c => coordinates 6 (y c) - coordinates 6 (A.y t)
      IsCompact K → IsOpen U → K ⊆ U →
      (∀ c ∈ K, 0 < regularEnergyMeshLocal S.modes S.mesh
        (regularEnergyNormalization S.probe S.cutoff) c) →
      (∀ g y, S.edge < regularEnergyProbePower S.probe (S.project (DS.translate y (orbit g))) →
        WithLp.toLp 2 (fun i => pairAmp (S.modes.b i) (DS.translate y (orbit g))) ∈ K) →
      ContDiffOn ℝ n x U →
      (∀ c ∈ U, SmoothEnergy (y c) ∧ xNorm 6 (y c - A.y t) < d) →
      (∀ c ∈ U, x c ∈ Metric.ball 0 ε ∧ ∃ u : AuxiliarySlot → ScalarCompletion 6,
        u ∈ Metric.ball 0 ε ∧ A.solve t (y c) = phaseSixAuxiliary (A.a t) (x c,u)) →
      let prepare := regularEnergyInverseShearPrepare S inverseShear
      let F := fun z => Energy.action units (prepare z) 0 (dilatedSolve scale (A.solve t) (prepare z))
      let E := regularEnergyNativeFree S
      let Q := regularEnergyLocalQuotient S.probe S.cutoff F E
      ∃ B₀ : EuclideanSpace ℂ (Fin S.modes.d) → ℝ,
        ContDiff ℝ n B₀ ∧ HasCompactSupport B₀ ∧ tsupport B₀ ⊆ U ∧
        (∀ c, regularEnergyMeshLocal S.modes S.mesh (regularEnergyProbePower S.probe) c ≤
          S.edge → B₀ c = 0) ∧
        (∀ c ∈ K, B₀ =ᶠ[𝓝 c] regularEnergyMeshLocal S.modes S.mesh Q) ∧
        (∫ g, E (orbit g) + (∫ y : Space3, regularEnergyProbePower S.probe (DS.translate y (orbit g)) ^ 2 *
          B₀ (WithLp.toLp 2 (fun i => pairAmp (S.modes.b i) (DS.translate y (orbit g))))) ∂μ) =
          ∫ g, regularNativeEnergySymbol S.probe E Q S.project (orbit g) ∂μ := by
  obtain ⟨ε, hε, hAction⟩ := regularEnergyInverseShearAction_contDiffOn A t hC S inverseShear hScale
    n hn hBranch
  refine ⟨ε, hε, ?_⟩
  intro K U y x hK hU hKU hPositive hCover hx hOn hSmall prepare F E Q
  let D := regularEnergyMeshLocal S.modes S.mesh (regularEnergyNormalization S.probe S.cutoff)
  have hp (i : Fin S.count) : Amplitude (S.probe i) := (S.probes i).1.1
  let M := (regularEnergyMeshCoordinates S.modes S.mesh).restrictScalars ℝ
  have hA : ContDiff ℝ n (regularEnergyMeshLocal S.modes S.mesh (regularEnergyProbePower S.probe)) := by
    rw [regularEnergyMeshLocal_eq_comp]
    exact (regularEnergyProbePower_contDiff_modes S.modes hp n).comp M.contDiff
  have hD : ContDiff ℝ n D := by
    change ContDiff ℝ n (regularEnergyMeshLocal S.modes S.mesh (regularEnergyNormalization S.probe S.cutoff))
    rw [regularEnergyMeshLocal_eq_comp]
    exact (regularEnergyNormalization_contDiff_modes S.modes hp S.cutoffStep.2.1
      S.edgePositive S.cutoffStep.2.2.2.1 n).comp M.contDiff
  let V := U ∩ D ⁻¹' Ioi 0
  have hV : IsOpen V := hU.inter (isOpen_Ioi.preimage hD.continuous)
  have hKV : K ⊆ V := fun c hc => ⟨hKU hc, hPositive c hc⟩
  have hF : ContDiffOn ℝ n (regularEnergyMeshLocal S.modes S.mesh F) U :=
    hAction U hx hOn hSmall
  have hE : ContDiff ℝ n (regularEnergyMeshLocal S.modes S.mesh E) :=
    (regularEnergyNativeFree_contDiff S).of_le (by simp)
  obtain ⟨B₀, hB₀, hBc, hBU, hZero, hAgree⟩ := regularEnergyCompactSymbol_exists
    S.modes S.mesh S.probe S.cutoff F E hK hV hKV S.edgePositive (S.cutoffStep.2.1 n)
    S.cutoffStep.2.2.2.1 hA.contDiffOn (hF.mono inter_subset_left) hE.contDiffOn hD.contDiffOn
    (fun _ hz => ne_of_gt hz.2)
  refine ⟨B₀, hB₀, hBc, hBU.trans inter_subset_left, hZero, hAgree, ?_⟩
  apply regularEnergyCompactSymbol_average_fitted_eq μ orbit S.modes S.mesh S.probe S.cutoff F E
    S.cutoffStep.2.2.2.1 B₀ hZero
  intro g y hy
  have he := (hAgree _ (hCover g y hy)).eq_of_nhds
  rwa [regularEnergyMeshLocal_at_label] at he

end QG.Scalar.Fields
