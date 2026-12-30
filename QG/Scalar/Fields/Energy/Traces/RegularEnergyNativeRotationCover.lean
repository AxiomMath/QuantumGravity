import QG.Scalar.Fields.Energy.Traces.RegularEnergyRotationOrbit
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeDiscreteCover
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

/-! Compactness of the physical rest-rotation orbit in the full coherent
coordinates. Scalar pullbacks are used only for the native invariants. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.FractionSymbol
  QG.Scalar.Geometry QG.Scalar.Geometry.DifferenceProof QG.Scalar.Binding
open ScalarModel.BH (Schedule active r units)

open private amplitude_translated normAmp_translate_exact
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private regularEnergySignMate_amplitude from QG.Scalar.Fields.Energy.Traces.RegularEnergyFiniteOrbit
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private native_fractionGerm_amplitude from QG.Scalar.Geometry.Radial.Mesh.RadialMeshScalarCalibration
open private ampLp_sum from QG.Scalar.Geometry.Normalization.EpochProjection

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

private theorem regularEnergyTransform_scalar (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (z : Amp) :
    scalar (transformAmp A z) =ᵐ[volume] pullScalar (vacancyLorentzRotation A hA).val.symm z := by
  filter_upwards [ae_momentum_ne_zero] with k hk
  funext a
  rcases a with a | ⟨⟩
  · rfl
  exact vacancyLorentzRotation_scalar A hA z hk

private theorem regularEnergySignMate_norm (σ : Bool × Bool) (z : Amp) :
    normAmp (regularEnergySignMate σ z) = normAmp z := by
  rcases σ with ⟨b, d⟩
  cases b <;> cases d <;> simp [regularEnergySignMate, normAmp, sign_pair, mate_pair]

/-- If every bounded displacement and every active displacement in a
bounded label family has a positive normalization margin, its full
rest-Lorentz rotation orbit has the same margin on a single compact
set of the original complex coherent coordinates. -/
theorem regularEnergyCompact_restRotation {ι : Type*} {s : Schedule} {j : ℕ}
    (S : Stage s j) (hNative : ∀ w, Amplitude w → S.project w = nativeRadialPhysicalProject s j w)
    (z : ι → Amp) (hz : ∀ i, Amplitude (z i)) (C H lower : ℝ)
    (hbound : ∀ i, normAmp (z i) ≤ C)
    (hD : ∀ i y, y ∈ closedBall (0 : Space3) H ∨
        S.edge < probePower S.probe (S.project (DS.translate y (z i))) →
      lower ≤ normalization S.probe S.cutoff (S.project (DS.translate y (z i)))) :
    ∃ K : Set (EuclideanSpace ℂ (Fin S.modes.d)), IsCompact K ∧
      (∀ c ∈ K, lower ≤ regularEnergyMeshLocal S.modes S.mesh
        (regularEnergyNormalization S.probe S.cutoff) c) ∧
      ∀ i (A : Lorentz), A.L (1, 0) = (1, 0) → ∀ y,
        let w := DS.translate y (transformAmp A (z i))
        let c := WithLp.toLp 2 (fun k => pairAmp (S.modes.b k) w)
        (y ∈ closedBall (0 : Space3) H → c ∈ K) ∧
        (S.edge < probePower S.probe (S.project w) → c ∈ K) := by
  let coord (i : ι) (A : Lorentz) (y : Space3) :=
    WithLp.toLp 2 (fun k => pairAmp (S.modes.b k) (DS.translate y (transformAmp A (z i))))
  let D := regularEnergyMeshLocal S.modes S.mesh (regularEnergyNormalization S.probe S.cutoff)
  let B := {c | ∃ i A y, A.L (1, 0) = (1, 0) ∧
    (y ∈ closedBall (0 : Space3) H ∨
      S.edge < probePower S.probe (S.project (DS.translate y (transformAmp A (z i))))) ∧
    c = coord i A y}
  let box : Set (Fin S.modes.d → ℂ) := univ.pi fun k =>
    closedBall 0 (normAmp (S.modes.b k) * C)
  have hbox := (isCompact_univ_pi fun k : Fin S.modes.d =>
    isCompact_closedBall (0 : ℂ) (normAmp (S.modes.b k) * C)).image
      (PiLp.continuous_toLp 2 (fun _ : Fin S.modes.d => ℂ))
  have hB : B ⊆ WithLp.toLp 2 '' box := by
    rintro _ ⟨i, A, y, _, _, rfl⟩
    refine ⟨_, mem_univ_pi.mpr fun k => ?_, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    refine (pair_bound (S.modes.valid k) (amplitude_translated (transform_valid A (hz i)) y)).trans ?_
    rw [normAmp_translate_exact]
    have hnorm : normAmp (transformAmp A (z i)) = normAmp (z i) := by
      rw [normAmp, transform_pair A (hz i) (hz i), ← normAmp]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (hbound i) (Real.sqrt_nonneg _)
  have hBc : IsCompact (closure B) :=
    hbox.of_isClosed_subset isClosed_closure (closure_minimal hB hbox.isClosed)
  have hDc : Continuous D := by
    change Continuous (regularEnergyMeshLocal S.modes S.mesh (regularEnergyNormalization S.probe S.cutoff))
    rw [regularEnergyMeshLocal_eq_comp]
    exact (regularEnergyNormalization_contDiff_modes S.modes
      (fun k => (S.probes k).1.1) S.cutoffStep.2.1 S.edgePositive S.cutoffStep.2.2.2.1 0).continuous.comp
        (regularEnergyMeshCoordinates S.modes S.mesh).continuous
  refine ⟨closure B, hBc, ?_, ?_⟩
  · apply closure_minimal _ (isClosed_le continuous_const hDc)
    rintro _ ⟨i, A, y, hA, hy, rfl⟩
    change lower ≤ regularEnergyMeshLocal S.modes S.mesh
      (regularEnergyNormalization S.probe S.cutoff) (coord i A y)
    dsimp only [coord]
    rw [regularEnergyMeshLocal_at_label, regularEnergyNormalization_eq_stage]
    change lower ≤ normalization S.probe S.cutoff (S.project (DS.translate y (transformAmp A (z i))))
    let U := (vacancyLorentzRotation A hA).val.symm
    have h := regularEnergyTransform_scalar A hA (z i)
    rw [regularEnergyNativeProjectedNormalization_rotation S hNative U (hz i) h y]
    apply hD i (U y)
    rcases hy with hy | hy
    · exact Or.inl (by simpa only [mem_closedBall, dist_zero_right, U.norm_map] using hy)
    · exact Or.inr (regularEnergyNativeProjectedPower_rotation S hNative U (hz i) h y ▸ hy)
  · intro i A hA y
    exact ⟨fun hy => subset_closure ⟨i, A, y, hA, Or.inl hy, rfl⟩,
      fun hy => subset_closure ⟨i, A, y, hA, Or.inr hy, rfl⟩⟩

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- One compact set in the unchanged native modes covers the sign, mate
and full rest-Lorentz rotation orbit of a sufficiently small native annular
parameter ball. The canonical action on the bounded translation ball is
the one from the transported stationary lift at the inverse-rotated
displacement. -/
theorem regularEnergyNativeRotationCover_exists
    (A : Continuation g J) (t : ℝ) {s : Schedule} (S : ∀ j, Stage s j) :
    ∃ n : ℕ, ∃ probes : Fin n → Amp, ∃ e : ℝ, ∃ he : 0 < e,
    ∃ hp : ∀ i, Annular (probes i) ∧ scalar (probes i) = probes i ∧ radialScalar (probes i),
    (∃ π : Equiv.Perm (Fin n), ∀ i, realMate (probes i) = probes (π i)) ∧
    let T (j : ℕ) := stageWithNativeProbes (nativeRadialPhysicalStage (S j)) (S 0) probes he hp
    ∃ lower > (0 : ℝ), ∃ H ≥ (0 : ℝ),
      ∀ m (v : Fin m → Amp), (∀ i, Annular (v i)) →
        ∀ᶠ R in atTop, ∀ j, active R j →
          ∃ η > (0 : ℝ), ∃ K : Set (EuclideanSpace ℂ (Fin (T j).modes.d)),
            IsCompact K ∧
            (∀ c ∈ K, lower ≤ regularEnergyMeshLocal (T j).modes (T j).mesh
              (regularEnergyNormalization (T j).probe (T j).cutoff) c) ∧
            ∀ p ∈ closedBall (0 : Fin m → ℝ) η, ∀ σ (L : Lorentz)
              (hL : L.L (1, 0) = (1, 0)) (y : Space3),
              let U := (vacancyLorentzRotation L hL).val.symm
              let z := native R j (A.y t + ∑ i, p i • toEnergy units (v i))
              let w := transformAmp L (regularEnergySignMate σ z)
              let c := WithLp.toLp 2 (fun i => pairAmp ((T j).modes.b i) (DS.translate y w))
              (y ∈ closedBall (0 : Space3) H → c ∈ K) ∧
              ((T j).edge < probePower (T j).probe ((T j).project (DS.translate y w)) → c ∈ K) ∧
              (y ∈ closedBall (0 : Space3) H →
                let u := toEnergy units ((T j).radialData ((T j).project (DS.translate (U y) z)))
                let u' := toEnergy units ((T j).radialData ((T j).project (DS.translate y w)))
                let a := dilatedSolve (R / r j) (A.solve t) u
                let a' := regularEnergySignMateAux σ a
                Energy.Stationary units u' 0 a' ∧
                  Energy.action units u' 0 a' = Energy.action units u 0 a) := by
  obtain ⟨n, probes, e, he, hp, hMate, lower, hlower, H, hH, hCover⟩ :=
    regularEnergyNativeDiscreteCover_exists A t S
  let T (j : ℕ) := stageWithNativeProbes (nativeRadialPhysicalStage (S j)) (S 0) probes he hp
  have hNative (j : ℕ) (w : Amp) : (T j).project w = nativeRadialPhysicalProject s j w := rfl
  refine ⟨n, probes, e, he, hp, hMate, lower, hlower, H, hH, fun m v hv => ?_⟩
  filter_upwards [hCover m v hv] with R hR j hj
  obtain ⟨η, hη, K₀, _, hK₀D, hK₀⟩ := hR j hj
  let z (p : Fin m → ℝ) := native R j (A.y t + ∑ i, p i • toEnergy units (v i))
  have hz (p : Fin m → ℝ) : Amplitude (z p) :=
    native_fractionGerm_amplitude hj (A.lift t).2.2.1 hv p
  let z₀ := native R j (A.y t)
  let v' (i : Fin m) := native R j (toEnergy units (v i))
  have hz₀ : Amplitude z₀ := (continuation_active_native_fourier A t R j hj).1
  have hv' (i : Fin m) : Amplitude (v' i) := by
    have hzero : Amplitude (toAmp units (0 : Amp)) := by
      have heq : toAmp units (0 : Amp) = 0 := by
        funext k a
        simp [toAmp, weightedAmp]
      rw [heq]
      exact zero_amplitude
    simpa only [v', Fin.sum_univ_one, one_smul, zero_add] using
      native_fractionGerm_amplitude hj hzero (v := fun _ : Fin 1 => v i) (fun _ => hv i) (fun _ => 1)
  have hAffine (p : Fin m → ℝ) : ampLp (z p) = ampLp z₀ + ∑ i, (p i : ℂ) • ampLp (v' i) := by
    have heq : z p = z₀ + ∑ i, p i • v' i := regularEnergyNative_affine _ _ _ _ _
    have hi (i : Fin m) : Amplitude (p i • v' i) := amplitudeReal _ (hv' i)
    rw [heq, ampLp_add hz₀ (amplitudeSum _ fun i _ => hi i), ampLp_sum _ _ hi]
    congr 1
    exact Finset.sum_congr rfl fun i _ => ampLp_smul (p i) (hv' i)
  have hc : Continuous (fun p => ampLp (z p)) := by
    simp_rw [hAffine]
    exact continuous_const.add (continuous_finsetSum _ fun i _ =>
      (Complex.continuous_ofReal.comp (continuous_apply i)).smul continuous_const)
  let B := closedBall (0 : Fin m → ℝ) η
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin m → ℝ) η).exists_bound_of_continuousOn hc.continuousOn
  let w (q : B × (Bool × Bool)) := regularEnergySignMate q.2 (z q.1.val)
  have hw (q : B × (Bool × Bool)) : Amplitude (w q) := regularEnergySignMate_amplitude q.2 (hz q.1.val)
  have hbound (q : B × (Bool × Bool)) : normAmp (w q) ≤ C := by
    change normAmp (regularEnergySignMate q.2 (z q.1.val)) ≤ C
    rw [regularEnergySignMate_norm, ← ampLp_norm (hz q.1.val)]
    exact hC q.1.val q.1.property
  have hD (q : B × (Bool × Bool)) (y : Space3)
      (hy : y ∈ closedBall (0 : Space3) H ∨
        (T j).edge < probePower (T j).probe ((T j).project (DS.translate y (w q)))) :
      lower ≤ normalization (T j).probe (T j).cutoff ((T j).project (DS.translate y (w q))) := by
    have h := hK₀ q.1.val q.1.property q.2 y
    have hk : WithLp.toLp 2 (fun i => pairAmp ((T j).modes.b i) (DS.translate y (w q))) ∈ K₀ :=
      hy.elim h.1 h.2.1
    have hm := hK₀D _ hk
    rw [regularEnergyMeshLocal_at_label, regularEnergyNormalization_eq_stage] at hm
    exact hm
  obtain ⟨K, hK, hKD, hOrb⟩ := regularEnergyCompact_restRotation (T j)
    (fun w _ => hNative j w) w hw C H lower hbound hD
  refine ⟨η, hη, K, hK, hKD, fun p hp σ L hL y => ?_⟩
  let q : B × (Bool × Bool) := (⟨p, hp⟩, σ)
  let U := (vacancyLorentzRotation L hL).val.symm
  obtain ⟨h₁, h₂⟩ := hOrb q L hL y
  refine ⟨h₁, h₂, fun hy => ?_⟩
  have hy' : U y ∈ closedBall (0 : Space3) H := by
    simpa only [mem_closedBall, dist_zero_right, U.norm_map] using hy
  have hf := (hK₀ p hp σ (U y)).2.2 hy'
  have heq := regularEnergyNativeProjectedRadialData_rotation (T j)
    (fun w _ => hNative j w) U (hw q) (regularEnergyTransform_scalar L hL (w q)) y
  dsimp only
  rw [heq]
  exact hf

end QG.Scalar.Fields
