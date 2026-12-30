import QG.Scalar.Fields.Energy.Traces.RegularEnergyNormalizationSmooth

/-! Compact sets of the actual coherent coordinates on finite native
label planes and bounded spatial translations. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
  QG.Scalar.Geometry.DifferenceProof
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

private def regularEnergyTranslatedCoordinates (P : DS.Modes) (w : Amp) (y : Space3) :
    EuclideanSpace ℂ (Fin P.d) :=
  WithLp.toLp 2 (fun i => pairAmp (P.b i) (DS.translate y w))

private theorem regularEnergyTranslate_affine {m : ℕ} (z : Amp) (v : Fin m → Amp)
    (p : Fin m → ℝ) (y : Space3) :
    DS.translate y (z + ∑ i, p i • v i) =
      DS.translate y z + ∑ i, p i • DS.translate y (v i) := by
  funext k a
  simp only [DS.translate, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul,
    Complex.real_smul, mul_add, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _)

private theorem regularEnergyTranslatedCoordinates_continuous {m : ℕ} (P : DS.Modes)
    (z : Amp) (v : Fin m → Amp) (hz : Amplitude z) (hv : ∀ i, Amplitude (v i)) :
    Continuous (fun py : (Fin m → ℝ) × Space3 =>
      regularEnergyTranslatedCoordinates P (z + ∑ i, py.1 i • v i) py.2) := by
  unfold regularEnergyTranslatedCoordinates
  apply (PiLp.continuous_toLp 2 (fun _ : Fin P.d => ℂ)).comp
  apply continuous_pi
  intro i
  have hpair (py : (Fin m → ℝ) × Space3) :
      pairAmp (P.b i) (DS.translate py.2 (z + ∑ l, py.1 l • v l)) =
        pairAmp (P.b i) (DS.translate py.2 z) +
        ∑ l, (py.1 l : ℂ) * pairAmp (P.b i) (DS.translate py.2 (v l)) := by
    rw [regularEnergyTranslate_affine]
    have hterm (l : Fin m) : Amplitude (py.1 l • DS.translate py.2 (v l)) :=
      amplitudeReal _ (amplitude_translated (hv l) _)
    rw [pair_add_right (amplitude_translated hz _) (amplitudeSum _ (fun l _ => hterm l))
      (P.valid i), pairSumRight _ (fun l _ => hterm l) (P.valid i)]
    simp only [pairRealRight]
  simp_rw [hpair]
  exact ((pair_translate_continuous (P.valid i) hz).comp continuous_snd).add
    (continuous_finsetSum _ fun l _ =>
      (Complex.continuous_ofReal.comp ((continuous_apply l).comp continuous_fst)).mul
        ((pair_translate_continuous (P.valid i) (hv l)).comp continuous_snd))

/-- On a compact set of perturbations the actual active mesh coordinates
lie in one compact subset of the chart. The chart cover includes the
closed activation threshold. -/
theorem regularEnergyCompact_active_affine {m : ℕ} {ι : Type*} [Fintype ι]
    (P : DS.Modes) (M : Matrix (Fin P.d) (Fin P.d) ℂ)
    (probe : ι → Amp) (hp : ∀ i, Amplitude (probe i))
    (z : Amp) (v : Fin m → Amp) (hz : Amplitude z) (hv : ∀ i, Amplitude (v i))
    {J : Set (Fin m → ℝ)} (hJ : IsCompact J) (e H : ℝ)
    {U : Set (EuclideanSpace ℂ (Fin P.d))}
    (hRadius : ∀ p ∈ J, ∀ y : Space3,
      let w := z + ∑ i, p i • v i
      e < regularEnergyProbePower probe (meshProject P M (DS.translate y w)) →
      y ∈ closedBall 0 H)
    (hCover : ∀ p ∈ J, ∀ y ∈ closedBall (0 : Space3) H,
      let w := z + ∑ i, p i • v i
      e ≤ regularEnergyProbePower probe (meshProject P M (DS.translate y w)) →
      regularEnergyTranslatedCoordinates P w y ∈ U) :
    ∃ K : Set (EuclideanSpace ℂ (Fin P.d)), IsCompact K ∧ K ⊆ U ∧
      ∀ p ∈ J, ∀ y : Space3,
        let w := z + ∑ i, p i • v i
        e < regularEnergyProbePower probe (meshProject P M (DS.translate y w)) →
        WithLp.toLp 2 (fun i => pairAmp (P.b i) (DS.translate y w)) ∈ K := by
  let C (py : (Fin m → ℝ) × Space3) :=
    regularEnergyTranslatedCoordinates P (z + ∑ i, py.1 i • v i) py.2
  let A := regularEnergyMeshLocal P M (regularEnergyProbePower probe)
  have hC : Continuous C := regularEnergyTranslatedCoordinates_continuous P z v hz hv
  have hA : Continuous A := by
    change Continuous (regularEnergyMeshLocal P M (regularEnergyProbePower probe))
    rw [regularEnergyMeshLocal_eq_comp]
    exact (regularEnergyProbePower_contDiff_modes P hp 0).continuous.comp
      (regularEnergyMeshCoordinates P M).continuous
  have heq (p : Fin m → ℝ) (y : Space3) :
      A (C (p, y)) = regularEnergyProbePower probe
        (meshProject P M (DS.translate y (z + ∑ i, p i • v i))) :=
    regularEnergyMeshLocal_at_label P M _ _
  let T := (J ×ˢ closedBall (0 : Space3) H) ∩ (A ∘ C) ⁻¹' Ici e
  have hT : IsCompact T := (hJ.prod (isCompact_closedBall _ _)).inter_right
    (isClosed_Ici.preimage (hA.comp hC))
  refine ⟨C '' T, hT.image hC, ?_, ?_⟩
  · rintro _ ⟨⟨p, y⟩, ⟨⟨hpJ, hyH⟩, hy⟩, rfl⟩
    exact hCover p hpJ y hyH ((heq p y).symm ▸ hy)
  · intro p hpJ y
    dsimp only
    intro hy
    refine ⟨(p, y), ⟨⟨hpJ, hRadius p hpJ y hy⟩, ?_⟩, rfl⟩
    change e ≤ A (C (p, y))
    rw [heq]
    exact hy.le

/-- The physical native dilation and conversion retain the original
affine perturbation parameters. -/
theorem regularEnergyNative_affine {m : ℕ} (R : ℝ) (j : ℕ) (z : Amp)
    (v : Fin m → Amp) (p : Fin m → ℝ) :
    native R j (z + ∑ i, p i • v i) =
      native R j z + ∑ i, p i • native R j (v i) := by
  funext k a
  simp only [native, dilate, toAmp, weightedAmp, Pi.smul_apply, Pi.add_apply,
    Finset.sum_apply, Complex.real_smul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem regularEnergyProbePower_eq_stage {s : ScalarModel.BH.Schedule} {j : ℕ} (S : Stage s j) (w : Amp) :
    regularEnergyProbePower S.probe w = probePower S.probe w := by
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  congr 1
  unfold pairAmp
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    apply Finset.sum_congr rfl
    intro p _
    cases p with
    | inl q =>
      have hzero : S.probe i k (.inl q) = 0 :=
        (congrFun (congrFun (S.probes i).2 k) (.inl q)).symm
      simp [hzero]
    | inr u =>
      cases u
      rfl

theorem regularEnergyNormalization_eq_stage {s : ScalarModel.BH.Schedule} {j : ℕ} (S : Stage s j) (w : Amp) :
    regularEnergyNormalization S.probe S.cutoff w = normalization S.probe S.cutoff w := by
  simp only [regularEnergyNormalization, normalization, weight, regularEnergyProbePower_eq_stage]

/-- Use the same installed native stage mesh and probe threshold on the
original affine perturbations of the physical entrance. -/
theorem regularEnergyCompact_active_native {m : ℕ} {s : ScalarModel.BH.Schedule} {j : ℕ} (S : Stage s j)
    (R : ℝ) (z : Amp) (v : Fin m → Amp)
    (hz : Amplitude (native R j z)) (hv : ∀ i, Amplitude (native R j (v i)))
    {J : Set (Fin m → ℝ)} (hJ : IsCompact J) (H : ℝ)
    {U : Set (EuclideanSpace ℂ (Fin S.modes.d))}
    (hRadius : ∀ p ∈ J, ∀ y : Space3,
      let w := native R j (z + ∑ i, p i • v i)
      S.edge < probePower S.probe (S.project (DS.translate y w)) → y ∈ closedBall 0 H)
    (hCover : ∀ p ∈ J, ∀ y ∈ closedBall (0 : Space3) H,
      let w := native R j (z + ∑ i, p i • v i)
      S.edge ≤ probePower S.probe (S.project (DS.translate y w)) →
      WithLp.toLp 2 (fun i => pairAmp (S.modes.b i) (DS.translate y w)) ∈ U) :
    ∃ K : Set (EuclideanSpace ℂ (Fin S.modes.d)), IsCompact K ∧ K ⊆ U ∧
      ∀ p ∈ J, ∀ y : Space3,
        let w := native R j (z + ∑ i, p i • v i)
        S.edge < probePower S.probe (S.project (DS.translate y w)) →
        WithLp.toLp 2 (fun i => pairAmp (S.modes.b i) (DS.translate y w)) ∈ K := by
  simp only [regularEnergyNative_affine] at hRadius hCover ⊢
  obtain ⟨K, hc, hKU, hK⟩ := regularEnergyCompact_active_affine S.modes S.mesh S.probe
    (fun i => (S.probes i).1.1) (native R j z) (fun i => native R j (v i))
    hz hv hJ S.edge H
    (by simpa only [Stage.project, regularEnergyProbePower_eq_stage] using hRadius)
    (by simpa only [Stage.project, regularEnergyProbePower_eq_stage,
      regularEnergyTranslatedCoordinates] using hCover)
  refine ⟨K, hc, hKU, ?_⟩
  simpa only [Stage.project, regularEnergyProbePower_eq_stage] using hK

end QG.Scalar.Fields
