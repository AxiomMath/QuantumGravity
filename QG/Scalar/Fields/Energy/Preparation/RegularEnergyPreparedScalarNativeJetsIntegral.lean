import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarNativeJets

/-! Localizing the selected scalar jets in the literal native spatial integral. -/

noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (Schedule units)

open private preparedScalar_mesh_coordinates from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarUniformFit
open private preparedScalar_xNorm_le_entrance preparedScalar_mesh_action_model_eq from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarNativeJets

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- On a single translated scalar chart, a compact set of native labels
with positive normalizer admits a smooth compact symbol. It reads the
selected curve jets and the literal spatial fit whenever the active
labels of an input belong to this compact set and prepare to scalar data. -/
theorem regularEnergyPreparedScalar_native_compact_symbol
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (n : ℕ) :
    ∃ e > (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j) {lo hi L : ℝ}
      (D : RegularEnergyAnnularCubic units lo hi), L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 →
      ∀ (x : Space3) {K : Set (EuclideanSpace ℂ (Fin S.modes.d))}, IsCompact K →
      let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
      let y (p : EuclideanSpace ℂ (Fin S.modes.d)) :=
        dilatedEnergy L⁻¹ (prepare (S.project (S.modes.vector p)))
      let Y (p : EuclideanSpace ℂ (Fin S.modes.d)) := DS.translate x (y p)
      let selected (z : Amp) := shiftAuxFields x (A.solve t (DS.translate x z))
      let F (z : Amp) := Energy.action units (prepare z) 0 (dilatedSolve L selected (prepare z))
      let E := regularEnergyNativeFree S
      let Q := regularEnergyLocalQuotient S.probe S.cutoff F E
      (∀ p ∈ K, xNorm 6 (Y p - A.y t) < e ∧
        0 < regularEnergyMeshLocal S.modes S.mesh (regularEnergyNormalization S.probe S.cutoff) p) →
      ∃ b : EuclideanSpace ℂ (Fin S.modes.d) → ℝ,
        ContDiff ℝ n b ∧ HasCompactSupport b ∧
        (∀ p, regularEnergyMeshLocal S.modes S.mesh (regularEnergyProbePower S.probe) p ≤ S.edge →
          b p = 0) ∧
        (∀ p : ℝ → EuclideanSpace ℂ (Fin S.modes.d), p 0 ∈ K → ContDiffAt ℝ n p 0 →
          (∀ᶠ τ in 𝓝 0, ScalarOnly (Y (p τ))) →
          let q := regularEnergyMeshLocal S.modes S.mesh Q ∘ p
          ContDiffAt ℝ n q 0 ∧
            (fun i : Fin (n+1) => rayCoeff i.val (b ∘ p)) = (fun i : Fin (n+1) => rayCoeff i.val q)) ∧
        ∀ z : Amp, (∀ u : Space3,
          S.edge < regularEnergyProbePower S.probe (S.project (DS.translate u z)) →
          let p : EuclideanSpace ℂ (Fin S.modes.d) :=
            WithLp.toLp 2 (fun i => pairAmp (S.modes.b i) (DS.translate u z))
          p ∈ K ∧ ScalarOnly (Y p)) →
          E z + (∫ u : Space3, regularEnergyProbePower S.probe (DS.translate u z) ^ 2 *
            b (WithLp.toLp 2 (fun i => pairAmp (S.modes.b i) (DS.translate u z)))) =
            regularNativeEnergySymbol S.probe E Q S.project z := by
  obtain ⟨e,he,G,hG,hEq⟩ := regularEnergyPreparedScalar_phaseAction_ball A t hC hd chart n
  refine ⟨e,he,?_⟩
  intro s j S lo hi L D hScale x K hK prepare y Y selected F E Q hKData
  obtain ⟨hSmooth,hCoords⟩ := preparedScalar_mesh_coordinates S D hScale x
  let M := (regularEnergyMeshCoordinates S.modes S.mesh).restrictScalars ℝ
  let N := regularEnergyMeshLocal S.modes S.mesh (regularEnergyNormalization S.probe S.cutoff)
  have hProbe (i : Fin S.count) : Amplitude (S.probe i) := (S.probes i).1.1
  have hP : ContDiff ℝ n (regularEnergyMeshLocal S.modes S.mesh (regularEnergyProbePower S.probe)) := by
    rw [regularEnergyMeshLocal_eq_comp]
    exact (regularEnergyProbePower_contDiff_modes S.modes hProbe n).comp M.contDiff
  have hN : ContDiff ℝ n N := by
    change ContDiff ℝ n (regularEnergyMeshLocal S.modes S.mesh
      (regularEnergyNormalization S.probe S.cutoff))
    rw [regularEnergyMeshLocal_eq_comp]
    exact (regularEnergyNormalization_contDiff_modes S.modes hProbe S.cutoffStep.2.1
      S.edgePositive S.cutoffStep.2.2.2.1 n).comp M.contDiff
  let W := {p | xNorm 6 (Y p - A.y t) < e}
  let U := W ∩ N ⁻¹' Ioi 0
  have hY (p : EuclideanSpace ℂ (Fin S.modes.d)) : SmoothEnergy (Y p) :=
    smoothEnergy_translate (hSmooth p) x
  have hDist : Continuous (fun p => xNorm 6 (Y p - A.y t)) := by
    have h (p : EuclideanSpace ℂ (Fin S.modes.d)) :
        phaseXTwo (coordinates 6 (Y p) - coordinates 6 (A.y t)) = xNorm 6 (Y p - A.y t) := by
      rw [← coordinates_sub (hY p 6) ((A.lift t).2.1 6),phaseXTwo,
        ← xNorm_sq (x_sub (hY p 6) ((A.lift t).2.1 6)),Real.sqrt_sq (xNorm_nonneg _ _)]
    rw [← funext h]
    exact phaseXTwo_continuous.comp (hCoords.continuous.sub continuous_const)
  have hW : IsOpen W := isOpen_lt hDist continuous_const
  have hU : IsOpen U := hW.inter (isOpen_Ioi.preimage hN.continuous)
  have hKU : K ⊆ U := fun p hp => hKData p hp
  let F' (z : Amp) := L * G (coordinates 6 (DS.translate x (dilatedEnergy L⁻¹ (prepare z))))
  have hMaps : MapsTo (fun p => coordinates 6 (Y p)) U (ball (coordinates 6 (A.y t)) e) := by
    intro p hp
    rw [mem_ball,dist_eq_norm]
    exact (preparedScalar_xNorm_le_entrance (hY p) (A.lift t).2.1).trans_lt hp.1
  have hF' : ContDiffOn ℝ n (regularEnergyMeshLocal S.modes S.mesh F') U :=
    contDiffOn_const.mul (hG.comp (hCoords.of_le (by simp)).contDiffOn hMaps)
  have hFree : ContDiff ℝ n (regularEnergyMeshLocal S.modes S.mesh E) :=
    (regularEnergyNativeFree_contDiff S).of_le (by simp)
  obtain ⟨b,hb,hbc,_,hZero,hAgree⟩ := regularEnergyCompactSymbol_exists
    S.modes S.mesh S.probe S.cutoff F' E hK hU hKU S.edgePositive (S.cutoffStep.2.1 n)
    S.cutoffStep.2.2.2.1 hP.contDiffOn hF' hFree.contDiffOn hN.contDiffOn (fun _ hp => hp.2.ne')
  let Q' := regularEnergyLocalQuotient S.probe S.cutoff F' E
  have hSame (p : EuclideanSpace ℂ (Fin S.modes.d)) (hp : p ∈ W) (hs : ScalarOnly (Y p)) :
      regularEnergyMeshLocal S.modes S.mesh Q p = regularEnergyMeshLocal S.modes S.mesh Q' p := by
    have hF := preparedScalar_mesh_action_model_eq A t S D hScale x G hEq p hs hp
    change F (S.project (S.modes.vector p)) = F' (S.project (S.modes.vector p)) at hF
    change regularEnergyLocalQuotient _ _ F _ (S.project (S.modes.vector p)) =
      regularEnergyLocalQuotient _ _ F' _ (S.project (S.modes.vector p))
    simp only [regularEnergyLocalQuotient,hF]
  refine ⟨b,hb,hbc,hZero,?_,?_⟩
  · intro p hpK hp hScalar q
    have hEvent : b ∘ p =ᶠ[𝓝 0] q := by
      filter_upwards [(hAgree (p 0) hpK).comp_tendsto hp.continuousAt.tendsto,
        hp.continuousAt.tendsto.eventually (hW.mem_nhds (hKU hpK).1),hScalar] with τ h1 h2 h3
      exact h1.trans (hSame (p τ) h2 h3).symm
    exact ⟨(hb.contDiffAt.comp 0 hp).congr_of_eventuallyEq hEvent.symm,
      funext fun i => rayCoeff_congr i.val hEvent⟩
  · intro z hCover
    apply regularEnergyCompactSymbol_fitted_eq S.modes S.mesh S.probe S.cutoff F E
      S.cutoffStep.2.2.2.1 b hZero z
    intro u hu
    let p : EuclideanSpace ℂ (Fin S.modes.d) :=
      WithLp.toLp 2 (fun i => pairAmp (S.modes.b i) (DS.translate u z))
    obtain ⟨hp,hs⟩ := hCover u hu
    have heq := (hAgree p hp).eq_of_nhds.trans (hSame p (hKU hp).1 hs).symm
    rwa [regularEnergyMeshLocal_at_label] at heq

end QG.Scalar.Fields
