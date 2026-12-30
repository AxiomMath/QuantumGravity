import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAmbientGenerator

/-! Solve the ambient Hamiltonian transport of the corrected terminal list. -/

noncomputable section

open Set
open scoped NNReal

namespace QG.Scalar.Evaporation.TerminalSymplecticPath

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem frameFormSlope_zero_of_const {J : F →L[ℝ] F} {L V : ℝ → E →L[ℝ] F}
    {J₀ : E →L[ℝ] E} (hF : ∀ t ∈ Icc (0 : ℝ) 1, frameForm J (L t) = J₀)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt L (V t) t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    frameFormSlope J (L t) (V t) = 0 := by
  have hu := uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one) t ht
  have hd : HasDerivWithinAt (fun s => frameForm J (L s))
      (frameFormSlope J (L t) (V t)) (Icc (0 : ℝ) 1) t :=
    (frameForm_hasDerivAt J (hV t ht)).hasDerivWithinAt
  have hc : HasDerivWithinAt (fun s => frameForm J (L s)) 0 (Icc (0 : ℝ) 1) t :=
    (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) J₀).congr hF (hF t ht)
  exact (hd.derivWithin hu).symm.trans (hc.derivWithin hu)

private theorem transportGenerator_continuousOn {J : (F →L[ℝ] F)ˣ} {J₀ : (E →L[ℝ] E)ˣ}
    {L V : ℝ → E →L[ℝ] F} {s : Set ℝ} (hL : ContinuousOn L s) (hV : ContinuousOn V s) :
    ContinuousOn (fun t => transportGenerator J (L t) (V t) (frameLeftInverse ↑J J₀ (L t))) s := by
  let Q (t : ℝ) := frameLeftInverse (↑J : F →L[ℝ] F) J₀ (L t)
  let W (t : ℝ) := (↑J : F →L[ℝ] F).comp ((V t).comp (Q t))
  let M (t : ℝ) := (L t).adjoint.comp ((↑J : F →L[ℝ] F).comp (V t))
  have hLadj : ContinuousOn (fun t => (L t).adjoint) s :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hL
  have hQ : ContinuousOn Q s :=
    continuousOn_const.clm_comp (hLadj.clm_comp continuousOn_const)
  have hQadj : ContinuousOn (fun t => (Q t).adjoint) s :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hQ
  have hW : ContinuousOn W s := continuousOn_const.clm_comp (hV.clm_comp hQ)
  have hWadj : ContinuousOn (fun t => (W t).adjoint) s :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hW
  have hM : ContinuousOn M s := hLadj.clm_comp (continuousOn_const.clm_comp hV)
  exact continuousOn_const.mul ((hW.add hWadj).sub (hQadj.clm_comp (hM.clm_comp hQ)))

/-- A single ambient symplectic evolution transports the entire moving
terminal frame. Its distance from identity is controlled by its
Hamiltonian generator. -/
theorem exists_frameTransport (J : (F →L[ℝ] F)ˣ) (hJ : (↑J : F →L[ℝ] F).adjoint = -↑J)
    (J₀ : (E →L[ℝ] E)ˣ) (L V : ℝ → E →L[ℝ] F) (c : ℝ≥0)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, frameForm ↑J (L t) = J₀)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt L (V t) t)
    (hVc : ContinuousOn V (Icc 0 1))
    (hBound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖transportGenerator J (L t) (V t) (frameLeftInverse ↑J J₀ (L t))‖ ≤ c) :
    let G t := transportGenerator J (L t) (V t) (frameLeftInverse ↑J J₀ (L t))
    ∃ U : ℝ → F →L[ℝ] F, U 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt U (G t * U t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (U t).adjoint * ↑J * U t = ↑J) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (U t).comp (L 0) = L t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖U t - 1‖ ≤ gronwallBound 0 c c t := by
  let G (t : ℝ) := transportGenerator J (L t) (V t) (frameLeftInverse ↑J J₀ (L t))
  let K (t : ℝ) := G ((projIcc 0 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ)
  have hAgree (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : K t = G t := by
    simp only [K, projIcc_of_mem _ ht]
  have hLc : ContinuousOn L (Icc 0 1) :=
    fun t ht => (hV t ht).continuousAt.continuousWithinAt
  have hG : ContinuousOn G (Icc 0 1) :=
    transportGenerator_continuousOn (J := J) (J₀ := J₀) hLc hVc
  have hK : Continuous K := (continuousOn_iff_continuous_domRestrict.mp hG).comp continuous_projIcc
  have hKBound (t : ℝ) : ‖K t‖ ≤ c := hBound _ (projIcc 0 1 zero_le_one t).property
  have hTang (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      frameFormSlope (↑J : F →L[ℝ] F) (L t) (V t) = 0 :=
    frameFormSlope_zero_of_const hF hV ht
  obtain ⟨U, hU0, hU, hPreserve, hClose⟩ := exists_congruence (fun _ => (↑J : F →L[ℝ] F))
    (fun _ => 0) K c (fun t _ => hasDerivAt_const t _) hK hKBound (by
      intro t ht
      rw [hAgree t ht, add_zero]
      exact transportGenerator_skew hJ (hTang t ht) _)
  have hU' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt U (G t * U t) t := by
    simpa only [hAgree t ht] using hU t ht
  let W (t : ℝ) := (U t).comp (L 0) - L t
  have hW (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt W ((G t).comp (W t)) t := by
    have h := ((hU' t ht).clm_comp (hasDerivAt_const t (L 0))).sub (hV t ht)
    have hRow : (G t).comp (L t) = V t :=
      transportGenerator_comp hJ (hTang t ht) (frameLeftInverse_comp (hF t ht))
    have hd : (G t).comp (W t) = (G t * U t).comp (L 0) - V t := by
      dsimp only [W]
      rw [ContinuousLinearMap.comp_sub, hRow, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_assoc]
    rw [hd]
    change HasDerivAt W (((G t * U t).comp (L 0) + (U t).comp 0) - V t) t at h
    simpa only [ContinuousLinearMap.comp_zero, add_zero] using h
  have hW0 : W 0 = 0 := by
    dsimp only [W]
    rw [hU0, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, sub_self]
  have hZero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun t ht => (hW t ht).continuousAt.continuousWithinAt)
    (fun t (ht : t ∈ Ico (0 : ℝ) 1) => (hW t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) hW0
    (fun t ht => ((G t).opNorm_comp_le (W t)).trans
      (mul_le_mul_of_nonneg_right (hBound t ⟨ht.1, ht.2.le⟩) (norm_nonneg (W t))))
  exact ⟨U, hU0, hU', hPreserve, fun t ht => sub_eq_zero.mp (hZero t ht), hClose⟩

private theorem gronwallBound_exp_le {c t : ℝ} (hc : 0 ≤ c) (ht : t ≤ 1) :
    1 + gronwallBound 0 c c t ≤ Real.exp c := by
  by_cases hc₀ : c = 0
  · simp [hc₀, gronwallBound_K0]
  · simp only [gronwallBound_of_K_ne_0 hc₀, zero_mul, zero_add, div_self hc₀, one_mul]
    have h := Real.exp_le_exp.mpr (mul_le_of_le_one_right hc ht)
    linarith

private theorem generator_le_of_bounds (J : (F →L[ℝ] F)ˣ) (J₀ : (E →L[ℝ] E)ˣ)
    (L V : E →L[ℝ] F) {ℓ v : ℝ} (hℓ : ‖L‖ ≤ ℓ) (hv : ‖V‖ ≤ v) :
    let k := ‖(↑J : F →L[ℝ] F)‖
    let q := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (ℓ * k)
    ‖transportGenerator J L V (frameLeftInverse ↑J J₀ L)‖ ≤
      ‖(↑J⁻¹ : F →L[ℝ] F)‖ * (k * v * (2 * q + q ^ 2 * ℓ)) := by
  let k := ‖(↑J : F →L[ℝ] F)‖
  let Q := frameLeftInverse (↑J : F →L[ℝ] F) J₀ L
  let q := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (ℓ * k)
  have hk : 0 ≤ k := norm_nonneg _
  have hv₀ : 0 ≤ v := (norm_nonneg _).trans hv
  have hq : ‖Q‖ ≤ q := by
    refine (frameLeftInverse_norm (↑J : F →L[ℝ] F) J₀ L).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hℓ hk) (norm_nonneg _)
  have hm : ‖Q‖ ^ 2 * ‖L‖ ≤ q ^ 2 * ℓ :=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq 2) hℓ (norm_nonneg _) (sq_nonneg q)
  have hs : 2 * ‖Q‖ + ‖Q‖ ^ 2 * ‖L‖ ≤ 2 * q + q ^ 2 * ℓ :=
    add_le_add (mul_le_mul_of_nonneg_left hq (by norm_num)) hm
  refine (transportGenerator_norm J L V Q).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hv hk) hs
    (add_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (mul_nonneg (sq_nonneg _) (norm_nonneg _)))
    (mul_nonneg hk hv₀)

set_option maxHeartbeats 650000 in
/-- The transport reaches the compact span and has a dimension-free
bound with one factor of the size of the compactification error. -/
theorem exists_transport_to_compact (J : (F →L[ℝ] F)ˣ) (hJ : (↑J : F →L[ℝ] F).adjoint = -↑J)
    (A Δ : E →L[ℝ] F) (J₀ : (E →L[ℝ] E)ˣ) (hStart : frameForm ↑J A = J₀)
    (hSmall : ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (‖(↑J : F →L[ℝ] F)‖ * (2 * ‖A‖ + ‖Δ‖) * ‖Δ‖) ≤ 1 / 2) :
    let k := ‖(↑J : F →L[ℝ] F)‖
    let n := ‖A‖ + ‖Δ‖
    let c := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (2 * k * n * ‖Δ‖)
    let ℓ := n * Real.exp c
    let v := (‖Δ‖ + n * c) * Real.exp c
    let q := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (ℓ * k)
    let b := ‖(↑J⁻¹ : F →L[ℝ] F)‖ * (k * v * (2 * q + q ^ 2 * ℓ))
    ∃ D : E →L[ℝ] E, ∃ U : F →L[ℝ] F,
      (U.adjoint * ↑J * U = ↑J) ∧ U.comp A = (A + Δ).comp D ∧
        ‖U - 1‖ ≤ gronwallBound 0 b b 1 := by
  let k := ‖(↑J : F →L[ℝ] F)‖
  let n := ‖A‖ + ‖Δ‖
  let c := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (2 * k * n * ‖Δ‖)
  let ℓ := n * Real.exp c
  let v := (‖Δ‖ + n * c) * Real.exp c
  let q := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (ℓ * k)
  let b : ℝ≥0 := ⟨‖(↑J⁻¹ : F →L[ℝ] F)‖ * (k * v * (2 * q + q ^ 2 * ℓ)), by positivity⟩
  have hFrame := exists_differentiated_affine_frame (E := E) (F := F)
    (↑J : F →L[ℝ] F) hJ A Δ J₀ hStart hSmall
  dsimp only at hFrame
  obtain ⟨D, L, V, hL0, hVc, hData⟩ := hFrame
  have hBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖transportGenerator J (L t) (V t) (frameLeftInverse ↑J J₀ (L t))‖ ≤ b := by
    obtain ⟨_, _, _, hL, hV⟩ := hData t ht
    have hg := gronwallBound_exp_le (show 0 ≤ c by positivity) ht.2
    have hℓ : ‖L t‖ ≤ ℓ := by
      calc
        ‖L t‖ = ‖A + (L t - A)‖ := congrArg norm (by abel)
        _ ≤ ‖A‖ + ‖L t - A‖ := norm_add_le _ _
        _ ≤ ‖A‖ + (n * gronwallBound 0 c c t + ‖Δ‖) := add_le_add (le_refl ‖A‖) hL
        _ = n * (1 + gronwallBound 0 c c t) := by dsimp only [n]; ring
        _ ≤ ℓ := mul_le_mul_of_nonneg_left hg (by positivity)
    change ‖V t‖ ≤ (‖Δ‖ + n * c) * (1 + gronwallBound 0 c c t) at hV
    have hVCost : 0 ≤ ‖Δ‖ + n * c := by positivity
    have hv : ‖V t‖ ≤ v := hV.trans (mul_le_mul_of_nonneg_left hg hVCost)
    exact generator_le_of_bounds J J₀ (L t) (V t) hℓ hv
  obtain ⟨U, _, _, hPreserve, hMove, hClose⟩ := exists_frameTransport J hJ J₀ L V b
    (fun t ht => (hData t ht).2.2.1) (fun t ht => (hData t ht).2.1) hVc hBound
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨D 1, U 1, hPreserve 1 h1, ?_, hClose 1 h1⟩
  calc
    (U 1).comp A = (U 1).comp (L 0) := by rw [hL0]
    _ = L 1 := hMove 1 h1
    _ = (A + Δ).comp (D 1) := by rw [(hData 1 h1).1, one_smul]

end QG.Scalar.Evaporation.TerminalSymplecticPath
