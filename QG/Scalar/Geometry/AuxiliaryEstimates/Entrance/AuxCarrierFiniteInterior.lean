import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFiniteHessian
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceInterior

/-! The nested cutoff and interior absorption argument at finite regularity. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Geometry
open scoped ENNReal Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private lpNorm_norm_sum_le from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCutoffLp
open private cutoff_eqOnJets cutoff_vacuum_eq_zero_outside auxiliaryDiagHessianL4_le
  lpNorm_two_add lpNorm_scale_le memLp_norm_sum
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceNestedCutoff
open private lpNorm_indicator_eq_restrict memLp_restrict_closedBall cutoff_value_L4_le_ball
  localBallIndicator localBallIndicator_norm_eq cutoff_hessian_geometric_growth
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceInterior

set_option maxHeartbeats 1400000

/-- One step of absorption. The outer cutoff is identically one near the
support of the inner cutoff. The only costs on its Hessian are the small
value bound, the small principal coefficient, and the tunable interpolation
parameter times the first derivative bound of the inner cutoff. -/
theorem exists_nestedCutoff_hessian_L4_C2_with_remainder (c : Constants) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 ≤ C₁ ∧
      ∀ {a : Aux} (_ha : ∀ j, ContDiff ℝ 2 (auxiliarySlot a j))
      {χ ψ : Function3} (_hχ : ContDiff ℝ 2 χ) (_hψ : ContDiff ℝ 2 ψ)
      (_hχK : HasCompactSupport χ) (_hψK : HasCompactSupport ψ)
      (_hχRange : ∀ x, ‖χ x‖ ≤ 1) (_hψOne : ∀ x ∈ tsupport χ, ψ =ᶠ[𝓝 x] 1)
      {A U M B₁ B₂ ε : ℝ} {W : Function3},
      0 ≤ A → 0 ≤ U → (∀ x, 0 ≤ W x) → MemLp ((tsupport χ).indicator W) 4 volume → 0 ≤ M → 0 ≤ B₁ → 0 ≤ B₂ → 0 < ε →
      (∀ j x, ‖auxiliarySlot (cutAux ψ a) j x‖ ≤ M) →
      (∀ i x, ‖partialD χ i x‖ ≤ B₁) →
      (∀ i k x, ‖partialD (partialD χ k) i x‖ ≤ B₂) →
      (∀ j x, x ∈ tsupport χ →
        ‖divergence (fun i p => physicalVacuumFlux c a p i j) x‖ ≤ A *
          ((∑ l : AuxiliarySlot × Axis, ‖partialD (auxiliarySlot a l.1) l.2 x‖) ^ 2 +
            U * (∑ l : (AuxiliarySlot × Axis) × Axis,
              ‖partialD (partialD (auxiliarySlot a l.1.1) l.1.2) l.2 x‖) + W x)) →
      auxiliaryHessianL4 (cutAux χ a) ≤ C₀ *
        ((A * (7 * (Fintype.card (AuxiliarySlot × Axis) : ℝ) * M + U) + 2 * C₁ * B₁ * ε) *
            auxiliaryHessianL4 (cutAux ψ a) +
         ((2 * C₁ * B₁) * (9 / (4 * ε)) + C₁ * B₂) * auxiliaryValueL4 (cutAux ψ a) +
         A * lpNorm ((tsupport χ).indicator W) 4 volume) := by
  obtain ⟨C,hC,hEll⟩ := exists_cutoff_hessian_L4_C2 c
  obtain ⟨K,hK,hComm⟩ := exists_physicalVacuumDivergence_cutoff_bound c
  let N : ℝ := Fintype.card AuxiliarySlot
  refine ⟨C * N,K,mul_pos hC (Nat.cast_pos.mpr Fintype.card_pos),hK, ?_⟩
  intro a ha χ ψ hχ hψ hχK hψK hχRange hψOne A U M B₁ B₂ ε W hA hU hW hIm hM hB₁ hB₂ hε hSup hB₁' hB₂' hSource
  let b := cutAux ψ a
  let v (j : AuxiliarySlot) := auxiliarySlot b j
  let g (l : AuxiliarySlot × Axis) := partialD (v l.1) l.2
  let h (l : (AuxiliarySlot × Axis) × Axis) := partialD (g l.1) l.2
  let V : Function3 := fun x => ∑ l, ‖v l x‖
  let G : Function3 := fun x => ∑ l, ‖g l x‖
  let H : Function3 := fun x => ∑ l, ‖h l x‖
  let I : Function3 := (tsupport χ).indicator W
  let val := auxiliaryValueL4 b
  let hess := auxiliaryHessianL4 b
  let Q := (7 * (Fintype.card (AuxiliarySlot × Axis) : ℝ)) * M
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let D := A * (Q + U) + 2 * K * B₁ * ε
  let J := (2 * K * B₁) * (9 / (4 * ε)) + K * B₂
  have hv (j : AuxiliarySlot) : ContDiff ℝ 2 (v j) := by
    change ContDiff ℝ 2 (auxiliarySlot (cutAux ψ a) j)
    rw [auxiliarySlot_cutAux]
    exact hψ.mul (ha j)
  have hvK (j : AuxiliarySlot) : HasCompactSupport (v j) := by
    change HasCompactSupport (auxiliarySlot (cutAux ψ a) j)
    rw [auxiliarySlot_cutAux]
    exact hψK.mul_right
  have hg (l : AuxiliarySlot × Axis) : ContDiff ℝ 1 (g l) :=
    partialD_smooth (m := 1) (hv l.1) l.2
  have hgK (l : AuxiliarySlot × Axis) : HasCompactSupport (g l) :=
    (hvK l.1).fderiv_apply ℝ (axis l.2)
  have hh (l : (AuxiliarySlot × Axis) × Axis) : Continuous (h l) :=
    partialD_continuous (hg l.1) l.2
  have hhK (l : (AuxiliarySlot × Axis) × Axis) : HasCompactSupport (h l) :=
    (hgK l.1).fderiv_apply ℝ (axis l.2)
  have hVm (p : ℝ≥0∞) : MemLp V p volume :=
    memLp_norm_sum _ _ (fun l => (hv l).continuous.memLp_of_hasCompactSupport (hvK l))
  have hGm (p : ℝ≥0∞) : MemLp G p volume :=
    memLp_norm_sum _ _ (fun l => (hg l).continuous.memLp_of_hasCompactSupport (hgK l))
  have hHm (p : ℝ≥0∞) : MemLp H p volume :=
    memLp_norm_sum _ _ (fun l => (hh l).memLp_of_hasCompactSupport (hhK l))
  have hSqm : MemLp (fun x => G x ^ 2) 4 volume := by
    have hHolder : Real.HolderTriple 8 8 4 := by rw [Real.holderTriple_iff]; norm_num
    have : ENNReal.HolderTriple 8 8 4 := by simpa using hHolder.ennrealOfReal
    rw [show (fun x => G x ^ 2) = G * G by funext x; simp only [pow_two, Pi.mul_apply]]
    exact (hGm 8).mul (hGm 8)
  obtain ⟨hGlp,hSqlp⟩ := cutoff_gradient_L4_and_L8 hψ hψK ha hM hε hSup
  have dh := auxiliaryDiagHessianL4_le b
  have hGnorm : lpNorm G 4 volume ≤ ε * hess + (9 / (4 * ε)) * val :=
    hGlp.trans (add_le_add (mul_le_mul_of_nonneg_left dh hε.le) le_rfl)
  have hSqnorm : lpNorm (fun x => G x ^ 2) 4 volume ≤ Q * hess :=
    hSqlp.trans (mul_le_mul_of_nonneg_left dh hQ)
  have hHnorm : lpNorm H 4 volume ≤ hess :=
    lpNorm_norm_sum_le h 4 (by norm_num) fun l => (hh l).memLp_of_hasCompactSupport (hhK l)
  have hVnorm : lpNorm V 4 volume ≤ val :=
    lpNorm_norm_sum_le v 4 (by norm_num) fun l => (hv l).continuous.memLp_of_hasCompactSupport (hvK l)
  let y₁ : Function3 := fun x => A * G x ^ 2
  let y₂ : Function3 := fun x => (A * U) * H x
  let y₃ : Function3 := fun x => (2 * K * B₁) * G x
  let y₄ : Function3 := fun x => (K * B₂) * V x
  let y₅ : Function3 := fun x => A * I x
  have y₁m : MemLp y₁ 4 volume := hSqm.const_smul A
  have y₂m : MemLp y₂ 4 volume := (hHm 4).const_smul (A * U)
  have y₃m : MemLp y₃ 4 volume := (hGm 4).const_smul (2 * K * B₁)
  have y₄m : MemLp y₄ 4 volume := (hVm 4).const_smul (K * B₂)
  have y₅m : MemLp y₅ 4 volume := hIm.const_smul A
  let Y : Function3 := y₁ + y₂ + y₃ + y₄ + y₅
  have hY : MemLp Y 4 volume := (((y₁m.add y₂m).add y₃m).add y₄m).add y₅m
  have hYnonneg (x : Space3) : 0 ≤ Y x := by
    have hVx : 0 ≤ V x := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hGx : 0 ≤ G x := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hHx : 0 ≤ H x := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hIx : 0 ≤ I x := by dsimp [I]; exact indicator_nonneg (fun z _ => hW z) x
    dsimp [Y, y₁, y₂, y₃, y₄, y₅]
    positivity
  have hYbound : lpNorm Y 4 volume ≤ D * hess + J * val + A * lpNorm I 4 volume := by
    calc
      _ ≤ lpNorm y₁ 4 volume + lpNorm y₂ 4 volume + lpNorm y₃ 4 volume + lpNorm y₄ 4 volume +
        lpNorm y₅ 4 volume :=
        add_le_add (add_le_add (add_le_add (lpNorm_two_add y₁m) le_rfl) le_rfl) le_rfl
          |>.trans' (add_le_add (add_le_add (lpNorm_two_add (y₁m.add y₂m)) le_rfl) le_rfl)
          |>.trans' (add_le_add (lpNorm_two_add ((y₁m.add y₂m).add y₃m)) le_rfl)
          |>.trans' (lpNorm_two_add (((y₁m.add y₂m).add y₃m).add y₄m))
      _ ≤ A * (Q * hess) + (A * U) * hess + (2 * K * B₁) * (ε * hess + (9 / (4 * ε)) * val) +
          (K * B₂) * val + A * lpNorm I 4 volume :=
        add_le_add (add_le_add (add_le_add (add_le_add (lpNorm_scale_le A hA hSqnorm)
          (lpNorm_scale_le _ (by positivity) hHnorm)) (lpNorm_scale_le _ (by positivity) hGnorm))
          (lpNorm_scale_le _ (by positivity) hVnorm)) (lpNorm_scale_le _ (by positivity) le_rfl)
      _ = _ := by dsimp [D, J]; ring
  have vacuum_bound (j : AuxiliarySlot) (x : Space3) :
      ‖divergence (fun i p => physicalVacuumFlux c (cutAux χ a) p i j) x‖ ≤ Y x := by
    by_cases hx : x ∈ tsupport χ
    · have hvEq (l) := (cutoff_eqOnJets a (hψOne x hx) l).1
      have hgEq (l) (k) := (cutoff_eqOnJets a (hψOne x hx) l).2.1 k
      have hhEq (l) (i k) := (cutoff_eqOnJets a (hψOne x hx) l).2.2 i k
      have hVx : 0 ≤ V x := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hGx : 0 ≤ G x := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hGbound (l : AuxiliarySlot) (k : Axis) : ‖partialD (auxiliarySlot a l) k x‖ ≤ G x := by
        rw [← hgEq l k]
        exact Finset.single_le_sum (f := fun l => ‖g l x‖) (fun j _ => norm_nonneg _)
          (Finset.mem_univ (l,k))
      have hVbound (l : AuxiliarySlot) : ‖auxiliarySlot a l x‖ ≤ V x := by
        rw [← hvEq l]
        exact Finset.single_le_sum (f := fun l => ‖v l x‖) (fun j _ => norm_nonneg _) (Finset.mem_univ l)
      have hcut := hComm hχ ha j x hB₁ hB₂ hVx hGx (fun i => hB₁' i x)
        (fun i k => hB₂' i k x) hGbound hVbound
      have hLoad : ‖divergence (fun i p => physicalVacuumFlux c a p i j) x‖ ≤
          A * (G x ^ 2 + U * H x + W x) := by
        simpa only [G, H, g, h, v, b, hgEq, hhEq] using hSource j x hx
      let P := divergence (fun i p => physicalVacuumFlux c (cutAux χ a) p i j) x
      let Z := divergence (fun i p => physicalVacuumFlux c a p i j) x
      change ‖P‖ ≤ Y x
      rw [show P = (P - χ x * Z) + χ x * Z by ring]
      have hχZ : ‖χ x * Z‖ ≤ A * (G x ^ 2 + U * H x + W x) := by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hχRange x) (norm_nonneg _)).trans
          (by rw [one_mul]; exact hLoad)
      refine (norm_add_le _ _).trans ((add_le_add hcut hχZ).trans_eq ?_)
      dsimp [Y, y₁, y₂, y₃, y₄, y₅, I]
      rw [indicator_of_mem hx]
      ring
    · rw [cutoff_vacuum_eq_zero_outside c hχ ha hx, norm_zero]
      exact hYnonneg x
  have e (j : AuxiliarySlot) : lpNorm (divergence (fun i p => physicalVacuumFlux c (cutAux χ a) p i j))
      4 volume ≤ D * hess + J * val + A * lpNorm I 4 volume :=
    (lpNorm_mono_real hY (vacuum_bound j)).trans hYbound
  calc
    _ ≤ C * ∑ j : AuxiliarySlot, lpNorm
          (divergence (fun i p => physicalVacuumFlux c (cutAux χ a) p i j)) 4 volume := hEll hχ hχK ha
    _ ≤ C * ∑ _ : AuxiliarySlot, (D * hess + J * val + A * lpNorm I 4 volume) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => e j) hC.le
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N, D, J, hess, Q, val, b, I, mul_assoc]

/-- A small quadratic gradient cost and a small principal perturbation
give a true interior Hessian estimate on fixed balls. The coefficient
constants depend only on the physical operator and the load constant. -/
theorem exists_entranceBall_hessian_L4_C2_with_remainder (c : Constants) {A : ℝ} (hA : 0 ≤ A) :
    ∃ μ C : ℝ, 0 < μ ∧ 0 < C ∧
      ∀ {a : Aux}, (∀ j, ContDiff ℝ 2 (auxiliarySlot a j)) → ∀ z : Space3,
      ∀ {M : ℝ} {W : Function3}, 0 ≤ M → M ≤ μ →
      (∀ x, 0 ≤ W x) → MemLp W 4 (volume.restrict (closedBall z (1 / 4))) →
      (∀ j x, x ∈ closedBall z (1 / 4) → ‖auxiliarySlot a j x‖ ≤ M) →
      (∀ j x, x ∈ closedBall z (1 / 4) →
        ‖divergence (fun i p => physicalVacuumFlux c a p i j) x‖ ≤ A *
          ((∑ l : AuxiliarySlot × Axis, ‖partialD (auxiliarySlot a l.1) l.2 x‖) ^ 2 +
            M * (∑ l : (AuxiliarySlot × Axis) × Axis,
              ‖partialD (partialD (auxiliarySlot a l.1.1) l.1.2) l.2 x‖) + W x)) →
      auxiliaryHessianL4 (cutAux (entranceBallCutoff z 0) a) ≤ C * (auxiliaryBallValueL4 a z + lpNorm W 4 (volume.restrict (closedBall z (1 / 4)))) := by
  obtain ⟨C₀,C₁,hC₀,hC₁,hNested⟩ := exists_nestedCutoff_hessian_L4_C2_with_remainder c
  obtain ⟨B₁,B₂,hB₁,hB₂,hCut⟩ := exists_entranceBallCutoff_derivative_bounds
  let D := 7 * (Fintype.card (AuxiliarySlot × Axis) : ℝ) + 1
  let J := 2 * C₀ * C₁ * B₁
  let μ := (1 / 32 : ℝ) / (1 + C₀ * A * D)
  let θ := (1 / 32 : ℝ) / (1 + J)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hμCost : C₀ * A * D * μ ≤ 1 / 32 := by
    dsimp [μ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hθCost : J * θ ≤ 1 / 32 := by
    dsimp [θ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  let E := (2 * C₁ * B₁) * (9 / (4 * θ)) + C₁ * B₂
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨μ, 2 * (1 + C₀ * (E + A)), hμ, by positivity, ?_⟩
  intro a ha z M W hM hMμ hW hWMem hSup hSource
  let F := lpNorm W 4 (volume.restrict (closedBall z (1 / 4)))
  have hF : 0 ≤ F := lpNorm_nonneg
  let bv := auxiliaryBallValueL4 a z
  have hbv : 0 ≤ bv := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  let R := C₀ * (E * bv + A * F)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let X (n : ℕ) := auxiliaryHessianL4 (cutAux (entranceBallCutoff z n) a)
  have hX (n : ℕ) : 0 ≤ X n := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  obtain ⟨T,hT⟩ := cutoff_hessian_geometric_growth ha z
  have hStep (n : ℕ) : X n ≤ (1 / 16 : ℝ) * X (n + 1) + R * (4 : ℝ) ^ n := by
    let χ := entranceBallCutoff z n
    let ψ := entranceBallCutoff z (n+1)
    let ε := θ / (2 : ℝ) ^ n
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hψSup (j : AuxiliarySlot) (x : Space3) : ‖auxiliarySlot (cutAux ψ a) j x‖ ≤ M := by
      rw [auxiliarySlot_cutAux]
      by_cases hx : x ∈ tsupport ψ
      · rw [norm_mul, Real.norm_of_nonneg (entranceBallCutoff_nonneg z (n+1) x)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (entranceBallCutoff_le_one z (n+1) x)).trans
          (hSup j x (entranceBallCutoff_support_subset _ _ hx))
      · change ‖ψ x * auxiliarySlot a j x‖ ≤ M
        rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, norm_zero]
        exact hM
    let Q := closedBall z (1 / 4)
    have hInd : MemLp (Q.indicator W) 4 volume :=
      (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr hWMem
    have hSmall : MemLp ((tsupport χ).indicator W) 4 volume := by
      have hEq : (tsupport χ).indicator W = (tsupport χ).indicator (Q.indicator W) := by
        funext x
        by_cases hx : x ∈ tsupport χ
        · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem (entranceBallCutoff_support_subset _ _ hx)]
        · simp [hx]
      rw [hEq]
      exact hInd.indicator (isClosed_tsupport χ).measurableSet.nullMeasurableSet
    have hind : lpNorm ((tsupport χ).indicator W) 4 volume ≤ F := by
      change _ ≤ lpNorm W 4 (volume.restrict Q)
      have he : lpNorm (Q.indicator W) 4 volume = lpNorm W 4 (volume.restrict Q) := by
        rw [← toReal_eLpNorm, ← toReal_eLpNorm,
          eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet]
      rw [← he]
      refine lpNorm_mono_real hInd fun x => ?_
      by_cases hx : x ∈ tsupport χ
      · rw [indicator_of_mem hx, indicator_of_mem (entranceBallCutoff_support_subset _ _ hx),
          Real.norm_of_nonneg (hW _)]
      · rw [indicator_of_notMem hx, norm_zero]
        exact indicator_nonneg (fun y _ => hW y) x
    have h := hNested ha ((entranceBallCutoff_smooth z n).of_le (by simp))
      ((entranceBallCutoff_smooth z (n+1)).of_le (by simp))
      (entranceBallCutoff_compact z n) (entranceBallCutoff_compact z (n+1))
      (fun x => (Real.norm_of_nonneg (entranceBallCutoff_nonneg z n x)).trans_le (entranceBallCutoff_le_one z n x))
      (fun x hx => entranceBallCutoff_eventually_one z n hx)
      (B₁ := B₁ * 2 ^ n) (B₂ := B₂ * 4 ^ n) (ε := ε)
      hA hM hW hSmall hM (by positivity) (by positivity) hε hψSup
      (fun i x => (hCut z n x i i).1) (fun i k x => (hCut z n x i k).2)
      (fun j x hx => hSource j x (entranceBallCutoff_support_subset _ _ hx))
    have hεpow : (2 : ℝ) ^ n * ε = θ := mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num))
    have heq : C₀ * (A * (7 * (Fintype.card (AuxiliarySlot × Axis) : ℝ) * M + M) +
        2 * C₁ * (B₁ * 2 ^ n) * ε) = C₀ * A * D * M + J * θ := by
      rw [← hεpow]
      dsimp [D, J]
      ring
    have heq₂ : (2 * C₁ * (B₁ * 2 ^ n)) * (9 / (4 * ε)) + C₁ * (B₂ * 4 ^ n) = E * 4 ^ n := by
      have h2n : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      dsimp [ε, E]
      rw [h2n]
      field_simp
    have hcoef : C₀ * (A * (7 * (Fintype.card (AuxiliarySlot × Axis) : ℝ) * M + M) +
        2 * C₁ * (B₁ * 2 ^ n) * ε) ≤ (1 / 16 : ℝ) := by
      rw [heq]
      refine (add_le_add ((mul_le_mul_of_nonneg_left hMμ (by positivity)).trans hμCost) hθCost).trans_eq ?_
      norm_num
    refine h.trans ?_
    simp only [mul_add, heq₂] at hcoef ⊢
    have hval := cutoff_value_L4_le_ball a (fun j => (ha j).continuous) z (n+1)
    have h4n : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    dsimp only [X, R]
    calc
      _ ≤ (1 / 16 : ℝ) * auxiliaryHessianL4 (cutAux ψ a) +
          C₀ * (E * 4 ^ n * bv) + C₀ * (A * F) := by
        rw [← mul_assoc C₀]
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right (by simpa only [mul_add] using hcoef) (hX (n+1)))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hval (by positivity)) hC₀.le))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hind (by positivity)) hC₀.le)
      _ ≤ _ := by
        have hp := mul_le_mul_of_nonneg_left h4n (show 0 ≤ C₀ * (A * F) by positivity)
        nlinarith
  have hAbs := annular_absorption_of_geometric_growth (X := X) (δ := 1 / 16) (σ := 4)
    (by norm_num) (by norm_num) (by norm_num) hR hT hStep
  refine hAbs.trans ?_
  have hCoef : R ≤ (1 + C₀ * (E + A)) * (bv + F) := by
    dsimp only [R]
    nlinarith [mul_nonneg (mul_nonneg hC₀.le hE) hF,
      mul_nonneg (mul_nonneg hC₀.le hA) hbv]
  have hb : R / (1 - (1 / 16 : ℝ) * 4) ≤ 2 * R := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  exact hb.trans ((mul_le_mul_of_nonneg_left hCoef (by norm_num)).trans_eq (by ring))

/-- A small quadratic gradient cost and a small principal perturbation
give a true interior Hessian estimate on fixed balls. The coefficient
constants depend only on the physical operator and the load constant. -/
theorem exists_entranceBall_hessian_L4_C2 (c : Constants) {A : ℝ} (hA : 0 ≤ A) :
    ∃ μ C : ℝ, 0 < μ ∧ 0 < C ∧
      ∀ {a : Aux}, (∀ j, ContDiff ℝ 2 (auxiliarySlot a j)) → ∀ z : Space3,
      ∀ {M F : ℝ}, 0 ≤ M → M ≤ μ → 0 ≤ F →
      (∀ j x, x ∈ closedBall z (1 / 4) → ‖auxiliarySlot a j x‖ ≤ M) →
      (∀ j x, x ∈ closedBall z (1 / 4) →
        ‖divergence (fun i p => physicalVacuumFlux c a p i j) x‖ ≤ A *
          ((∑ l : AuxiliarySlot × Axis, ‖partialD (auxiliarySlot a l.1) l.2 x‖) ^ 2 +
            M * (∑ l : (AuxiliarySlot × Axis) × Axis,
              ‖partialD (partialD (auxiliarySlot a l.1.1) l.1.2) l.2 x‖) + F)) →
      auxiliaryHessianL4 (cutAux (entranceBallCutoff z 0) a) ≤ C * (auxiliaryBallValueL4 a z + F) := by
  obtain ⟨μ,C,hμ,hC,h⟩ := exists_entranceBall_hessian_L4_C2_with_remainder c hA
  let I₄ := lpNorm (localBallIndicator 0) 4 volume
  have hI₄ : 0 ≤ I₄ := lpNorm_nonneg
  refine ⟨μ,C * (1 + I₄),hμ,by positivity,?_⟩
  intro a ha z M F hM hMμ hF hSup hSource
  let W : Function3 := fun _ => F
  have hm := memLp_restrict_closedBall (f := W) continuous_const z
  have hBound := h ha z (W := W) hM hMμ (fun _ => hF) hm hSup hSource
  have hW : lpNorm W 4 (volume.restrict (closedBall z (1 / 4))) = F * I₄ := by
    rw [← lpNorm_indicator_eq_restrict continuous_const measurableSet_closedBall]
    have he : (closedBall z (1 / 4)).indicator W = F • localBallIndicator z := by
      funext x
      unfold localBallIndicator
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hx : x ∈ closedBall z (1 / 4)
      · rw [indicator_of_mem hx, indicator_of_mem hx, mul_one]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
    rw [he, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hF, localBallIndicator_norm_eq]
  rw [hW] at hBound
  have hVal : 0 ≤ auxiliaryBallValueL4 a z := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hCoef : auxiliaryBallValueL4 a z + F * I₄ ≤ (1 + I₄) * (auxiliaryBallValueL4 a z + F) := by
    nlinarith [mul_nonneg hI₄ hVal]
  exact hBound.trans ((mul_le_mul_of_nonneg_left hCoef hC.le).trans_eq (by ring))

end QG.Scalar.Geometry.AuxiliaryPrice
