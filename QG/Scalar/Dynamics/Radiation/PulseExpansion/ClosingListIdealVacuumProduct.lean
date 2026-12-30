import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealProduct
import QG.Spectral.Powers

/-! Compose the first variation along an isometric word of fixed length. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {H : Hilbert}

private def idealVacuumProductColumn (U₀ : ℕ → Unitary H H) (Y : ℕ → H.E) : ℕ → H.E
  | 0 => 0
  | j+1 => Y j + U₀ j (idealVacuumProductColumn U₀ Y j)

/-- The zero-strength letters transport the first variations on the same
energy graph. The resulting column is chosen before the strength and word. -/
theorem idealWordPrefix_vacuum_variation (E : Spectrum H) (_hE : E.nonnegative) (Ω : H.E)
    (N k : ℕ) {C K η δ : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (U₀ : ℕ → Unitary H H) (Y : ℕ → H.E)
    (hBase : ∀ j < N, U₀ j Ω = Ω ∧
      (∀ v D, E.graphBound k v D → E.graphBound k (U₀ j v) (C*D)) ∧
      ⟪Ω,Y j⟫_ℂ = 0 ∧ E.graphBound k (Y j) K) :
    ∃ W : H.E, ⟪Ω,W⟫_ℂ = 0 ∧ E.graphBound k W ((C+1)^N*K) ∧
      ∀ (b : ℝ) (U : ℕ → H.E → H.E),
        (∀ j < N, Isometry (U j) ∧ (∀ v, U j (Ω+b • v) = U j Ω+b • U j v) ∧
          ‖U j Ω - Ω - b • Y j‖ ≤ K*(b^2+δ) ∧
          ∀ v D, E.graphBound k v D → ‖U j v - U₀ j v‖ ≤ K*(|b|+η)*D) →
        ‖idealWordPrefix U N Ω - Ω - b • W‖ ≤ (N:ℝ)*(2*(C+1)^N*K^2)*(b^2+δ+|b| * η) := by
  let W := idealVacuumProductColumn U₀ Y
  have hCK : 1 ≤ C+1 := by linarith
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hW (j : ℕ) (hj : j ≤ N) : ⟪Ω,W j⟫_ℂ = 0 ∧ E.graphBound k (W j) ((C+1)^j*K) := by
    induction j with
    | zero =>
      refine ⟨inner_zero_right _, 0, graphMem.mpr ((E.power (k : ℝ)).graph.zero_mem), ?_⟩
      simpa only [norm_zero, pow_zero, one_mul] using hK₀
    | succ j ih =>
      have hj' : j < N := Nat.lt_of_succ_le hj
      obtain ⟨hFix,hProp,hYOrth,hYGraph⟩ := hBase j hj'
      obtain ⟨hOrth,hGraph⟩ := ih hj'.le
      have hUOrth : ⟪Ω,U₀ j (W j)⟫_ℂ = 0 := by
        rw [← hFix, (U₀ j).inner_map_map, hOrth]
      obtain ⟨y,hy,hyN⟩ := hYGraph
      obtain ⟨z,hz,hzN⟩ := hProp _ _ hGraph
      change ⟪Ω, Y j + U₀ j (W j)⟫_ℂ = 0 ∧
        E.graphBound k (Y j + U₀ j (W j)) ((C+1)^(j+1)*K)
      refine ⟨by rw [inner_add_right, hYOrth, hUOrth, add_zero], y+z,
        graphMem.mpr ((E.power (k : ℝ)).graph.add_mem (graphMem.mp hy) (graphMem.mp hz)), ?_⟩
      calc
        _ ≤ K + C*((C+1)^j*K) := (norm_add_le _ _).trans (add_le_add hyN hzN)
        _ ≤ (C+1)^j*K + C*((C+1)^j*K) :=
          add_le_add (le_mul_of_one_le_left hK₀ (one_le_pow₀ hCK)) le_rfl
        _ = _ := by rw [pow_succ]; ring
  refine ⟨W N, (hW N le_rfl).1, (hW N le_rfl).2, ?_⟩
  intro b U hU
  let V (j : ℕ) (v : H.E) := U₀ j v + b • Y j
  let P := (C+1)^N*K^2
  have hP : K ≤ P := by
    calc
      K ≤ K^2 := by simpa only [pow_two] using le_mul_of_one_le_left hK₀ hK
      _ ≤ P := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hCK)
  have hRef (j : ℕ) (hj : j ≤ N) : idealWordPrefix V j Ω = Ω+b • W j := by
    induction j with
    | zero => simp [W, idealVacuumProductColumn]
    | succ j ih =>
      have hj' : j < N := Nat.lt_of_succ_le hj
      rw [idealWordPrefix_succ, ih hj'.le]
      change U₀ j (Ω+b • W j) + b • Y j = Ω+b • (Y j + U₀ j (W j))
      rw [map_add, LinearMapClass.map_smul_of_tower (U₀ j), (hBase j hj').1, smul_add]
      abel
  have hStep (j : ℕ) (hj : j < N) :
      ‖U j (idealWordPrefix V j Ω) - V j (idealWordPrefix V j Ω)‖ ≤
        (2*P)*(b^2+δ+|b| * η) := by
    obtain ⟨_,hAff,hVac,hDiff⟩ := hU j hj
    have hD : K*((C+1)^j*K) ≤ P := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hCK hj.le) hK₀) hK₀).trans_eq ?_
      dsimp only [P]
      ring
    have hηb : 0 ≤ |b| * η := mul_nonneg (abs_nonneg _) hη
    have hVac' : ‖U j Ω - Ω - b • Y j‖ ≤ P*(b^2+δ+|b| * η) :=
      hVac.trans (mul_le_mul hP (le_add_of_nonneg_right hηb) (add_nonneg (sq_nonneg _) hδ)
        (hK₀.trans hP))
    have hDiff' : ‖b • (U j (W j) - U₀ j (W j))‖ ≤ P*(b^2+δ+|b| * η) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ |b| * (K*(|b|+η)*((C+1)^j*K)) :=
          mul_le_mul_of_nonneg_left (hDiff _ _ (hW j hj.le).2) (abs_nonneg _)
        _ = K*((C+1)^j*K)*(b^2+|b| * η) := by rw [← sq_abs b]; ring
        _ ≤ P*(b^2+δ+|b| * η) := mul_le_mul hD (by linarith)
          (add_nonneg (sq_nonneg _) hηb) (hK₀.trans hP)
    rw [hRef j hj.le]
    change ‖U j (Ω+b • W j) - (U₀ j (Ω+b • W j) + b • Y j)‖ ≤ _
    rw [hAff, map_add, LinearMapClass.map_smul_of_tower (U₀ j), (hBase j hj).1]
    have hSplit : U j Ω+b • U j (W j) - (Ω+b • U₀ j (W j)+b • Y j) =
        U j Ω - Ω - b • Y j + b • (U j (W j) - U₀ j (W j)) := by
      rw [smul_sub]
      abel
    rw [hSplit]
    exact ((norm_add_le _ _).trans (add_le_add hVac' hDiff')).trans_eq (by ring)
  have h := idealWordPrefix_norm_le (v := Ω) (n := N) (fun j hj => (hU j hj).1) hStep
  rw [hRef N le_rfl, ← sub_sub] at h
  simpa only [P, mul_assoc] using h

/-- An arbitrary signed phase in the frame preserves the affine identity. -/
theorem idealMovingLetter_affine (S : Sectors H) (U : ℕ → Unitary H H)
    (labels : ℕ → Amp) (angle : ℕ → ℝ) (j : ℕ) (u v : H.E) (b : ℝ) :
    idealMovingLetter S U labels angle j (u+b • v) =
      idealMovingLetter S U labels angle j u + b • idealMovingLetter S U labels angle j v := by
  simp only [idealMovingLetter, map_add, smul_add]
  rw [LinearMapClass.map_smul_of_tower (S.displacement (labels j)),
    LinearMapClass.map_smul_of_tower (U j), smul_comm (cis (angle j)) b,
    LinearMapClass.map_smul_of_tower (S.displacement (labels (j+1))).symm b]

/-- Signed moving frames supply both the isometry and affine conditions of
the fixed-length composition without further assumptions on the labels. -/
theorem idealMovingWord_vacuum_variation (S : Sectors H) (E : Spectrum H) (hE : E.nonnegative)
    (Ω : H.E) (N k : ℕ) {C K η δ : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (U₀ : ℕ → Unitary H H) (Y : ℕ → H.E)
    (hBase : ∀ j < N, U₀ j Ω = Ω ∧
      (∀ v D, E.graphBound k v D → E.graphBound k (U₀ j v) (C*D)) ∧
      ⟪Ω,Y j⟫_ℂ = 0 ∧ E.graphBound k (Y j) K) :
    ∃ W : H.E, ⟪Ω,W⟫_ℂ = 0 ∧ E.graphBound k W ((C+1)^N*K) ∧
      ∀ (b : ℝ) (U : ℕ → Unitary H H) (labels : ℕ → Amp) (angle : ℕ → ℝ),
        (∀ j < N, ‖idealMovingLetter S U labels angle j Ω - Ω - b • Y j‖ ≤ K*(b^2+δ) ∧
          ∀ v D, E.graphBound k v D → ‖idealMovingLetter S U labels angle j v - U₀ j v‖ ≤
            K*(|b|+η)*D) →
        ‖idealWordPrefix (idealMovingLetter S U labels angle) N Ω - Ω - b • W‖ ≤
          (N:ℝ)*(2*(C+1)^N*K^2)*(b^2+δ+|b| * η) := by
  obtain ⟨W,hOrth,hGraph,hBound⟩ := idealWordPrefix_vacuum_variation E hE Ω N k hC hK hη hδ U₀ Y hBase
  refine ⟨W,hOrth,hGraph,?_⟩
  intro b U labels angle hResidual
  exact hBound b (idealMovingLetter S U labels angle) fun j hj =>
    ⟨idealMovingLetter_isometry S U labels angle j, (fun v => idealMovingLetter_affine S U labels angle j Ω v b),
      hResidual j hj⟩

end QG.Scalar.Dynamics.Radiation
