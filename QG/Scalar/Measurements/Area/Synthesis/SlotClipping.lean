import QG.Scalar.Measurements.Area.Synthesis.SlotPhysical
import QG.Scalar.Measurements.Area.Synthesis.MeshWickTails
import QG.Scalar.Measurements.Area.Synthesis.MeshCut
import QG.Scalar.Measurements.Area.Synthesis.MeshWhiteMoments

/-! Choosing the good Gaussian event and bounding the physical real
multiplier on the exterior clipping box. -/

noncomputable section

open Filter MeasureTheory Set Finset QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Scalar.Measurements.Area.Physical

namespace QG.Scalar.Measurements.Area.Synthesis

/-- The normalized clipping radius pays the family lengths and the
fourth-moment price, even when the latter includes a linear function
of the clipping radius from counting the grid points. -/
def slotClipRadius (l m : ℕ) (d pBase pTarget U : ℝ) : ℝ :=
  128 * (1 + d + pBase + pTarget + U^2 + l + m)

theorem slot_clipping_tail_budget (l m : ℕ) {d pBase pTarget U : ℝ}
    (hd : 0 ≤ d) (hp : 0 ≤ pBase) (ht : 0 ≤ pTarget) :
    let A := slotClipRadius l m d pBase pTarget U
    let P := Real.log 2 + max pTarget (pBase + d*A)
    0 ≤ A ∧
      ((l : ℝ) * (2 * Real.exp (-A^2 / 2)) + (m : ℝ) * (2 * Real.exp ((1 - A^2) / 4))) ≤
        Real.exp (-4*(P+U^2+Real.log 2)) := by
  intro A P
  have hl : (0 : ℝ) ≤ l := by positivity
  have hm : (0 : ℝ) ≤ m := by positivity
  have hA : 128 ≤ A := by
    dsimp [A, slotClipRadius]
    linarith only [hd, hp, ht, sq_nonneg U, hl, hm]
  have hA₀ : 0 ≤ A := by linarith only [hA]
  have hLog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h]
  have hD : d ≤ A / 128 := by
    dsimp [A, slotClipRadius]
    linarith only [hp, ht, sq_nonneg U, hl, hm]
  have hMax : max pTarget (pBase + d*A) ≤ pTarget + pBase + d*A := by
    exact max_le (by linarith only [hp, mul_nonneg hd hA₀]) (by linarith only [ht])
  have hPay : 16 * (1 + d + pBase + pTarget + U^2 + l + m) + 4*d*A ≤ A^2 / 16 := by
    have hScale : A / 8 ≤ A^2 / 32 := by
      nlinarith only [mul_le_mul_of_nonneg_right hA hA₀, hA]
    have hCost : 4*d*A ≤ A^2 / 32 := by
      nlinarith only [mul_le_mul_of_nonneg_right hD hA₀]
    have hEq : A = 128 * (1 + d + pBase + pTarget + U^2 + l + m) := rfl
    linarith only [hScale, hCost, hEq]
  have hPay' : A^2 / 16 ≤ (A^2 - 1) / 4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hA hA₀, hA]
  have hAll : l + m + 2*Real.log 2 + 4*(P + U^2 + Real.log 2) ≤ (A^2 - 1) / 4 := by
    apply le_trans _ (hPay.trans hPay')
    dsimp only [P]
    linarith only [hMax, hLog, hd, hp, ht, sq_nonneg U, hl, hm]
  refine ⟨hA₀, ?_⟩
  rw [show -4*(P+U^2+Real.log 2) = -(4*(P+U^2+Real.log 2)) by ring]
  refine mesh_good_event_mass_budget (n := l) (m := m) (p := l) (q := m)
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) ?_ ?_
  · linarith only [hAll, hm, sq_nonneg A]
  · linarith only [hAll, hl]

/-- One event for the linear and quadratically Wick-ordered coordinates
with enough remaining probability budget for the slot synthesis. -/
theorem slot_linear_wick_event {ι η : Type} [Fintype ι] [Fintype η]
    {K : QG.ScalarModel.Hilbert} (S : Sectors K) (b : WhiteBasis)
    (u : ι → realFrameSpace) (Q : η → WickForm) (σ : ι → ℝ) (ω : η → ℝ)
    (hσ : ∀ i, 0 < σ i) (hω : ∀ j, 0 < ω j)
    (hu : ∀ i, ‖u i‖ ≤ σ i)
    (hQ : ∀ j, (∑' ij : ℕ × ℕ, (Q j).matrix b ij.1 ij.2 ^ 2) ≤ (ω j)^2)
    {d pBase pTarget U : ℝ} (hd : 0 ≤ d) (hp : 0 ≤ pBase) (ht : 0 ≤ pTarget) :
    let A := slotClipRadius (Fintype.card ι) (Fintype.card η) d pBase pTarget U
    let P := Real.log 2 + max pTarget (pBase + d*A)
    ∃ G : Set (ℕ → ℝ), MeasurableSet G ∧
      (∀ y ∈ G, (∀ i, |whiteLinear b (u i) y| ≤ A*σ i) ∧
        (∀ j, |(Q j).quadraticPart.random b y| ≤ A^2*ω j)) ∧
      Gaussian.law.real Gᶜ ≤ Real.exp (-4*(P+U^2+Real.log 2)) := by
  intro A P
  obtain ⟨hA, hMass⟩ := slot_clipping_tail_budget (Fintype.card ι) (Fintype.card η) hd hp ht (U := U)
  obtain ⟨G, hG, hGood, hBad⟩ := gaussian_linear_wick_good_event S b u Q σ ω hσ hω hu hQ
    (W := A^2) hA
  exact ⟨G, hG, hGood, hBad.trans hMass⟩

/-- A cut physical column only charges the centre coordinates in the
real exponent. The remaining Borel variables may include an infinite
list for the corrected Wick term. -/
theorem slot_vertex_real_cut {ι : Type} [Fintype ι] {N k n : ℕ}
    {U R P V : ℝ} (hU : 16 ≤ U) (hR : 1 ≤ R) (hP : 0 ≤ P)
    (b : WhiteBasis) (u : ι → realFrameSpace) (r s : Fin k → Fin n → ι → ℝ)
    (hr : ∀ i j, ‖r i j‖ ≤ 1) (hs : ∀ i j, ‖s i j‖ ≤ 1)
    (uV : SlotMeshLabel ι N k n → realFrameSpace) (hV : ∀ ℓ, ‖uV ℓ‖ ≤ V)
    (ℓ : SlotMeshLabel ι N k n) :
    let v := slotVertexPoint U R r s ℓ
    let E := meshCell N (slotSpacing U R) (whiteVariables b u) ℓ.1 ∩
      whiteVariables b u ⁻¹' slotCentreBox P
    ∀ᵐ y ∂Gaussian.law, y ∈ E →
      -whiteLinear b (∑ i, v i • u i) y / 2 + ‖uV ℓ‖^2 / 4 ≤
        (Fintype.card ι : ℝ) * (P * (slotSpacing U R * N + slotStep U R * (2*k))) / 2 + V^2 / 4 := by
  intro v E
  obtain ⟨hδ, _, hρ, _, _⟩ := slot_schedule hU hR
  have hUnit (t : SlotLeg k) : ‖slotDirection r s ℓ.2.1 t‖ ≤ 1 := by
    unfold slotDirection
    cases h : ℓ.2.1 t.1 with
    | none => simp
    | some j =>
      cases hb : t.2
      · simpa [hb] using hr t.1 j
      · simpa [hb] using hs t.1 j
  have hCard : ℓ.2.2.card ≤ 2*k := by
    have h := card_le_univ (s := ℓ.2.2)
    simpa [SlotLeg, Nat.mul_comm] using h
  have hCard' : (ℓ.2.2.card : ℝ) ≤ (2*k : ℝ) := by exact_mod_cast hCard
  have hBound : ‖v‖ ≤ slotSpacing U R * N + slotStep U R * (2*k) :=
    (mesh_vertex_coordinate_bound hρ.le hδ.le ℓ.1 (slotDirection r s ℓ.2.1) ℓ.2.2
      (fun t _ => hUnit t)).trans
      (by gcongr)
  exact mesh_real_multiplier_cut b u v (uV ℓ) E hP
    (ae_of_all _ (fun y hy => hy.2)) hBound (hV ℓ)

end QG.Scalar.Measurements.Area.Synthesis
