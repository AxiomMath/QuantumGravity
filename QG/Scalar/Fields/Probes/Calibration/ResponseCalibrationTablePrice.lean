import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAssignmentSum

/-! The bounded-energy commutator on the full installed Einstein table. -/

noncomputable section
open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition Canonical.RadialDelay
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private originalRowMain_nonneg from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledShiftSum

private theorem anchorRadius_bounds {j : ℕ} (a : Index j)
    (ha : responseCalibrationRingIndex a ∈ responseCalibrationAnchorRings) :
    (1/16 : ℝ) ≤ radius a ∧ 2 * radius a ≤ 2 := by
  have he : radius a = (2 : ℝ)^responseCalibrationRingIndex a :=
    (responseCalibration_assignedRing a).2
  have hh := Finset.mem_Ico.mp ha
  have h₀ := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hh.1
  have h₁ : responseCalibrationRingIndex a ≤ 0 := by omega
  have h₂ := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr h₁
  rw [← he] at h₀ h₂
  constructor
  · norm_num at h₀ ⊢
    exact h₀
  · norm_num at h₂
    linarith

private theorem thirdRadius_bound {j : ℕ} (a : Index j)
    (ha : responseCalibrationRingIndex a ∈ responseCalibrationThirdRings j) :
    radius a ≤ 2 := by
  have he : radius a = (2 : ℝ)^responseCalibrationRingIndex a :=
    (responseCalibration_assignedRing a).2
  have h : responseCalibrationRingIndex a < 1 := (Finset.mem_filter.mp ha).2
  have h' := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr h
  rw [← he, zpow_one] at h'
  exact h'.le

/-- The finite diagonal main price in the divided counts. -/
def responseCalibrationTableMain {j : ℕ} (r : ℝ) (n : Index j → ℕ) : ℝ :=
  let X (a : Index j) := responseCalibrationOriginalAmplitude a r (n a)
  let m (a : Index j) := min 1 (radius a)⁻¹ * X a^2
  let a₀ := ∑ a, m a
  let c₂ := ∑ a, radius a * m a
  let H := ∑ a : Index j, if responseCalibrationRingIndex a ∈ responseCalibrationAnchorRings then X a else 0
  let U := ∑ a : Index j, if responseCalibrationRingIndex a ∈ responseCalibrationThirdRings j then
    Real.sqrt (radius a) * X a else 0
  (a₀^2+2*a₀*c₂) * H^2 * U

private def entryCommutatorValue {H : Hilbert} (P E T : Op H) (v w : H.E) : ℂ :=
  ⟪P (E w), T (P v)⟫_ℂ - ⟪P w, T (P (E v))⟫_ℂ

private theorem entryCommutatorValue_list_sum {H : Hilbert} {ι : Type*}
    (P E : Op H) (f : ι → Op H) (l : List ι) (v w : H.E) :
    entryCommutatorValue P E (l.map f).sum v w =
      (l.map fun a => entryCommutatorValue P E (f a) v w).sum := by
  induction l with
  | nil => simp [entryCommutatorValue]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, entryCommutatorValue, add_apply, inner_add_right] at *
    linear_combination ih

private theorem selected_entry_sum_bound {c : Constants} {j : ℕ} (B : Assignment j)
    (f : {e // e ∈ terms c B} → ℂ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ e, ‖f e‖ ≤ responseCalibrationSelectedWeight c B e * a) :
    ‖((terms c B).attach.map f).sum‖ ≤ 4 * a := by
  have hl (l : List {e // e ∈ terms c B}) :
      ‖(l.map f).sum‖ ≤ (l.map fun e => responseCalibrationSelectedWeight c B e * a).sum := by
    induction l with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (norm_add_le _ _).trans (add_le_add (h e) ih)
  refine (hl _).trans ?_
  rw [List.sum_map_mul_right]
  exact mul_le_mul_of_nonneg_right (responseCalibration_selectedWeight_sum_le c B) ha

/-- A single stage threshold handles the full table with its exact paired
polarization multiplicities. The diagonal error is set before that threshold. -/
theorem einsteinTable_gated_commutator_le (c : Constants) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : ℕ) (L : ℕ → ℝ) (hL : ∀ i, 0 < L i) (δ : ℝ), 0 < δ →
      ∀ {I : ℝ → Type*}, (∀ a, HilbertBasis (I a) ℂ
        (QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))) →
      ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ (d : ℕ), r₀ ≤ (2 : ℝ)^d →
        ∀ (x : Realized c) (W : Windows) (start cap D : ℝ), 0 ≤ D →
        ∀ (_hl : Late c W d) (_hj : W.stage ((2 : ℝ)^d) = j) (v w : x.H.E),
        let r := (2 : ℝ)^d
        let P := x.F.energy.P (Icc 0 D)
        let E := x.F.energy.bounded (responseCalibrationRowEnergySymbol D)
        let a (y : x.H.E) (n : Index j → ℕ) :=
          responseCalibrationCountPiece (fockCoordinates x.F) n (gated x W start cap d y)
        let T := atScale x W start cap d (einsteinTable c L hL (W.stage r))
        ‖entryCommutatorValue P E T v w‖ ≤
          r * ∑ n ∈ responseCalibrationGateCountBox c j r,
            (K * responseCalibrationTableMain r n + δ) * (‖a v n‖^2 + ‖a w n‖^2) := by
  obtain ⟨K, hK, hUse⟩ := einsteinKernel_gatedEntry_originalAnnular_le c
    (L₀ := 1/16) (H₀ := 2) (by norm_num) (by norm_num)
  refine ⟨48*K, by positivity, ?_⟩
  intro j L hL δ hδ I basis
  let A : Finset (Assignment j) := Finset.univ.filter fun B => responseCalibrationAssignmentSupported B.2.2
  let η := δ / (8 * max 1 (A.card : ℝ))
  have hη : 0 < η := div_pos hδ (by positivity)
  let σ (B : Assignment j) := if h : responseCalibrationAssignmentSupported B.2.2 then
    (responseCalibration_assignment_supported_order B.2.2 h).choose else Equiv.refl _
  have hσ (B : Assignment j) (h : B ∈ A) :
      responseCalibrationRingIndex (B.2.2 (σ B 0)) ∈ responseCalibrationAnchorRings ∧
      responseCalibrationRingIndex (B.2.2 (σ B 1)) ∈ responseCalibrationAnchorRings ∧
      responseCalibrationRingIndex (B.2.2 (σ B 2)) ∈ responseCalibrationThirdRings j := by
    have hb := (Finset.mem_filter.mp h).2
    simpa only [σ, dite_eq_left hb] using (responseCalibration_assignment_supported_order B.2.2 hb).choose_spec
  have hRows (B : ↥A) (e : {e // e ∈ terms c B.val}) :=
    hUse B.val (L j) (σ B) (hL j) e
      (anchorRadius_bounds _ (hσ B B.property).1).1
      (anchorRadius_bounds _ (hσ B B.property).1).2
      (anchorRadius_bounds _ (hσ B B.property).2.1).1
      (anchorRadius_bounds _ (hσ B B.property).2.1).2
      (thirdRadius_bound _ (hσ B B.property).2.2) η hη basis
  choose R _hOne hEst using hRows
  let Rs : Finset ℝ := insert 1 (Finset.univ.image
    (fun be : Σ B : ↥A, {e // e ∈ terms c B.val} => R be.1 be.2))
  have hRs : Rs.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let r₀ := Rs.max' hRs
  refine ⟨r₀, Finset.le_max' Rs 1 (Finset.mem_insert_self _ _), ?_⟩
  intro d hd x W start cap D hD hl hj v w
  subst j
  intro r P E a T
  let j := W.stage r
  let Q := responseCalibrationGateCountBox c j r
  let V (n : Index j → ℕ) := ‖a v n‖^2 + ‖a w n‖^2
  let M (B : Assignment j) (n : Index j → ℕ) := (1 + radius B.1 + radius B.2.1) *
    responseCalibrationOriginalRowMain B (σ B 2) r n
  let F (B : Assignment j) (e : {e // e ∈ terms c B}) :=
    entryCommutatorValue P E ((einsteinKernel c B (hL j) e).entry x W start cap d) v w
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hM (B : Assignment j) (n : Index j → ℕ) : 0 ≤ M B n := by
    have hS : 0 ≤ 1 + radius B.1 + radius B.2.1 := by linarith [radius_pos B.1, radius_pos B.2.1]
    exact mul_nonneg hS (originalRowMain_nonneg B hr (σ B 2) n)
  have hF (B : Assignment j) (hB : B ∈ A) :
      ‖((terms c B).attach.map (F B)).sum‖ ≤
        4 * (2*r * ∑ n ∈ Q, (K * M B n + η) * V n) := by
    apply selected_entry_sum_bound
    · exact mul_nonneg (mul_nonneg (by norm_num) hr) (Finset.sum_nonneg fun n _ =>
        mul_nonneg (add_nonneg (mul_nonneg hK (hM B n)) hη.le) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    · intro e
      let b : ↥A := ⟨B,hB⟩
      have hm : R b e ∈ Rs := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨b,e⟩, Finset.mem_univ _, rfl⟩)
      have hR : R b e ≤ r := (Finset.le_max' Rs _ hm).trans hd
      have h := hEst b e d hR x W start cap D hD hl rfl v w
      refine h.trans_eq ?_
      change 2*r * ∑ n ∈ Q, (responseCalibrationSelectedWeight c B e *
        (K * (1+radius B.1+radius B.2.1) * responseCalibrationOriginalRowMain B (σ B 2) r n + η)) *
          V n = _
      simp only [M, mul_assoc, ← Finset.mul_sum]
      ring
  have hZ (B : Assignment j) (hB : B ∉ A) : ((terms c B).attach.map (F B)).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hz
    exact einsteinKernel_gatedEntry_no_assignmentSupport x W start cap D hD d hl B (hL j) e
      (fun hb => hB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)) v w
  have hID : entryCommutatorValue P E T v w =
      ∑ B ∈ A, ((terms c B).attach.map (F B)).sum := by
    dsimp only [T, atScale]
    rw [entryCommutatorValue_list_sum, einsteinTable_sum c L hL]
    change (∑ B : Assignment j, ((terms c B).attach.map (F B)).sum) = _
    exact (Finset.sum_subset (Finset.subset_univ A) (fun B _ hB => hZ B hB)).symm
  have hError : 8 * (A.card : ℝ) * η ≤ δ := by
    have h := mul_le_mul_of_nonneg_right (le_max_right 1 (A.card : ℝ)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hη.le)
    have hDvd : (8 * max 1 (A.card : ℝ)) * η = δ := by
      dsimp only [η]
      exact mul_div_cancel₀ δ (ne_of_gt (by positivity : 0 < 8 * max 1 (A.card : ℝ)))
    linarith only [h, hDvd]
  rw [hID]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hF).trans ?_)
  have hDiag (n : Index j → ℕ) :
      8 * (∑ B ∈ A, (K * M B n + η)) ≤ 48*K * responseCalibrationTableMain r n + δ := by
    have hMain : ∑ B ∈ A, M B n ≤ 6 * responseCalibrationTableMain r n := by
      have h := responseCalibration_assignment_main_sum hr A σ hσ n
      refine h.trans_eq ?_
      unfold responseCalibrationTableMain
      ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_left hMain (show 0 ≤ 8*K by positivity)
    linarith only [h, hError]
  change _ ≤ r * ∑ n ∈ Q, (48*K * responseCalibrationTableMain r n + δ) * V n
  calc
    _ = ∑ n ∈ Q, (8 * ∑ B ∈ A, (K * M B n + η)) * (r * V n) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun B _ => ?_
      ring
    _ ≤ ∑ n ∈ Q, (48*K * responseCalibrationTableMain r n + δ) * (r * V n) :=
      Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (hDiag n)
        (mul_nonneg hr (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring

end QG.Scalar.Scattering.ParticleCalibration
