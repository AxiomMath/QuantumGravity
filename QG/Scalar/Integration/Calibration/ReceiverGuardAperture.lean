import QG.Scalar.Integration.Calibration.RegisteredReceiverOffScale
import QG.Scalar.Integration.Calibration.SelectedReceiverRows

/-! The rounded guard transfers the original free-energy aperture to the entered rows. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Integration

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open QG.ScalarModel.BH hiding Windows corrected
open QG.Canonical.BH (Windows corrected)
open private receiverMass_pos project_law from QG.Scalar.Integration.Calibration.SelectedReceiverOffScaleRows
open private chiBB from QG.Scalar.Fields.Energy.Traces.CorrectedSeries

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ} {b : Guard.Cut x s J}

private theorem rounded_half_free_le {n : ℕ} (k : Shell n)
    (hf : 0 ≤ sumEnergy c k id) : sumEnergy c k id / 2 ≤ Guard.A c k := by
  calc
    sumEnergy c k id / 2 = (1 / 2 : ℝ) * sumEnergy c k id := by ring
    _ ≤ (64 / 65 : ℝ) ^ 16 * sumEnergy c k id :=
      mul_le_mul_of_nonneg_right (by norm_num) hf
    _ ≤ Guard.A c k := (guardA_bounds c k).1

private theorem roundedAperture_tail (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (D : Op x.H) (hD : ‖D‖ ≤ 1)
    (hComm : ∀ E, MeasurableSet E → Commute D (((roundedObservable c).spectral S).P E))
    {L a : ℝ} (hL : 0 < L) (ha : 0 < a) (v : x.H.E)
    (hInt : Integrable ({t : ℝ | t / L ∉ Icc (a / 2) (2 * a)}.indicator (fun t => t / L))
      (x.F.energy.law v)) :
    let center := L * a / c.mass
    let A := (roundedObservable c).spectral S
    let I := Icc (center / 4) (2 * center)
    let z := A.P Iᶜ (D v)
    z ∈ x.F.energy.root.domain ∧
      freePrice x z ≤ (65 / 64 : ℝ) ^ 16 * receiverOffScalePrice x L a v := by
  intro center A I z
  let Q := {t : ℝ | t / L ∉ Icc (a / 2) (2 * a)}
  let vQ := x.F.energy.P Q v
  have hm := receiverMass_pos c
  have hc : 0 < center := div_pos (mul_pos hL ha) hm
  have hI : MeasurableSet I := measurableSet_Icc
  have hQ : MeasurableSet Q := (measurable_id.div_const L measurableSet_Icc).compl
  have hvLaw := project_law x.F.energy hQ v
  have hvDomain : vQ ∈ x.F.energy.root.domain := by
    apply (rootDom (freeOrbit x.F c.quantum).positive _).mpr
    change Integrable (fun t => t) (x.F.energy.law (x.F.energy.P Q v))
    rw [hvLaw]
    have hScaled : IntegrableOn (fun t => t / L) Q (x.F.energy.law v) :=
      (integrable_indicator_iff hQ).mp hInt
    simpa only [smul_eq_mul, mul_div_cancel₀ _ hL.ne'] using hScaled.const_mul L
  have hvPrice : freePrice x vQ = receiverOffScalePrice x L a v := by
    unfold freePrice rawMean ScalarModel.firstMoment receiverOffScalePrice
    rw [hvLaw, integral_indicator hQ, integral_div]
    change _ = _ / L * (L / c.mass)
    field_simp [id_eq]
    rfl
  have hproj : A.P Iᶜ vQ = A.P Iᶜ v := by
    apply S.ext
    intro n
    have hFree : S.wave n vQ =ᵐ[volume] fun k =>
        if (freeTotal c.hbar k).1 ∈ Q then S.wave n v k else 0 := by
      change S.wave n (x.F.energy.P Q v) =ᵐ[volume] _
      rw [x.F.totalEnergy Q hQ, hF, show (S.fock c.hbar).charge =
        (ShellObservable.charge c.hbar).spectral S from rfl]
      filter_upwards [(ShellObservable.charge c.hbar).spectral_event S
        (Prod.fst ⁻¹' Q) (measurable_fst hQ) n v] with k hk
      have he : ((ShellObservable.charge c.hbar).value n k ∈ Prod.fst ⁻¹' Q) ↔
          (freeTotal c.hbar k).1 ∈ Q := Iff.rfl
      by_cases ht : (freeTotal c.hbar k).1 ∈ Q
      · simpa only [ite_eq_left ht, ite_eq_left (he.mpr ht)] using hk
      · simpa only [ite_eq_right ht, ite_eq_right (fun ht' => ht (he.mp ht'))] using hk
    filter_upwards [(roundedObservable c).spectral_event S Iᶜ hI.compl n vQ,
      (roundedObservable c).spectral_event S Iᶜ hI.compl n v, hFree] with k hk hk' hfk
    rw [hk, hk', hfk]
    by_cases hOut : (roundedObservable c).value n k ∈ Iᶜ
    · rw [ite_eq_left hOut, ite_eq_left hOut]
      apply ite_eq_left
      by_contra ht
      have ht' : (freeTotal c.hbar k).1 / L ∈ Icc (a / 2) (2 * a) := by
        simpa only [Q, mem_ofPred_eq, not_not] using ht
      have hRescale : sumEnergy c k id = (L / c.mass) * ((freeTotal c.hbar k).1 / L) := by
        rw [← freeTotal_div_mass]
        field_simp
      have hLo : center / 2 ≤ sumEnergy c k id := calc
        _ = (L / c.mass) * (a / 2) := by dsimp only [center]; ring
        _ ≤ _ := hRescale ▸ mul_le_mul_of_nonneg_left ht'.1 (div_nonneg hL.le hm.le)
      have hHi : sumEnergy c k id ≤ 2 * center := calc
        _ = (L / c.mass) * ((freeTotal c.hbar k).1 / L) := hRescale
        _ ≤ (L / c.mass) * (2 * a) := mul_le_mul_of_nonneg_left ht'.2 (div_nonneg hL.le hm.le)
        _ = _ := by dsimp only [center]; ring
      have hHalf := rounded_half_free_le (c := c) k (by linarith only [hLo, hc])
      apply hOut
      change Guard.A c k ∈ Icc (center / 4) (2 * center)
      exact ⟨by linarith only [hHalf, hLo], (guardA_bounds c k).2.1.trans hHi⟩
    · rw [ite_eq_right hOut, ite_eq_right hOut]
  have hSpectral (E : Set ℝ) (hE : MeasurableSet E) : Commute (A.P Iᶜ) (A.P E) := by
    show A.P Iᶜ * A.P E = A.P E * A.P Iᶜ
    rw [← A.inter _ _ hI.compl hE, inter_comm, A.inter _ _ hE hI.compl]
  have hNorm : ‖A.P Iᶜ‖ ≤ 1 := by
    have hp : IsStarProjection (A.P Iᶜ) := ⟨?_, A.symm _ hI.compl⟩
    · exact hp.norm_le
    · change A.P Iᶜ * A.P Iᶜ = A.P Iᶜ
      rw [← A.inter _ _ hI.compl hI.compl, inter_self]
  have hZ : z = (D * A.P Iᶜ) vQ := by
    rw [mul_apply_eq_comp, hproj]
    exact DFunLike.congr_fun (hComm Iᶜ hI.compl).eq.symm v
  have hProductNorm : ‖D * A.P Iᶜ‖ ≤ 1 := calc
    _ ≤ ‖D‖ * ‖A.P Iᶜ‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := mul_le_mul hD hNorm (norm_nonneg _) zero_le_one
    _ = 1 := one_mul _
  have hTailBound := commuting_contraction_freePrice S hF (D * A.P Iᶜ)
    hProductNorm (fun E hE => (hComm E hE).mul_left (hSpectral E hE)) hvDomain
  simpa only [← hZ, hvPrice] using hTailBound

private theorem roundedAperture_split (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {center : ℝ} (hc : 0 < center) (y : x.H.E) :
    let A := (roundedObservable c).spectral S
    let I := Icc (center / 4) (2 * center)
    let yI := A.P I y
    let yQ := A.P Iᶜ y
    yI + yQ = y ∧
      ∀ᵐ t ∂x.F.energy.law yI, t / c.mass ∈ Icc (center / 4) (4 * center) := by
  intro A I yI yQ
  have hI : MeasurableSet I := measurableSet_Icc
  have hSplit : yI + yQ = y := by
    apply S.ext
    intro n
    filter_upwards [S.wave_add n yI yQ, (roundedObservable c).spectral_event S I hI n y,
      (roundedObservable c).spectral_event S Iᶜ hI.compl n y] with k hadd hk hk'
    rw [hadd]
    change S.wave n yI k + S.wave n yQ k = S.wave n y k
    rw [hk, hk']
    by_cases ht : (roundedObservable c).value n k ∈ I <;> simp [ht]
  have hWideBand : ∀ᵐ t ∂x.F.energy.law yI, t / c.mass ∈ Icc (center / 4) (4 * center) := by
    apply freeEnergy_support S hF yI measurableSet_Icc
    intro n
    refine ((roundedObservable c).spectral_event S I hI n y).mono fun k hk hOut => ?_
    have hNot : (roundedObservable c).value n k ∉ I := by
      intro hin
      change Guard.A c k ∈ Icc (center / 4) (2 * center) at hin
      have hfLo := hin.1.trans (guardA_bounds c k).2.1
      have hfHalf := rounded_half_free_le (c := c) k (by linarith only [hfLo, hc])
      exact hOut ⟨hfLo, by linarith only [hfHalf, hin.2]⟩
    exact hk.trans (ite_eq_right hNot)
  exact ⟨hSplit, hWideBand⟩

/-- The ordinary free aperture is inflated just once to account for
the guard's rounded-energy events. The row weights stay equal to one. -/
theorem receiverGuard_excludedRows (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : Windows b) (P G : Op x.H) (hGuard : GuardInput S b P G)
    {L a : ℝ} (hL : 0 < L) (ha : 0 < a) (v : x.H.E)
    (hInt : Integrable ({t : ℝ | t / L ∉ Icc (a / 2) (2 * a)}.indicator (fun t => t / L))
      (x.F.energy.law v)) :
    let center := L * a / c.mass
    let y := G (b.guardOp (P v))
    let F (j : ℕ) := if s.floor ≤ j ∧ (r j < center / 16 ∨ 16 * center < r j)
      then corrected h j y else 0
    Summable (fun j => |F j|) ∧
      (∑' j, |F j|) ≤
        (1024 + 16 * correctionRatioSup h * (wideWindowSupNorm h) ^ 2) *
          ((65 / 64 : ℝ) ^ 16 * receiverOffScalePrice x L a v) := by
  intro center y F
  let A := (roundedObservable c).spectral S
  let I := Icc (center / 4) (2 * center)
  let D := G * b.guardOp * P
  let yI := A.P I y
  let yQ := A.P Iᶜ y
  have hc : 0 < center := div_pos (mul_pos hL ha) (receiverMass_pos c)
  have hComm (E : Set ℝ) (hE : MeasurableSet E) : Commute D (A.P E) := by
    simpa only [hGuard.rounded] using (hGuard.events E hE).2
  have hTailBound : yQ ∈ x.F.energy.root.domain ∧
      freePrice x yQ ≤ (65 / 64 : ℝ) ^ 16 * receiverOffScalePrice x L a v :=
    roundedAperture_tail S hF D hGuard.normInput hComm hL ha v hInt
  have hSplit : yI + yQ = y := (roundedAperture_split S hF hc y).1
  have hWideBand : ∀ᵐ t ∂x.F.energy.law yI,
      t / c.mass ∈ Icc (center / 4) (4 * center) := (roundedAperture_split S hF hc y).2
  have hSame (j : ℕ) (hj : r j < center / 16 ∨ 16 * center < r j) :
      corrected h j y = corrected h j yQ := by
    have hSep (t : ℝ) (ht : t / c.mass ∈ Icc (center / 4) (4 * center)) :
        ¬ (r j / 4 < t / c.mass ∧ t / c.mass < 4 * r j) := by
      intro hBand
      rcases hj with hj | hj
      · linarith only [ht.1, hBand.2, hj]
      · linarith only [ht.2, hBand.1, hj]
    have hr : 0 < r j := by unfold r; positivity
    have hN : freeWindow x (s.χ j) yI = 0 := by
      exact graphUnique (graphBounded _ (chiBB c s j) _)
        ((graphZero _ (chiBB c s j).1).mpr (hWideBand.mono fun t ht => by
          apply Complex.ofReal_eq_zero.mpr
          by_contra hn
          have he := (s.support j).2.1 (subset_closure hn)
          exact hSep t ht ⟨by linarith only [he.1, hr], by linarith only [he.2, hr]⟩))
    have hW : freeWindow x (fun t => h.ξ (t / r j)) yI = 0 := by
      have hBB := wideWindow_borel h j
      exact graphUnique (graphBounded _ hBB _)
        ((graphZero _ hBB.1).mpr (hWideBand.mono fun t ht => by
          apply Complex.ofReal_eq_zero.mpr
          by_contra hn
          have he := h.wide.2.1 (subset_closure hn)
          exact hSep t ht ⟨by linarith only [(lt_div_iff₀ hr).mp he.1], (div_lt_iff₀ hr).mp he.2⟩))
    have hN' : freeWindow x (s.χ j) y = freeWindow x (s.χ j) yQ := by
      rw [← hSplit, map_add, hN, zero_add]
    have hW' : freeWindow x (fun t => h.ξ (t / r j)) y =
        freeWindow x (fun t => h.ξ (t / r j)) yQ := by
      rw [← hSplit, map_add, hW, zero_add]
    simp only [corrected, hN', hW']
  obtain ⟨hRows, hCost⟩ := corrected_series_le h hTailBound.1
  have hLe (j : ℕ) : |F j| ≤ |if s.floor ≤ j then corrected h j yQ else 0| := by
    by_cases hj : s.floor ≤ j ∧ (r j < center / 16 ∨ 16 * center < r j)
    · simp only [F, ite_eq_left hj, ite_eq_left hj.1, hSame j hj.2, le_rfl]
    · simpa only [F, ite_eq_right hj, abs_zero] using abs_nonneg
        (if s.floor ≤ j then corrected h j yQ else 0)
  have hSum := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hLe hRows
  have hRatio : 0 ≤ correctionRatioSup h :=
    (div_nonneg (norm_nonneg _) (sq_nonneg _)).trans (correctionRatio_le_sup h (j := s.floor) le_rfl)
  exact ⟨hSum, ((hSum.tsum_le_tsum hLe hRows).trans hCost).trans
    (mul_le_mul_of_nonneg_left hTailBound.2 (by positivity))⟩

end QG.Scalar.Integration
