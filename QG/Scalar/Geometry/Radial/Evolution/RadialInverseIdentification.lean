import QG.Scalar.Fields.Reconstruction.RankTests
import QG.Scalar.Geometry.Normalization.RecenterWeighted
import QG.Scalar.Geometry.Flow.EinsteinFlow

/-! Identify a backward variational column using the installed forward
readings and conservation of the mixed symplectic pairing. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Composite QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Canonical.BH.Calibration QG.Boson QG.Scalar.Fields

open private equal_of_annular_signal from QG.Scalar.Geometry.Normalization.RecenterWeighted

set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem annular_toEnergy_smooth {f : Amp} (hf : Annular f) :
    SmoothEnergy (toEnergy units f) := by
  intro m
  let W (k : Space3) := bracket k ^ m * Real.sqrt ‖k‖
  have hW : Measurable W := by dsimp only [W, bracket]; fun_prop
  have hBound (k : Space3) : |W k| ≤ (1 : ℝ) * bracket k ^ (m+1) := by
    have hroot : Real.sqrt ‖k‖ ≤ bracket k :=
      Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (‖k‖ - 1 / 2)])
    have hb : 0 ≤ bracket k := Real.sqrt_nonneg _
    have hWk : 0 ≤ W k := mul_nonneg (pow_nonneg hb _) (Real.sqrt_nonneg _)
    rw [one_mul, abs_of_nonneg hWk, pow_succ]
    exact mul_le_mul_of_nonneg_left hroot (pow_nonneg hb _)
  have he : xWeight m (toEnergy units f) = weightedAmp f W := by
    funext k
    simp [W, xWeight, toEnergy, units, weightedAmp, smul_smul]
  rw [X, he]
  exact (weighted_amplitude_of_X (xWeight_annular_amp hf (m+1)) hW hBound).1

/-- If the physical forward comparison differentiates the original
annular readings, conservation against those forward variations
identifies the backward endpoint as the actual inverse. -/
theorem inverse_eq_of_annular_readings_and_symplectic_pairing
    (A : Canonical.BH.Continuation g J) (p : Prior) {a d : ℝ} {C : Amp → ℝ}
    (hJets : QG.Canonical.BH.RegularFlow.Jets (A.y a) (A.flow a d) (A.tangent a d) C)
    {f z : Amp} (hf : Amplitude f) (hz : Amplitude z)
    (hForward : ∀ b, Annular b → ∃ v, Amplitude v ∧
      (∀ c, Annular c → HasDerivAt
        (fun s => ell units c (A.flow a d (ray (A.y a) b s)))
        (2 * (pairAmp v c).im) 0) ∧
      (pairAmp z b).im = (pairAmp f v).im) :
    z =ᵐ[volume] (A.tangent a d).inverse f := by
  let S := A.tangent a d
  obtain ⟨M, hM⟩ := S.continuous.2
  obtain ⟨N, hN⟩ := S.continuous.1
  have hInv : Amplitude (S.inverse f) := (hM f hf).1
  apply equal_of_annular_signal (p := p) hz hInv
  intro b hb
  obtain ⟨v, hv, hd, hpair⟩ := hForward b hb
  have hDir : Amplitude (S.direct b) := (hN b hb.1).1
  have heq : v =ᵐ[volume] S.direct b := by
    apply equal_of_annular_signal (p := p) hv hDir
    intro c hc
    exact (hd c hc).unique (hJets.readingFirst b hb.1 (annular_toEnergy_smooth hb) c hc)
  unfold signal
  rw [hpair, realFrame_pair_congr (EventuallyEq.rfl) heq,
    ← realFrame_pair_congr (S.onto f hf).1 (EventuallyEq.rfl),
    S.symplectic _ _ hInv hb.1]

/-- Compactness provides a single closed slab containing all entrance
dates, the prior date and every intervening segment. -/
theorem exists_prior_centred_slab (p : Prior) {K : Set ℝ} (hK : IsCompact K) :
    ∃ T ≥ (0 : ℝ), ∀ a ∈ K, |a-p.date| ≤ T := by
  obtain ⟨T,hT⟩ := hK.exists_bound_of_continuousOn
    ((continuous_id.sub continuous_const : Continuous (fun a : ℝ => a - p.date)).continuousOn)
  exact ⟨max 0 T, le_max_left _ _, fun a ha =>
    (by simpa only [Real.norm_eq_abs, Pi.sub_apply, id_eq] using hT a ha : |a-p.date| ≤ T).trans (le_max_right _ _)⟩

/-- Assemble a fixed-stage bound from one signed energy constant and the
paired forward derivative identification. The backward amplitudes in the
premise are compared to the actual inverse in Lebesgue a.e. classes. -/
theorem compact_inverse_prior_orderSix_of_signed_variation
    (A : Canonical.BH.Continuation g J) (p : Prior) (n : ℕ) {K : Set ℝ}
    {T G : ℝ} (hT : 0 ≤ T) (hG : 0 ≤ G) (hCover : ∀ a ∈ K, |a-p.date| ≤ T)
    (hBackward : ∀ a ∈ K, ∀ j : Fin (p.count n),
      ∀ f ∈ ({p.e j, Complex.I • p.e j} : Set Amp),
        ∃ z, Amplitude z ∧ SmoothEnergy (toEnergy units z) ∧
          xNorm 6 (toEnergy units z) ≤ G * xNorm 6 (toEnergy units f) ∧
          ∀ b, Annular b → ∃ v, Amplitude v ∧
            (∀ c, Annular c → HasDerivAt
              (fun s => ell units c (A.flow a p.date (ray (A.y a) b s)))
              (2 * (pairAmp v c).im) 0) ∧
            (pairAmp z b).im = (pairAmp f v).im) :
    ∃ E ≥ (0 : ℝ), ∀ a ∈ K, ∀ j : Fin (p.count n),
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ∧
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ∧
      xNorm 6 (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ≤ E ∧
      xNorm 6 (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ≤ E := by
  let I := Icc (p.date - T) (p.date + T)
  obtain ⟨_, _, _, _, _, _, C, _, _, _, _, _, _, _, _, hMotion⟩ := A.moves I isCompact_Icc
  have hpI : p.date ∈ I := ⟨sub_le_self _ hT, le_add_of_nonneg_right hT⟩
  let H (j : Fin (p.count n)) :=
    xNorm 6 (toEnergy units (p.e j)) + xNorm 6 (toEnergy units (Complex.I • p.e j))
  let W := ∑ j, H j
  have hH (j : Fin (p.count n)) : 0 ≤ H j := add_nonneg (xNorm_nonneg _ _) (xNorm_nonneg _ _)
  have hW : 0 ≤ W := Finset.sum_nonneg fun j _ => hH j
  refine ⟨G * W, mul_nonneg hG hW, fun a ha j => ?_⟩
  have haI : a ∈ I := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hCover a ha)
    exact ⟨by linarith, by linarith⟩
  have hJets : QG.Canonical.BH.RegularFlow.Jets (A.y a) (A.flow a p.date) (A.tangent a p.date) C :=
    ((hMotion a haI).2.2.1 p.date hpI)
  have hJ : H j ≤ W := Finset.single_le_sum (fun i _ => hH i) (Finset.mem_univ j)
  have hEach (f : Amp) (hf : f ∈ ({p.e j, Complex.I • p.e j} : Set Amp)) :
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse f)) ∧
      xNorm 6 (toEnergy units ((A.tangent a p.date).inverse f)) ≤ G * W := by
    have hfA : Amplitude f := by
      rcases mem_insert_iff.mp hf with h | h
      · rw [h]
        exact (p.modes.2 j).1
      · rw [mem_singleton_iff.mp h]
        exact amplitude_smul _ (p.modes.2 j).1
    have hInit : xNorm 6 (toEnergy units f) ≤ H j := by
      rcases mem_insert_iff.mp hf with h | h
      · rw [h]
        exact le_add_of_nonneg_right (xNorm_nonneg _ _)
      · rw [mem_singleton_iff.mp h]
        exact le_add_of_nonneg_left (xNorm_nonneg _ _)
    obtain ⟨z,hz,hReg,hBound,hForward⟩ := hBackward a ha j f hf
    have he := inverse_eq_of_annular_readings_and_symplectic_pairing A p hJets hfA hz hForward
    have he' : toEnergy units z =ᵐ[volume] toEnergy units ((A.tangent a p.date).inverse f) := by
      filter_upwards [he] with k hk
      simp [toEnergy, weightedAmp, hk]
    constructor
    · intro m
      have hw : xWeight m (toEnergy units z) =ᵐ[volume]
          xWeight m (toEnergy units ((A.tangent a p.date).inverse f)) := by
        filter_upwards [he'] with k hk
        simp [xWeight, weightedAmp, hk]
      exact ⟨fun i => ((hReg m).1 i).ae_eq (hw.mono fun k hk => congrFun hk i),
        (hReg m).2.mp (hw.mono fun k hk h => hk ▸ h)⟩
    · rw [← xNorm_eq_of_ae 6 he']
      exact hBound.trans (mul_le_mul_of_nonneg_left (hInit.trans hJ) hG)
  have h₁ := hEach (p.e j) (mem_insert _ _)
  have h₂ := hEach (Complex.I • p.e j) (mem_insert_of_mem _ (mem_singleton _))
  exact ⟨h₁.1,h₂.1,h₁.2,h₂.2⟩

end QG.Scalar.Geometry.Dirichlet
