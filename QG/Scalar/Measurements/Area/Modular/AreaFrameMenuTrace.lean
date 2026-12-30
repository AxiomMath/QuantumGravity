import QG.Scalar.Measurements.Area.Modular.AreaFrameLocalTrace
import QG.Scalar.Measurements.Area.Modular.AreaFrameGroundRelative

/-! Local entry and mixture trace identities on the same physical menu corners. -/

noncomputable section

open QG.ScalarModel QG.Canonical.AreaSource
open scoped ENNReal

namespace QG.Scalar.Laboratory

open RelativeVariational
open private contained_iff_zeroReads asFrameProbability from QG.Scalar.Measurements.Area.Modular.AreaFrameLocalTrace
open private menuWeight_nonneg menuWeight_sum from QG.Scalar.Measurements.Area.Modular.AreaFrameMenu

variable {H : Hilbert}

private theorem frameCrossEntropy_finiteMix_of_finite {ι : Type*} [Fintype ι]
    (ρ σ : State H) (entry : ι → State H) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hRead : ∀ T, ρ.read T = ∑ i, (p i : ℂ) * (entry i).read T)
    (hFin : ∀ i, 0 < p i → crossEntropy (entry i) σ < ⊤) :
    crossEntropy ρ σ = ∑ i, ENNReal.ofReal (p i) * crossEntropy (entry i) σ := by
  obtain ⟨s, hs⟩ := oneDateState_diagonalizes σ
  apply frameCrossEntropy_finiteMix ρ σ entry p hp hRead hs
  intro i hi
  by_contra hn
  have h := hFin i hi
  rw [frameCrossEntropy_eq_diagonal (entry i) hs, ite_eq_right hn] at h
  exact (lt_irrefl ⊤) h

private theorem frameRelative_self (ρ : State H) : relative ρ ρ = 0 := by
  apply le_antisymm _ bot_le
  have h := relative_le_log_of_domination ρ ρ (a := 1) le_rfl
    (fun _ _ => by rw [one_mul])
  simpa using h

private theorem frameCrossEntropy_self (ρ : State H) : crossEntropy ρ ρ = vonNeumann ρ := by
  rw [← frameRelative_add_entropy_eq_cross, frameRelative_self, zero_add]

private theorem frameCrossEntropy_finiteMix_self {ι : Type*} [Fintype ι]
    (ρ : State H) (entry : ι → State H) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hRead : ∀ T, ρ.read T = ∑ i, (p i : ℂ) * (entry i).read T) :
    vonNeumann ρ = ∑ i, ENNReal.ofReal (p i) * crossEntropy (entry i) ρ := by
  obtain ⟨s, hs⟩ := oneDateState_diagonalizes ρ
  rw [← frameCrossEntropy_self]
  apply frameCrossEntropy_finiteMix ρ ρ entry p hp hRead hs
  let G := canonicalFrame (⟨s, hs⟩ : {b // Diagonalizes ρ b})
  intro i hi
  apply (contained_iff_zeroReads (entry i) s G).mpr
  intro j hj
  have hρ : oneDateOccupationProbability ρ G.basis j = 0 := by
    unfold oneDateOccupationProbability
    rw [hs.1]
    exact (asFrameProbability s G j).trans (G.weight_zero j hj)
  have hmix :
      oneDateOccupationProbability ρ G.basis j =
        ∑ k, p k * oneDateOccupationProbability (entry k) G.basis j := by
    unfold oneDateOccupationProbability
    rw [hRead, Complex.re_sum]
    simp only [Complex.re_ofReal_mul]
  have hle := Finset.single_le_sum
    (s := Finset.univ)
    (f := fun k => p k * oneDateOccupationProbability (entry k) G.basis j)
    (fun k _ => mul_nonneg (hp k) (oneDateOccupationProbability_nonneg _ _ _))
    (Finset.mem_univ i)
  rw [← hmix, hρ] at hle
  exact le_antisymm (nonpos_of_mul_nonpos_right hle hi) (oneDateOccupationProbability_nonneg _ _ _)

/-- The Holevo equality holds for the full corner. The mixture entropy
is finite, and each relative cost is taken against that same mixture. -/
theorem frameEntropy_finiteMix_eq {ι : Type*} [Fintype ι]
    (ρ : State H) (entry : ι → State H) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hRead : ∀ T, ρ.read T = ∑ i, (p i : ℂ) * (entry i).read T)
    (hFin : vonNeumann ρ < ⊤) :
    entropy ρ - ∑ i, p i * entropy (entry i) =
      ∑ i, if 0 < p i then p i * (relative (entry i) ρ).toReal else 0 := by
  have hMix := frameCrossEntropy_finiteMix_self ρ entry p hp hRead
  have hTerm (i : ι) : ENNReal.ofReal (p i) * crossEntropy (entry i) ρ < ⊤ :=
    (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)).trans_lt (hMix ▸ hFin)
  have hposFinite (i : ι) (hi : 0 < p i) : crossEntropy (entry i) ρ < ⊤ := by
    by_contra hn
    rw [not_lt_top_iff] at hn
    have ht := hTerm i
    rw [hn, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hi).ne'] at ht
    exact (lt_irrefl ⊤) ht
  have hEntropy : entropy ρ = ∑ i, p i * (crossEntropy (entry i) ρ).toReal := by
    unfold entropy
    rw [hMix, ENNReal.toReal_sum (fun i _ => (hTerm i).ne)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp _)]
  rw [hEntropy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hp i).eq_or_lt with hz | hi
  · simp [← hz]
  · rw [ite_eq_left hi, frameRelative_toReal_eq_cross_sub_entropy _ _ (hposFinite i hi), mul_sub]

/-- Finite blank entropy on the original corners and uniform ground
relative costs give the full common menu subtraction. -/
theorem sameFrame_menu_of_ground_relative {K : Hilbert} {M : Algebra K} {m : ℕ}
    (F : Corners K M) (entry : Option (Fin m) → State K) (ρ : State K)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hpSum : (∑ i, p i) ≤ 1)
    (hρ : ∀ A, ρ.read A = ∑ i, menuWeight p i * (entry i).read A)
    (r : ∀ n, State (F.space n)) (z : Option (Fin m) → ∀ n, State (F.space n))
    (hr : Restriction F ρ r) (hz : ∀ i, Restriction F (entry i) (z i))
    (hEqual : ∀ i n, vonNeumann (z i n) = vonNeumann (z none n))
    (hBlankFinite : ∀ n, vonNeumann (z none n) < ⊤)
    (C : Option (Fin m) → ℝ≥0∞) (hC : ∀ i, C i < ⊤)
    (hEntry : ∀ i n, relative (z i n) (z none n) ≤ C i) :
    ∃ s k, MenuFrames F entry ρ p s k := by
  have hEq (i n) : entropy (z i n) = entropy (z none n) :=
    congrArg ENNReal.toReal (hEqual i n)
  have hCross (i n) : crossEntropy (z i n) (z none n) < ⊤ := by
    rw [← frameRelative_add_entropy_eq_cross, hEqual]
    exact ENNReal.add_lt_top.mpr ⟨(hEntry i n).trans_lt (hC i), hBlankFinite n⟩
  let w := menuWeight p
  have hw := menuWeight_nonneg hp hpSum
  have hread (n : ℕ) (T : Op (F.space n)) :
      (r n).read T = ∑ k, (w k : ℂ) * (z k n).read T := by
    rw [hr n T, hρ]
    simp only [hz _ n T, w]
  have hMix (n : ℕ) :
      crossEntropy (r n) (z none n) = ∑ i, ENNReal.ofReal (w i) * crossEntropy (z i n) (z none n) :=
    frameCrossEntropy_finiteMix_of_finite (r n) (z none n) (fun i => z i n) w hw (hread n)
      (fun i _ => hCross i n)
  have hMixFinite (n : ℕ) : crossEntropy (r n) (z none n) < ⊤ := by
    rw [hMix]
    exact ENNReal.sum_lt_top.mpr fun i _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hCross i n)
  have hEnt {E : Hilbert} (a b : State E) (h : crossEntropy a b < ⊤) :
      vonNeumann a < ⊤ := by
    rw [← frameRelative_add_entropy_eq_cross] at h
    exact (ENNReal.add_lt_top.mp h).2
  apply sameFrame_menu_of_entry_ground_bounds F entry ρ p hp hpSum hρ r z hr hz hEq
    (fun i n => ⟨hEnt _ _ (hCross i n), hCross i n⟩)
    (fun n => ⟨hEnt _ _ (hMixFinite n), hMixFinite n⟩) _ _ _ _ C hC hEntry
  · intro i n
    rw [← hEq i n]
    exact (frameRelative_toReal_eq_cross_sub_entropy _ _ (hCross i n)).symm
  · intro n
    have h₁ (v : ℝ) : ∑ i, w i * v = v := by
      rw [← Finset.sum_mul, menuWeight_sum p, one_mul]
    rw [hMix, ENNReal.toReal_sum (fun i _ => (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hCross i n)).ne)]
    simp only [ENNReal.toReal_mul, mul_sub, Finset.sum_sub_distrib]
    rw [h₁]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.toReal_ofReal (show 0 ≤ w i from hw i)]
  · intro n
    rw [frameRelative_toReal_eq_cross_sub_entropy _ _ (hMixFinite n)]
    ring
  · intro n
    have hn := frameEntropy_finiteMix_eq (r n) (fun i => z i n) w hw (hread n)
      (hEnt _ _ (hMixFinite n))
    simpa only [hEq, show (∑ i, w i * entropy (z none n)) = entropy (z none n) by
      rw [← Finset.sum_mul, menuWeight_sum p, one_mul]] using hn

end QG.Scalar.Laboratory
