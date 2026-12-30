import QG.Scalar.Dynamics.Einstein.Transport.OrbitReached

/-! Restrict the high-flight comparison to a subsequence on one signed prefix. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (AmpCore)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- A flight supplied on each signed prefix gives a flight on a strict
subsequence of the original dates, with the same limiting date. -/
theorem orbit_unit_prefix {c : Constants} {X : Realized c} {e : Canonical.Background X}
    {f : Factors X} {A : Shear c} {S : Sectors X.H} {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}
    {L s : ℕ → ℝ} {q : ℕ → Amp} {u : Amp} {t T : ℝ}
    (hl : ∀ n, 0 < L n) (hs : Tendsto s atTop (𝓝 t)) (ht : |t| < T)
    (hSub : ∀ {L q} {φ : ℕ → ℕ}, P L q → StrictMono φ → P (L ∘ φ) (q ∘ φ))
    (hFlight : ∀ {r : ℝ} {d : ℕ → ℝ}, |r| < T → Tendsto d atTop (𝓝 t) →
      (∀ n, d n ∈ uIcc 0 r) → ∃ p W, P L p ∧ OrbitHighFlight e f A S hl d q p W u t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (p : ℕ → Amp) (W : ℕ → Tangent),
      P (L ∘ φ) p ∧ OrbitHighFlight e f A S (L := L ∘ φ) (fun n => hl (φ n))
        (s ∘ φ) (q ∘ φ) p W u t := by
  classical
  obtain ⟨R, hRt, hRT⟩ := exists_between ht
  have hR : 0 ≤ R := (abs_nonneg t).trans hRt.le
  have hLate : ∀ᶠ n in atTop, s n ∈ uIcc 0 R ∨ s n ∈ uIcc 0 (-R) := by
    filter_upwards [hs.abs.eventually_lt_const hRt] with n hn
    rw [uIcc_of_le hR, uIcc_of_ge (neg_nonpos.mpr hR)]
    obtain ⟨hlo, hhi⟩ := abs_le.mp hn.le
    rcases le_total 0 (s n) with hPos | hNeg
    · exact Or.inl ⟨hPos, hhi⟩
    · exact Or.inr ⟨hlo, hNeg⟩
  have hChoose : ∃ r, |r| < T ∧ ∃ᶠ n in atTop, s n ∈ uIcc 0 r := by
    rcases frequently_or_distrib.mp hLate.frequently with hPos | hNeg
    · exact ⟨R, (abs_of_nonneg hR).trans_lt hRT, hPos⟩
    · exact ⟨-R, by simpa only [abs_neg, abs_of_nonneg hR] using hRT, hNeg⟩
  obtain ⟨r, hr, hOften⟩ := hChoose
  obtain ⟨φ, hφ, hφDate⟩ := extraction_of_frequently_atTop hOften
  -- Both choices converge to t. The selected dates also work when t is zero.
  let d (n : ℕ) := if s n ∈ uIcc 0 r then s n else s (φ n)
  have hd : Tendsto d atTop (𝓝 t) := hs.if' (hs.comp hφ.tendsto_atTop)
  have hdDate (n : ℕ) : d n ∈ uIcc 0 r := by
    by_cases hIn : s n ∈ uIcc 0 r
    · simpa only [d, ite_eq_left hIn] using hIn
    · simpa only [d, ite_eq_right hIn] using hφDate n
  have hdφ : d ∘ φ = s ∘ φ := funext fun n => ite_eq_left (hφDate n)
  obtain ⟨p, W, hP, hOrbit⟩ := hFlight hr hd hdDate
  refine ⟨φ, hφ, p ∘ φ, W ∘ φ, hSub hP hφ, ?_⟩
  rw [← hdφ]
  exact hOrbit.subseq hφ

end QG.Scalar.Dynamics.Einstein
