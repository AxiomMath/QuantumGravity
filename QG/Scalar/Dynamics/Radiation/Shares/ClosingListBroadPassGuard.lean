import QG.Scalar.Dynamics.Radiation.Trials.BroadArcGuard
import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadFrequencyFloor

/-! Frequency and energy margins after the two signed opening colours. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open private pass_time from QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A full signed pass preserves a diverging frequency price and has
arbitrarily small relative drift in the squared energy norm. -/
theorem BroadProfilePass.guard {c : Constants} {W : Windows} {N j₀ : ℕ}
    {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {δ a A : ℝ} {j : ℕ → ℕ} {sign : Bool}
    {L : ℕ → ℝ} {x y : ℕ → Amp} (h : BroadProfilePass C w δ a j sign L x y)
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop)
    (hA : 0 < A) (hj : ∀ᶠ n in atTop, r (j n) ≤ A * L n) (hLarge : BroadFrequencyLarge W L x) :
    BroadFrequencyLarge W L y ∧ ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      |xNorm 0 (toEnergy c (y n))^2 - xNorm 0 (toEnergy c (x n))^2| ≤
        ε * xNorm 0 (toEnergy c (x n))^2 := by
  obtain ⟨f, g, hf, hg, rfl⟩ := h
  let t : ℝ := if sign then 1 else -1
  have ht : t ∈ Icc (-1:ℝ) 1 := abs_le.mp (pass_time sign)
  constructor
  · intro K hK
    filter_upwards [hLarge (16*K) (mul_pos (by norm_num) hK),
      broad_arc_guard hf hw hδ ha hL hA hj zero_lt_one,
      broad_arc_guard hg hw hδ ha hL hA hj zero_lt_one] with n hn hf hg
    have hFirst := (hf t ht).1
    have hSecond := (hg t ht).1
    apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 16)
    calc
      16 * (K * (W.stage (L n^5):ℝ)^(-(23/32):ℝ)) =
          (16*K) * (W.stage (L n^5):ℝ)^(-(23/32):ℝ) := by ring
      _ < normAmp (weightAmp (fun k => ‖k‖) (x n))^2 := hn
      _ ≤ 4 * normAmp (weightAmp (fun k => ‖k‖) (f n t))^2 := hFirst
      _ ≤ 16 * normAmp (weightAmp (fun k => ‖k‖) (g n t))^2 :=
        (mul_le_mul_of_nonneg_left hSecond (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)
  · intro ε hε
    let η := min 1 (ε/3)
    have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by norm_num : (0:ℝ) < 3))
    have hη₁ : η ≤ 1 := min_le_left ..
    have hηε : 3 * η ≤ ε := by
      linarith only [show η ≤ ε/3 from min_le_right ..]
    filter_upwards [broad_arc_guard hf hw hδ ha hL hA hj hη,
      broad_arc_guard hg hw hδ ha hL hA hj hη] with n hf hg
    let E₀ := xNorm 0 (toEnergy c (x n))^2
    let E₁ := xNorm 0 (toEnergy c (f n t))^2
    let E₂ := xNorm 0 (toEnergy c (g n t))^2
    have hFirst : |E₁-E₀| ≤ η*E₀ := (hf t ht).2
    have hSecond : |E₂-E₁| ≤ η*E₁ := (hg t ht).2
    have hE₀ : 0 ≤ E₀ := sq_nonneg _
    have hE₁ : E₁ ≤ 2*E₀ := by
      have hUnit := mul_le_mul_of_nonneg_right hη₁ hE₀
      linarith only [(abs_le.mp hFirst).2, hUnit]
    change |E₂-E₀| ≤ ε*E₀
    calc
      _ = |(E₂-E₁)+(E₁-E₀)| := by rw [sub_add_sub_cancel]
      _ ≤ |E₂-E₁| + |E₁-E₀| := abs_add_le _ _
      _ ≤ η*E₁ + η*E₀ := add_le_add hSecond hFirst
      _ ≤ η*(2*E₀) + η*E₀ := add_le_add (mul_le_mul_of_nonneg_left hE₁ hη.le) le_rfl
      _ = (3*η)*E₀ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hηε hE₀

end QG.Scalar.Dynamics.Radiation
