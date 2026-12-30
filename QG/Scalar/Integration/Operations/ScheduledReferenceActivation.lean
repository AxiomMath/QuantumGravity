import QG.Scalar.Integration.Operations.InstalledDyadicClockSchedule
import QG.Scalar.Geometry.Radial.Mesh.RadialActivationCost

/-! Pay the actual common reference activation cost before choosing stage starts. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH QG.Canonical.ClockMargins
open QG.Scalar.Geometry
open private radialDyad_tendsto StageSchedule.dyadicDepth_eventually
  from QG.Scalar.Integration.Operations.DyadicClockMesh

private theorem depth_four_le {m : ℕ → ℕ}
    (hStep : ∀ j, m (j + 1) = m j ∨ m (j + 1) = m j + 1)
    (hSep : ∀ j k, j < k → m (j + 1) ≠ m j → m (k + 1) ≠ m k → j + 10 < k)
    (j : ℕ) : m (j + 4) ≤ m j + 1 := by
  have hPair (a b : ℕ) (hab : a < b) (hd : b ≤ a + 10) :
      m (a + 1) = m a ∨ m (b + 1) = m b := by
    by_contra! h
    exact (not_lt_of_ge hd) (hSep a b hab h.1 h.2)
  have h01 := hPair j (j+1) (by omega) (by omega)
  have h02 := hPair j (j+2) (by omega) (by omega)
  have h03 := hPair j (j+3) (by omega) (by omega)
  have h12 := hPair (j+1) (j+2) (by omega) (by omega)
  have h13 := hPair (j+1) (j+3) (by omega) (by omega)
  have h23 := hPair (j+2) (j+3) (by omega) (by omega)
  have h₀ := hStep j
  have h₁ := hStep (j+1)
  have h₂ := hStep (j+2)
  have h₃ := hStep (j+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h01 h02 h03 h12 h13 h23 h₁ h₂ h₃
  omega

/-- The scheduled cost at each stage includes the fixed physical price
for both reference profiles on the whole enlarged activation interval. -/
def ScheduleInputs.withFixedCost (A : ScheduleInputs) (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) :
    ScheduleInputs where
  __ := A
  cost n R := max |A.cost n R| (B n)
  costSubpower := by
    intro n ε hε
    have hConst := (tendsto_rpow_atTop hε).eventually_ge_atTop (B n)
    filter_upwards [A.costSubpower n ε hε, hConst] with R hCost hFixed
    change |max |A.cost n R| (B n)| ≤ R ^ (0 + ε)
    rw [abs_of_nonneg ((hB n).trans (le_max_right _ _)), zero_add]
    exact max_le (by simpa only [id_eq, zero_add, add_zero] using hCost) hFixed

private theorem referenceActivation_fixedCost {J : ℝ} (a : QG.Canonical.BH.Pair J) (s : Schedule)
    (n : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (i : Bool) (t : ℝ), t ∈ Icc 0 (200 * max 100 (n + 1 : ℝ)) →
      (∀ k ≤ 2, decay (referencePath a i t) k B) ∧ xNorm 10 (referencePath a i t) ≤ B := by
  obtain ⟨j, hj⟩ := ((s.slow s.h (by simp)).1.eventually_ge_atTop (max 100 (n + 1 : ℝ))).exists
  obtain ⟨B, hB₀, hB⟩ := exists_referenceActivationCost a s 10 j
  have hPost (l : ℕ) : s.h l ≤ s.h (l + 1) := by
    have h := (le_div_iff₀ ((s.slow s.h (by simp)).2.2 l)).1 (s.adjacent l).1
    simpa only [one_mul] using h
  have hMono : Monotone s.h := monotone_nat_of_le_succ hPost
  have hBound := hj.trans (hMono (Nat.le_add_right j 4))
  exact ⟨B, hB₀, fun i t ht => hB i t
    ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_left hBound (by norm_num))⟩⟩

/-- There is one common stage selection that pays both original order-ten
reference costs. The preceding stage tests, bandwidth and overlap probes
are carried along via their existing stage inputs. The price is chosen
before the dyadic starts and is valid at the actual enlarged dates. -/
theorem exists_paidReferenceActivationSchedule {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (base : Schedule) (A : ScheduleInputs) :
    ∃ (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
      (S : StageSchedule (A.withFixedCost B hB)) (p : ℕ → ℕ)
      (hStart : ∀ n, S.start n = r (p n)) (hGap : ∀ n, p n + 12 ≤ p (n + 1)),
      let s := S.installedDyadicClockSchedule base (S.dyadicDepth_spacing p hStart hGap).1
      ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j (r j ^ ScheduleInputs.exponent (s.m j)) := by
  choose B hB hCost using referenceActivation_fixedCost a base
  obtain ⟨S, p, hStart, hGap⟩ := existsDyadicStageSchedule (A.withFixedCost B hB)
  let steps := S.dyadicDepth_spacing p hStart hGap
  let s := S.installedDyadicClockSchedule base steps.1
  refine ⟨B, hB, S, p, hStart, hGap, ?_⟩
  apply referenceActivationCost_of_stage a s 10 S (fun j => s.m j)
  filter_upwards [StageSchedule.dyadicDepth_eventually S] with j hDepth
  have hm : s.m = S.dyadicDepth := rfl
  have hHeight : s.h (j + 4) ≤ max 100 (s.m j + 1 : ℝ) := by
    apply max_le_max le_rfl
    exact_mod_cast (depth_four_le steps.1 steps.2 j)
  refine ⟨by rw [hm, hDepth], Nat.le_succ _, ?_⟩
  intro i t ht
  obtain ⟨hd, hx⟩ := hCost (s.m j) i t
    ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_left hHeight (by norm_num))⟩
  have hPrice : B (s.m j) ≤ (A.withFixedCost B hB).cost (s.m j) (r j) := le_max_right _ _
  exact ⟨fun k hk x l hl => (hd k hk x l hl).trans hPrice, hx.trans hPrice⟩

end QG.Scalar.Integration
