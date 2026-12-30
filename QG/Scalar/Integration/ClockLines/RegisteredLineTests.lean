import QG.Scalar.Integration.ClockLines.RegisteredLineCharacters
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineFibreLimit

/-! Test the travelling spectral projection against one travelling
vector at a time. The shifted product law controls that vector, with
no uniform approximation or common exceptional set in the character. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Witness Recognition
open Canonical.ReleasedColumn (JointIndex)
open Records (swapLegs)
open private boundedAdd boundedSmul from QG.Spectral.Continuous
open private momentumSpectral from QG.Scalar.BlackHoles.Microscopic.Clocks.LateMomentum

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {H : Hilbert} (E : ScalarModel.Spectral H Space3)
    (S : Split H H H) {ν : Measure JointIndex} (A : H.E →L[ℂ] Lp H.E 2 ν)
    (v b : H.E)

private def lineTest (f : Space3 → ℂ) : Prop :=
  ∀ᵐ p ∂ν, ∀ a, ⟪S.pair a b, A (E.bounded f v) p⟫_ℂ =
    ⟪S.pair a b, S.right.pull (E.bounded (f ∘ (p.2.2.2 + ·))) (A v p)⟫_ℂ

private theorem shiftedBB {f : Space3 → ℂ} (hf : IsBoundedBorel f) (P : Space3) :
    IsBoundedBorel (f ∘ (P + ·)) :=
  ⟨hf.1.comp (measurable_const.add measurable_id), hf.2.imp fun _ h z => h (P + z)⟩

private theorem lineTest_zero : lineTest E S A v b 0 := by
  have hz : E.bounded 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    simpa only [zero_smul, zero_apply] using boundedSmul E 0 bbOne u
  unfold lineTest
  rw [hz, zero_apply, map_zero]
  filter_upwards [Lp.coeFn_zero H.E 2 ν] with p hp a
  change ⟪S.pair a b, (0 : Lp H.E 2 ν) p⟫_ℂ = ⟪S.pair a b, S.right.pull (E.bounded 0) (A v p)⟫_ℂ
  rw [hp, hz, map_zero, zero_apply]
  rfl

private theorem lineTest_add {f g : Space3 → ℂ} (hf : IsBoundedBorel f)
    (hg : IsBoundedBorel g) (h : lineTest E S A v b f) (k : lineTest E S A v b g) :
    lineTest E S A v b (f + g) := by
  unfold lineTest
  rw [boundedAdd E hf hg, map_add]
  filter_upwards [Lp.coeFn_add (A (E.bounded f v)) (A (E.bounded g v)), h, k] with p hp h₁ h₂ a
  have he : E.bounded ((f + g) ∘ (p.2.2.2 + ·)) =
      E.bounded (f ∘ (p.2.2.2 + ·)) + E.bounded (g ∘ (p.2.2.2 + ·)) :=
    ContinuousLinearMap.ext fun u => boundedAdd E (shiftedBB hf _) (shiftedBB hg _) u
  rw [hp, Pi.add_apply, inner_add_right, h₁ a, h₂ a, he, map_add, add_apply, inner_add_right]

private theorem lineTest_smul (z : ℂ) {f : Space3 → ℂ} (hf : IsBoundedBorel f)
    (h : lineTest E S A v b f) : lineTest E S A v b (z • f) := by
  unfold lineTest
  rw [boundedSmul E z hf, map_smul]
  filter_upwards [Lp.coeFn_smul z (A (E.bounded f v)), h] with p hp h₁ a
  have he : E.bounded ((z • f) ∘ (p.2.2.2 + ·)) =
      z • E.bounded (f ∘ (p.2.2.2 + ·)) :=
    ContinuousLinearMap.ext fun u => boundedSmul E z (shiftedBB hf _) u
  rw [hp, Pi.smul_apply, inner_smul_right, h₁ a, he, map_smul, smul_apply, inner_smul_right]

private theorem lineTest_eval (ρ : Measure Space3) [IsFiniteMeasure ρ]
    (hle : E.law v ≤ ρ) {u : ℕ → Space3 → ℂ} {f : Space3 → ℂ}
    (hu : ∀ n, IsBoundedBorel (u n)) (hf : IsBoundedBorel f)
    (hl : Tendsto (fun n => sqRep ρ (u n)) atTop (𝓝 (sqRep ρ f))) :
    Tendsto (fun n => A (E.bounded (u n) v)) atTop (𝓝 (A (E.bounded f v))) := by
  have h := sqMulLimit hle hu hf bbOne hl
  simp only [mul_one] at h
  let J := ((fromSpectral E).repr v).iso
  have he {g : Space3 → ℂ} (hg : IsBoundedBorel g) :
      E.bounded g v = J (sqRep (E.law v) g) := boundedEval E hg v
  rw [he hf]
  exact ((A.continuous.comp J.continuous).continuousAt.tendsto.comp h).congr fun n =>
    congrArg A (he (hu n)).symm

private theorem lineTest_limit
    (ν₀ : Measure JointIndex) [IsFiniteMeasure ν₀] (hν : ν ≪ ν₀)
    (ρ : Measure Space3) [IsFiniteMeasure ρ] (hv : E.law v ≤ ρ)
    (hb : (ν₀.prod (E.law b)).map (fun z => z.1.2.2.2 + z.2) ≤ ρ)
    {u : ℕ → Space3 → ℂ} {f : Space3 → ℂ}
    (hu : ∀ n, IsBoundedBorel (u n)) (hf : IsBoundedBorel f)
    (h : ∀ n, lineTest E S A v b (u n))
    (hl : Tendsto (fun n => sqRep ρ (u n)) atTop (𝓝 (sqRep ρ f))) :
    lineTest E S A v b f := by
  obtain ⟨r, hr, hright⟩ := lineFibre_limit E b ν₀ (fun z => z.1.2.2.2 + z.2)
    (by fun_prop) ρ hb hu hf hl
  have hl' := (lineTest_eval E A v ρ hv hu hf hl).comp hr.tendsto_atTop
  obtain ⟨s, hs, hleft⟩ := (tendstoInMeasure_of_tendsto_Lp hl').exists_seq_tendsto_ae
  filter_upwards [hleft, hν.ae_le hright, ae_all_iff.mpr h] with p hp hq hk a
  let q : Space3 → Space3 := (p.2.2.2 + ·)
  have he (g : Space3 → ℂ) (hg : IsBoundedBorel g) :
      ⟪S.pair a b, S.right.pull (E.bounded (g ∘ q)) (A v p)⟫_ℂ =
        ⟪S.pair a (E.bounded (star g ∘ q) b), A v p⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← pullAdjoint S.right.toOperation,
      S.second, boundedAdj E (shiftedBB hg _)]
    rfl
  have hpair := ((pairWith (swapLegs S) a).continuous.continuousAt.tendsto.comp
    (hq.comp hs.tendsto_atTop)).inner (𝕜 := ℂ) (tendsto_const_nhds (x := A v p))
  rw [he f hf]
  refine tendsto_nhds_unique ((tendsto_const_nhds.inner (𝕜 := ℂ) hp).congr ?_) hpair
  intro n
  exact (hk (r (s n)) a).trans (he _ (hu (r (s n))))

end QG.Scalar.Integration.RegisteredClockBlocks
