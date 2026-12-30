import QG.Scalar.Fields.Probes.Moments.MeanResponse
import QG.Canonical.Evolution
import QG.Recognition.Amplification

/-! Strong-star endpoint convergence implies all idle and fixed-density
statements. The equal split above the endpoint covers the moving densities. -/

noncomputable section
open Filter
open scoped Topology ENNReal
namespace QG.Scalar.Fields
open ScalarModel Recognition

variable {H : Hilbert} {c : Constants} {x : Realized c}

theorem amplified_of_strongStar {B : ℕ → Op H} (h : StrongStar atTop B) :
    AmplifiedStrong B := by
  obtain ⟨C,hC⟩ := banach_steinhaus (g := B) fun v => by
    obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ (h v).1).exists_norm_le
    exact ⟨C, fun n => hC _ (Set.mem_range_self n)⟩
  refine ⟨h, fun R _ v => ?_⟩
  have hs := (idleSquare v).summable
  have hl := seriesStrong (H := H) (x := fun i => v i) hs hC (fun z => (h z).1)
  have hr := seriesStrong (H := H) (x := fun i => v i) hs (U := fun n => (B n).adjoint)
    (M := C) (fun n => by simpa using hC n) (fun z => (h z).2)
  have ht := (ENNReal.continuous_ofReal.tendsto _).comp (hl.add hr)
  rw [zero_add, ENNReal.ofReal_zero] at ht
  refine ht.congr fun n => ?_
  have hi (T : Op H) : Summable (fun i => ‖T (v i)‖ ^ 2) :=
    (idleSquare (amplify R T v)).summable
  simp only [Function.comp_apply]
  rw [← (hi (B n)).tsum_add (hi (B n).adjoint)]
  exact ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    ((hi (B n)).add (hi (B n).adjoint))

/-- Only the unamplified form estimates are required from the dynamics.
The slope is the same for every sequence, power and split. -/
theorem response_of_forms (w : Field x) (e : Canonical.Background x)
    (h : ∀ s, FixedList s → ContDiffAt ℝ 2 (Canonical.classicalResponse e s) 0 ∧
      ∃ D, (∀ L : ℝ, 1 ≤ L → SlopeAt w s L (D L)) ∧
      ∀ L b, SmallSignal L b → ∀ p : ℝ, 46/15 ≤ p → ∀ u ∈ Set.Icc (0 : ℝ) p,
        ∃ B, (∀ᶠ n in atTop, FormExtension (x := x)
          (Canonical.residual w e s D (L n) (b n)) p u (B n)) ∧
          (p = 46/15 → StrongStar atTop B) ∧ (46/15 < p → Tendsto B atTop (𝓝 0))) :
    Canonical.Response w e := by
  intro s hs
  obtain ⟨hc,D,hd,hb⟩ := h s hs
  refine ⟨hc,D,hd,fun L b hL => ?_⟩
  specialize hb L b hL
  refine ⟨?_,?_,?_⟩
  · intro p hp u hu
    obtain ⟨B,hB,he,hn⟩ := hb p hp u hu
    exact ⟨B,hB,fun heq => amplified_of_strongStar (he heq),hn⟩
  · intro ρ hρ
    obtain ⟨B,hB,he,_⟩ := hb _ le_rfl ((46 / 15) / 2) (by constructor <;> norm_num)
    exact responseMean_fixed hB (amplified_of_strongStar (he rfl)) ρ hρ
  · rintro ρ ⟨p,hp,hm⟩
    obtain ⟨B,hB,_,hn⟩ := hb p hp.le (p / 2) (by constructor <;> linarith)
    exact responseMean_moving hp hB (hn hp) ρ hm

end QG.Scalar.Fields
