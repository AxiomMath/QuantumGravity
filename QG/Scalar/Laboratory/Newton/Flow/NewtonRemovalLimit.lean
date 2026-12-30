import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonFirstLimit
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelLinear

/-! Both physical Gram corrections disappear at the level of the
gradient. The measured frequency weight need only obey its reserve cap. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

theorem newton_removal_limit (c : Constants) {q : ℝ} (hq : 1 ≤ q)
    (j : ℕ → ℕ) (hj : ∀ n, 3 ≤ j n) (ℓ : ℕ → ℝ) (hℓ : ∀ n, 1 ≤ ℓ n)
    {w : ℕ → Space3 → ℝ} {M b : ℕ → ℝ} (hw : ∀ n, Measurable (w n))
    (hwC : ∀ n k, |w n k| ≤ M n)
    (hWeight : Tendsto (fun n => |b n| * M n) atTop (𝓝 0))
    {u : ℕ → E} {x : E} (hx : ‖x‖ < 1/12) (hu : Tendsto u atTop (𝓝 x)) :
    let L n := newtonEdgeOperators c trialProfiles (j n) (hj n) hq (ℓ n)
      (zero_lt_one.trans_le (hℓ n))
    NewtonFirstLimit u (fun n z => b n * newtonCenterGram (L n) (hw n) (hwC n) z) 0 0 := by
  intro L
  obtain ⟨K,_,high⟩ := newton_edge_gram_jets
  obtain ⟨D,_,jets⟩ := high 0
  have hPrice : Tendsto (fun n => |b n| * (D * M n)) atTop (𝓝 0) := by
    simpa only [mul_left_comm D, mul_zero] using hWeight.const_mul D
  refine NewtonFirstLimit.zero hPrice hPrice ?_
  filter_upwards [hu.norm.eventually_lt_const hx] with n hn
  exact ⟨_, (jets c trialProfiles _ (hj n) hq _ (zero_lt_one.trans_le (hℓ n)) (hℓ n)
    (hw n) (hwC n) le_rfl (u n) hn.le).2.const_mul (b n)⟩

end QG.Scalar.Laboratory
