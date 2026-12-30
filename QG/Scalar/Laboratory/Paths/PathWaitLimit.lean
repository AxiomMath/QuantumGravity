import QG.Scalar.Laboratory.Paths.PathExport
import QG.Scalar.Laboratory.Paths.PathPreparation
import QG.Scalar.Laboratory.Paths.PathResidual

/-! Uniform signed-wait comparison on the selected stored family. -/

noncomputable section

open Filter
open scoped Classical Topology

namespace QG.Scalar.Laboratory.PathWaitLimit
open ScalarModel ScalarModel.Paths QG.Recognition QG.Witness
open PathTrials

variable {c : Constants} {x : Realized c} {l : Paths.Layout} {r : ℝ}

/-- Exact unwaited export and preparation continuity reduce the complete
signed-wait convergence to one centered graph bound on the original
field marginal at each scale. The tail is uniform over the bounded wait
interval, all four paths and the full retained output. -/
theorem eventually_comparison_on_waits (w : Field x) (R : Paths.Reset l r c)
    (family : ∀ d > (8 : ℝ), Canonical.Paths.Stored w R d)
    {L : ℕ → ℝ} {h : ℕ → Path → Test} {b δ : ℕ → ℝ} (he : Paths.ErrorClass L h b)
    (stock : ∀ n, 8 < L n → State x.H)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hGraph : ∀ᶠ n in atTop, 0 ≤ δ n ∧ ∀ p : 8 < L n,
      Reduced (family (L n) p).J.left.pull (family (L n) p).blank (stock n p) ∧
      ∀ i, PathResidual.NoiselessGraph w l r (L n) (stock n p) i (δ n)) :
    ∀ T > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ (p : 8 < L n) (τ : ℝ), |τ| ≤ T →
      let s := family (L n) p
      ∃ (Y : Hilbert) (ports : Split Out s.H Y) (actual ideal : Channel Input Y),
        FlightLaw ports actual.pull (h n) (τ / L n + b n) ∧
        TargetLaw ports ideal.pull τ ∧ ErrorLE actual.pull ideal.pull ε := by
  intro T _ ε hε
  let M := ∑ i : Path, |energy x l r i|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hE (i : Path) : |energy x l r i| ≤ M :=
    Finset.single_le_sum (fun j _ => abs_nonneg (energy x l r j)) (Finset.mem_univ i)
  let err (n : ℕ) := ((T + |L n * b n|) * δ n + |L n * b n| * M) / c.hbar
  have ht : Tendsto (fun n => |L n * b n|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero] using continuous_abs.continuousAt.tendsto.comp he.2.1
  have htErr : Tendsto err atTop (𝓝 0) := by
    have hConst : Tendsto (fun _ : ℕ => T) atTop (𝓝 T) := tendsto_const_nhds
    have h := (((hConst.add ht).mul hδ).add (ht.mul_const M)).div_const c.hbar
    simpa only [err, add_zero, mul_zero, zero_mul, zero_div] using h
  have hSmall : 0 < ε/8 := by positivity
  filter_upwards [hGraph, PathPreparation.eventually_preparation_error w R he hSmall,
    PathOrthogonality.eventually_normalized w R he, htErr.eventually_lt_const hSmall] with
      n hGn hPrep hNorm hErr p τ hτ
  obtain ⟨hStock, hG⟩ := hGn.2 p
  let s := family (L n) p
  obtain ⟨Y, ports, actual, ideal, hAct, hIdeal, V, W, hMap, hDist⟩ :=
    PathResidual.comparison_of_graph s hStock (by linarith) (hNorm s _) (PathExport.export_on_loads s p)
      hGn.1 hSmall.le hM hE hG (hPrep s (stock n p) hStock)
  refine ⟨Y, ports, actual, ideal, hAct, hIdeal, V, W, hMap, hDist.trans ?_⟩
  have hWait : |τ + L n * b n| ≤ T + |L n * b n| := (abs_add_le ..).trans (add_le_add hτ le_rfl)
  have hBound := div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right hWait hGn.1) (show |L n * b n| * M ≤ _ from le_rfl))
    c.quantum.le
  change _ ≤ err n at hBound
  linarith

end QG.Scalar.Laboratory.PathWaitLimit
