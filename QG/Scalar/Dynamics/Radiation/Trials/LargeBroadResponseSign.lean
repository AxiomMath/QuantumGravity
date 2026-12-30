import QG.Scalar.Dynamics.Radiation.Trials.BroadResponseRay
import QG.Scalar.Dynamics.Radiation.Shares.BroadShareStage
import QG.Scalar.Laboratory.Newton.Flow.NewtonFirstLimit

/-! Positive-scale response limits transfer to signed inputs. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open private weakNorm weakHilbert weakNorm_nonneg from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false

private theorem broad_response_jet_neg (c : Constants) (u : ↥freeSpace) :
    broadResponseJet c (-u) = broadResponseJet c u := by
  simp only [broadResponseJet, ← neg_one_smul ℝ u, ContinuousMultilinearMap.map_smul_univ,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

theorem broad_response_sign {c : Constants} {W : Canonical.RadialDelay.Windows} {δ a : ℝ}
    {L b : ℕ → ℝ} {p G : ℕ → ↥freeSpace} {u : ↥freeSpace}
    (hb : ∀ᶠ n in atTop, b n ≠ 0) (hu : 0 < weakNorm u)
    (hp : Tendsto (fun n => (b n)⁻¹ • p n) atTop (𝓝 u))
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ q : ↥freeSpace, 0 < weakNorm q →
      Tendsto (fun n => |b (φ n)|⁻¹ • p (φ n)) atTop (𝓝 q) →
      Tendsto (fun n => weakNorm (((|b (φ n)|)^2)⁻¹ • G (φ n) -
        (1 - broadShare W δ a (L (φ n)) |b (φ n)|) • broadResponseJet c q)) atTop (𝓝 0)) :
    Tendsto (fun n => weakNorm (((b n)^2)⁻¹ • G n -
      (1 - broadShare W δ a (L n) (b n)) • broadResponseJet c u)) atTop (𝓝 0) := by
  let residual (n : ℕ) := weakNorm (((b n)^2)⁻¹ • G n -
    (1 - broadShare W δ a (L n) (b n)) • broadResponseJet c u)
  have hTransfer {φ : ℕ → ℕ} {q : ↥freeSpace} (hφ : StrictMono φ) (hq : 0 < weakNorm q)
      (hJet : broadResponseJet c q = broadResponseJet c u)
      (hAbs : Tendsto (fun n => |b (φ n)|⁻¹ • p (φ n)) atTop (𝓝 q)) :
      Tendsto (fun n => residual (φ n)) atTop (𝓝 0) := by
    simpa only [residual, broadShare, sq_abs, hJet] using h φ hφ q hq hAbs
  change Tendsto residual atTop (𝓝 0)
  refine tendsto_order.2 ⟨fun r hr => Eventually.of_forall fun _ => hr.trans_le (weakNorm_nonneg _), ?_⟩
  intro ε hε
  by_contra hFail
  obtain ⟨φ, hφ, hBad⟩ := extraction_of_frequently_atTop (not_eventually.mp hFail)
  by_cases hPos : ∀ᶠ n in atTop, 0 < b (φ n)
  · have hAbs : Tendsto (fun n => |b (φ n)|⁻¹ • p (φ n)) atTop (𝓝 u) := by
      apply (hp.comp hφ.tendsto_atTop).congr'
      filter_upwards [hPos] with n hn
      simp only [Function.comp_apply, abs_of_pos hn]
    obtain ⟨n, hn⟩ := ((hTransfer hφ hu rfl hAbs).eventually_lt_const hε).exists
    exact hBad n hn
  · have hNegative : ∃ᶠ n in atTop, b (φ n) < 0 := by
      exact ((not_eventually.mp hPos).and_eventually (hφ.tendsto_atTop.eventually hb)).mono
        fun _ hn => lt_of_le_of_ne (le_of_not_gt hn.1) hn.2
    obtain ⟨ψ, hψ, hNeg⟩ := extraction_of_frequently_atTop hNegative
    let χ := φ ∘ ψ
    have hχ : StrictMono χ := hφ.comp hψ
    have hAbs : Tendsto (fun n => |b (χ n)|⁻¹ • p (χ n)) atTop (𝓝 (-u)) := by
      apply (hp.comp hχ.tendsto_atTop).neg.congr'
      exact Eventually.of_forall fun n => by
        have hn : b (χ n) < 0 := hNeg n
        simp only [Function.comp_apply, abs_of_neg hn, inv_neg]
        exact (neg_smul ((b (χ n))⁻¹) (p (χ n))).symm
    have huNeg : 0 < weakNorm (-u) := by
      simpa only [weakNorm, map_neg, norm_neg] using hu
    obtain ⟨n, hn⟩ :=
      ((hTransfer hχ huNeg (broad_response_jet_neg c u) hAbs).eventually_lt_const hε).exists
    exact hBad (ψ n) hn

end QG.Scalar.Dynamics.Radiation
