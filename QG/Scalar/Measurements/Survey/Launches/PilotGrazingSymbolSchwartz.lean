import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSymbolDerivative
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSymbolBound
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRemainder
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSymbolStep
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSymbolUniform

/-! Uniform Schwartz estimates for the demodulated left action. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory
open scoped ContDiff InnerProductSpace SchwartzMap
open private grazingRemainder_slice from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRemainder

set_option autoImplicit false
set_option maxHeartbeats 1200000

private abbrev Phase := Space3 × Space3

private def grazingSymbolAction (g : 𝓢(Space3, ℂ)) (D : Phase → ℂ) (x : Space3) : ℂ :=
  faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ (fun z : Space3 => D (x,z))
    (faceFlatComplexFourier g)) (-x)

private theorem grazingSymbol_temperate (d : ℕ) (m : ℕ → ℕ) (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n) {D : Phase → ℂ} (hD : ContDiff ℝ ∞ D)
    (hBound : ∀ n p, ‖iteratedFDeriv ℝ n D p‖ ≤
      (1+‖p.1‖)^d * T n * (1+‖p.2‖)^(m n)) : D.HasTemperateGrowth := by
  refine ⟨hD, fun n => ⟨d + m n, T n, fun p => (hBound n p).trans ?_⟩⟩
  have h₁ : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h₂ : ‖p.2‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  calc
    _ ≤ (1+‖p‖)^d * T n * (1+‖p‖)^(m n) := by
      have hTn := hT n
      gcongr
    _ = _ := by rw [pow_add]; ring

private theorem grazingSymbol_weighted_deriv (d : ℕ)
    (S : ℕ × ℕ → ℝ) (hS : ∀ i, 0 ≤ S i) (j n : ℕ)
    (m : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) :
    ∃ B ≥ (0 : ℝ), ∀ (D : Phase → ℂ), ContDiff ℝ ∞ D →
    (∀ r p, ‖iteratedFDeriv ℝ r D p‖ ≤ (1+‖p.1‖)^d * T r * (1+‖p.2‖)^(m r)) →
    ∀ (g : 𝓢(Space3, ℂ)), (∀ i, schwartzSeminormFamily ℝ Space3 ℂ i g ≤ S i) →
    ContDiff ℝ n (grazingSymbolAction g D) ∧
    ∀ x, (1+‖x‖)^j * ‖iteratedFDeriv ℝ n (grazingSymbolAction g D) x‖ ≤ B := by
  induction n generalizing m T with
  | zero =>
    obtain ⟨B, hB, hFourier⟩ := pilotGrazingSymbol_bound S hS m T hT (j+d)
    refine ⟨B, hB, ?_⟩
    intro D hD hBound g hg
    have hDiff : Differentiable ℝ (grazingSymbolAction g D) :=
      (pilotGrazingSymbolDerivative g D (grazingSymbol_temperate d m T hT hD hBound)).1
    refine ⟨contDiff_zero.mpr hDiff.continuous, fun x => ?_⟩
    let δ := (1+‖x‖)^d
    let R : Space3 → ℂ := fun z => D (x,z)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hSlice (r : ℕ) (z : Space3) :
        ‖iteratedFDeriv ℝ r R z‖ ≤ δ * T r * (1+‖z‖)^(m r) :=
      (grazingRemainder_slice hD r x z).trans (hBound r (x,z))
    have hR : R.HasTemperateGrowth :=
      ⟨hD.comp (contDiff_const.prodMk contDiff_id), fun r => ⟨m r, δ * T r, hSlice r⟩⟩
    rw [norm_iteratedFDeriv_zero]
    apply (mul_le_mul_iff_of_pos_right hδ).mp
    calc
      _ = (1+‖x‖)^(j+d) * ‖grazingSymbolAction g D x‖ := by dsimp [δ]; rw [pow_add]; ring
      _ ≤ B * δ := hFourier g hg hδ.le R hR hSlice x
  | succ n ih =>
    obtain ⟨m', T', hT', hStep⟩ := pilotGrazingSymbolStep d m T hT
    obtain ⟨B, hB, hInd⟩ := ih m' T' hT'
    let e : OrthonormalBasis (Fin 3) ℝ Space3 := EuclideanSpace.basisFun (Fin 3) ℝ
    let L (i : Fin 3) : ℂ →L[ℝ] Space3 →L[ℝ] ℂ :=
      ContinuousLinearMap.smulRightL ℝ Space3 ℂ (innerSL ℝ (e i))
    refine ⟨(∑ i, ‖L i‖) * B, mul_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (L i)) hB, ?_⟩
    intro D hD hBound g hg
    obtain ⟨hDiff, hFDeriv⟩ := pilotGrazingSymbolDerivative g D
      (grazingSymbol_temperate d m T hT hD hBound)
    let D' (i : Fin 3) : Phase → ℂ := fun p =>
      fderiv ℝ D p (e i,0) + Complex.I * (⟪e i,p.2⟫_ℝ:ℂ) * D p
    let a (i : Fin 3) := grazingSymbolAction g (D' i)
    have hA (i : Fin 3) : ContDiff ℝ n (a i) ∧
        ∀ x, (1+‖x‖)^j * ‖iteratedFDeriv ℝ n (a i) x‖ ≤ B := by
      obtain ⟨hSmooth, hJets⟩ := hStep D hD hBound (e i) (le_of_eq (e.norm_eq_one i))
      exact hInd (D' i) hSmooth hJets g hg
    have hExpand : fderiv ℝ (grazingSymbolAction g D) = fun x => ∑ i, (L i ∘ a i) x := by
      funext x
      ext v
      change fderiv ℝ (grazingSymbolAction g D) x v = (∑ i, L i (a i x)) v
      rw [← e.sum_repr' v, map_sum]
      simp only [sum_apply, map_smul, L,
        ContinuousLinearMap.smulRightL_apply_apply, e.sum_repr']
      exact Finset.sum_congr rfl (fun i _ => congrArg (fun z : ℂ => ⟪e i,v⟫_ℝ • z) (hFDeriv x (e i)))
    have hTerm (i : Fin 3) : ContDiff ℝ n (L i ∘ a i) := (L i).contDiff.comp (hA i).1
    refine ⟨?_, fun x => ?_⟩
    · rw [Nat.cast_succ]
      refine contDiff_succ_iff_fderiv.mpr ⟨hDiff, by simp, ?_⟩
      rw [hExpand]
      exact ContDiff.sum (fun i _ => hTerm i)
    · rw [← norm_iteratedFDeriv_fderiv, hExpand,
        iteratedFDeriv_fun_sum_apply (fun i _ => (hTerm i).contDiffAt)]
      calc
        _ ≤ (1+‖x‖)^j * ∑ i, ‖iteratedFDeriv ℝ n (L i ∘ a i) x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = ∑ i, (1+‖x‖)^j * ‖iteratedFDeriv ℝ n (L i ∘ a i) x‖ := Finset.mul_sum ..
        _ ≤ ∑ i, ‖L i‖ * B := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc
            _ ≤ (1+‖x‖)^j * (‖L i‖ * ‖iteratedFDeriv ℝ n (a i) x‖) :=
              mul_le_mul_of_nonneg_left
                ((L i).norm_iteratedFDeriv_comp_left (hA i).1.contDiffAt le_rfl) (by positivity)
            _ = ‖L i‖ * ((1+‖x‖)^j * ‖iteratedFDeriv ℝ n (a i) x‖) := mul_left_comm ..
            _ ≤ _ := mul_le_mul_of_nonneg_left ((hA i).2 x) (norm_nonneg (L i))
        _ = _ := (Finset.sum_mul ..).symm

/-- The scaled order-zero left action maps bounded Schwartz packets to a uniformly
bounded family in Schwartz space. -/
theorem pilotGrazingSymbolSchwartz (k : ℕ) {c : ℝ} (hc : 0 < c)
    (m : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    (S : ℕ × ℕ → ℝ) (hS : ∀ i, 0 ≤ S i) :
    ∃ U : ℕ × ℕ → ℝ, (∀ i, 0 ≤ U i) ∧
    ∀ {l : ℝ}, 1 ≤ l → ∀ (R : Space3 × Space3 → ℂ),
    PilotGrazingSymbolBounds l c k 0 m T R →
    ∀ (g : 𝓢(Space3, ℂ)), (∀ i, schwartzSeminormFamily ℝ Space3 ℂ i g ≤ S i) →
    ∃ f : 𝓢(Space3, ℂ), (∀ i, schwartzSeminormFamily ℝ Space3 ℂ i f ≤ U i) ∧
    ∀ X : Space3, f X = faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ
      (fun z : Space3 => pilotGrazingScaledSymbol l 0 R (X,z))
      (faceFlatComplexFourier g)) (-X) := by
  obtain ⟨m', T', hT', hUniform⟩ := pilotGrazingSymbolUniform k hc m T hT
  choose B hB hControl using fun i : ℕ × ℕ =>
    grazingSymbol_weighted_deriv (k+1) S hS i.1 i.2 m' T' hT'
  refine ⟨B, hB, ?_⟩
  intro l hl R hR g hg
  let D := pilotGrazingScaledSymbol l 0 R
  obtain ⟨hD, hJets⟩ := hUniform hl R hR
  have hSmooth : ContDiff ℝ ∞ (grazingSymbolAction g D) :=
    contDiff_infty.mpr (fun n => (hControl (0,n) D hD hJets g hg).1)
  have hDecay (j n : ℕ) (x : Space3) :
      ‖x‖^j * ‖iteratedFDeriv ℝ n (grazingSymbolAction g D) x‖ ≤ B (j,n) := by
    have hWeight : ‖x‖^j ≤ (1+‖x‖)^j :=
      pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) j
    exact (mul_le_mul_of_nonneg_right hWeight (norm_nonneg _)).trans
      ((hControl (j,n) D hD hJets g hg).2 x)
  let f : 𝓢(Space3, ℂ) := ⟨grazingSymbolAction g D, hSmooth, fun j n => ⟨B (j,n), hDecay j n⟩⟩
  refine ⟨f, ?_, fun X => rfl⟩
  rintro ⟨j,n⟩
  exact SchwartzMap.seminorm_le_bound ℝ j n f (hB (j,n)) (hDecay j n)

end QG.Scalar.Measurements.Stations
