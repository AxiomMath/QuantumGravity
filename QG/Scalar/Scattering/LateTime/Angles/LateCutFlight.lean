import QG.Scalar.Scattering.LateTime.Angles.LateCutProfile
import QG.Scalar.Scattering.Products.FieldGroupFlight

/-! Exact grouped phase on the regular one- and two-leg representatives
of a marked physical cut. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {T : Op x.H}

private theorem lateCutFlight_phase {m : ℕ} (c : Constants) (t : ℝ) (k : Shell m) :
    forward c.hbar t ‖(freeTotal c.hbar k).2‖ =
      lateGroupPhase (fun _ => (0 : Fin 1)) t k := by
  rw [freeTotal_space,← Finset.smul_sum,norm_smul, Real.norm_of_nonneg c.quantum.le,
    forward,lateGroupPhase,Fin.sum_univ_one,cis]
  simp only [lateGrouped,ite_true]
  rw [show t * (c.hbar * ‖∑ i, k i‖) / c.hbar = t * ‖∑ i, k i‖ by
    field_simp [c.quantum.ne'],neg_mul t,Complex.ofReal_neg,neg_mul,mul_neg]

/-- The coefficient, regularity and support are simultaneous over all
dates, before the chronological rotation. -/
theorem late_cut_flight (p : Packets x) (hT : OrderedVertex S (lateShear c) T)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) :
    ∃ C ≥ (0 : ℝ), ∀ {δ b D : ℝ}, δ ∈ Ioc (0 : ℝ) 1 →
      b ∈ Ioc (0 : ℝ) 1 → 0 ≤ D → ∀ (j : MarkKind) {g : Amp},
      LateLeg g δ D → (∀ k, g k ≠ 0 → ‖k‖ ∈ Icc δ (b^2/32)) →
      ∀ m, ∃ u : Sector m, LateTreeProfile u (δ^2/32) (C*D/δ^15) ∧
        LateGroupBand (fun _ => (0 : Fin 1)) u δ (b^2/32) ∧
        ∀ t, S.wave m (fieldFlight x t (cutMark (lateShear c) S B j g)) =ᵐ[volume]
          lateGroupMode (fun _ => (0 : Fin 1)) u t := by
  obtain ⟨C,hC,h⟩ := late_cut_profile p hT B hF
  refine ⟨C,hC,?_⟩
  intro δ b D hδ hb hD j g hg hs m
  obtain ⟨u,hu,hp,hb'⟩ := h hδ hb hD j hg hs m
  refine ⟨u,hp,hb',fun t => ?_⟩
  let v := cutMark (lateShear c) S B j g
  have hw := fieldFlight_wave x m v t
  rw [hF] at hw
  filter_upwards [hw,hu] with k hk h₁
  change S.wave m (fieldFlight x t v) k =
    forward c.hbar t ‖(freeTotal c.hbar k).2‖ • S.wave m v k at hk
  change S.wave m v k = u k at h₁
  rw [hk,h₁,lateCutFlight_phase]
  rfl

end QG.Scalar.Scattering
