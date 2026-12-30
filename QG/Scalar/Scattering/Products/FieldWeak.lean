import QG.Scalar.Scattering.Products.FieldColumns
import QG.Scalar.Scattering.Products.FieldPairing
import QG.Scalar.Scattering.Products.OrderedUniform

/-! The one-date weak field limit on compact ordered packets. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x} {w : Field x}
    {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}

/-- The annular marked limits and complete free waves give the one-date field comparison
uniformly over every compact set of ordered packets. -/
theorem OrderedColumns.field_weak {M : Ends z} (hm : OrderedColumns S T M)
    (hw : CompleteWaves p f)
    (h : ∀ n (j : Fin n → MarkKind) (out : Bool) (g : Fin n → Amp),
      (∀ a, Annular (g a)) → ∀ v : x.H.E,
        Tendsto (fun t => ⟪v, fieldError M (some j) out t (invariant c (productLabel g))⟫_ℂ)
          (times out) (𝓝 0)) :
    ∀ n (j : EndKind n) U, PacketCompact c U → ∀ out v (ε : ℝ), 0 < ε →
      ∀ᶠ t in times out, ∀ u ∈ U,
        ‖⟪v, x.wait (-t) (M.column j t u) - waveMap x out (p.inject n u)⟫_ℂ‖ < ε := by
  intro n j U hU out v ε hε
  have : (times out).IsCountablyGenerated := by
    cases out <;> simp [times] <;> infer_instance
  let F (t : ℝ) (_ : Unit) (u : Sector n) : ℂ := ⟪x.energyMap v, fieldError M j out t u⟫_ℂ
  have hLinear : ∀ᶠ t in times out, ∀ s ∈ (Set.univ : Set Unit),
      ∀ u u', Ordered (cartesian c u) → Ordered (cartesian c u') → ∀ a : ℂ,
        F t s (a • u + u') = (RingHom.id ℂ) a • F t s u + F t s u' :=
    Eventually.of_forall fun t _ _ u u' hu hu' a => by
      simp only [F, fieldError_linear M j out t hu hu' a, inner_add_right, inner_smul_right,
        RingHom.id_apply, smul_eq_mul]
  have hBound : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in times out, ∀ s ∈ (Set.univ : Set Unit),
      ∀ u, Ordered (cartesian c u) → ‖F t s u‖ ≤ K * normSector (cartesian c u) := by
    obtain ⟨B, hB, hError⟩ := hm.fieldError_bound j
    let K := (‖x.energyMap v‖ + 1) * B
    refine ⟨K, mul_pos (by positivity) hB, Eventually.of_forall fun t s _ u hu => ?_⟩
    calc
      ‖F t s u‖ ≤ ‖x.energyMap v‖ * ‖fieldError M j out t u‖ := norm_inner_le_norm _ _
      _ ≤ (‖x.energyMap v‖ + 1) * (B * normSector (cartesian c u)) :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one) (hError out t u hu) (norm_nonneg _)
          (by positivity)
      _ = K * normSector (cartesian c u) := (mul_assoc _ _ _).symm
  have hPoint (g : Fin n → Amp) (hg : ∀ i, Annular (g i)) :
      Tendsto (fun t => F t () (invariant c (productLabel g))) (times out) (𝓝 0) := by
    cases j with
    | none =>
      have hContinuous : Continuous (fun y : x.H.E => ⟪x.energyMap v, y⟫_ℂ) :=
        continuous_const.inner continuous_id
      simpa only [F, Function.comp_def, inner_zero_right] using
        (hContinuous.tendsto 0).comp (fieldError_none M hw out (invariant c (productLabel g)))
    | some j => exact h n j out g hg (x.energyMap v)
  have hAnnular (g : Fin n → Amp) (hg : ∀ i, Annular (g i)) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ t in times out, ∀ s ∈ (Set.univ : Set Unit),
        ‖F t s (invariant c (productLabel g))‖ < δ := by
    have hNorm : Tendsto (fun t => ‖F t () (invariant c (productLabel g))‖) (times out) (𝓝 0) := by
      simpa only [norm_zero] using (hPoint g hg).norm
    exact (hNorm.eventually_lt_const hδ).mono fun t ht _ _ => ht
  have hUniform := ordered_uniform (times out) Set.univ F (RingHom.id ℂ)
    hLinear hBound hAnnular hU ε hε
  filter_upwards [hUniform] with t ht u hu
  have hPair :
      ⟪v, x.wait (-t) (M.column j t u) - waveMap x out (p.inject n u)⟫_ℂ = F t () u :=
    field_single_pairing x t (M.column j t u) v (fieldReference p out u)
  rw [hPair]
  exact ht () (Set.mem_univ _) u hu

end QG.Scalar.Scattering
