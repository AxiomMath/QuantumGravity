import QG.Scalar.Fields.Occupation.LocalizerSum
import QG.Scalar.Scattering.Transport.FieldFamilies
import QG.Scalar.Scattering.Clustering.FieldSplitEnvelope
import QG.Scalar.Scattering.Transport.FieldRadialOutput
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! Spatial envelopes and inverse free flight of physical reserve lanes. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay

variable {c : Constants} {x : Realized c} {u : ℝ → x.H.E}

/-- A finite field family has one finite spatial envelope at all dates. -/
theorem fieldFamilies_envelope (hu : u ∈ fieldFamilies x) : FieldSpatialEnvelope x u := by
  obtain ⟨⟨N, hN⟩, hphase⟩ := fieldFamilies_wave hu
  refine fieldSpatialEnvelope_signed x u N hN fun k => ?_
  obtain ⟨f, hf, _, hw⟩ := hphase k
  exact ⟨f, hf, hw⟩

private theorem fieldReserveOutput_of_count {M : UpperMesh} {ϑ : Cutoff} {j k : ℕ}
    (hk : 2 ≤ k) {p : Profile c M ϑ j} {shapes : Space3 → Set (Shell k)}
    (L : Lane x p shapes) (T : Op x.H) (hT : ‖T‖ ≤ 1)
    (hS : ∀ B : Set Space3, MeasurableSet B → Commute T (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hL : ∀ v, T v ∈ L.range) (hu : u ∈ fieldFamilies x) :
    RadialOutput x ϑ (fun t => x.F.free (-t) (T (u t))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  let e := embeddingReal Space3
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal Space3
  let q : Four → ℝ := e ∘ Prod.snd
  have hq : Measurable q := he.measurable.comp measurable_snd
  have hComm (g : Space3 → ℂ) (hg : IsBoundedBorel g) :
      Commute T (x.F.charge.bounded (fun P => g P.2)) := by
    let G := Function.extend e g (fun _ => (0 : ℂ))
    obtain ⟨C, hC⟩ := hg.2
    have hC₀ : 0 ≤ C := (norm_nonneg (g 0)).trans (hC 0)
    have hG : IsBoundedBorel G := by
      refine ⟨he.measurable_extend hg.1 measurable_const, C, fun r => ?_⟩
      by_cases hr : ∃ P, e P = r
      · obtain ⟨P, rfl⟩ := hr
        simpa only [G, he.injective.extend_apply] using hC P
      · simpa only [G, Function.extend_apply' _ _ _ hr, norm_zero] using hC₀
    have hEq : G ∘ q = fun P => g P.2 := by
      funext P
      change Function.extend e g (fun _ => (0 : ℂ)) (e P.2) = g P.2
      exact he.injective.extend_apply g (fun _ => 0) P.2
    rw [← hEq, ← marginalBounded x.F.charge hq hG]
    exact Fields.bounded_commutes_of_events (marginal x.F.charge hq).spectral T
      (fun B hB => hS (e ⁻¹' B) (he.measurable hB)) hG
  exact ⟨M, j, n, p, shapes, fun t => T (u t), (fieldFamilies_envelope hu).map T hT hComm,
    fun t => (L.exactRange _).mp (hL (u t)), fun _ => rfl⟩

/-- A spatially commuting contraction into a fixed reserve lane produces a
radial output after inverse free flight. -/
theorem fieldReserveOutput {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}
    {p : Profile c M ϑ j} {shapes : Space3 → Set (Shell (2+n))}
    (L : Lane x p shapes) (T : Op x.H) (hT : ‖T‖ ≤ 1)
    (hS : ∀ B : Set Space3, MeasurableSet B → Commute T (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hL : ∀ v, T v ∈ L.range) (hu : u ∈ fieldFamilies x) :
    RadialOutput x ϑ (fun t => x.F.free (-t) (T (u t))) :=
  fieldReserveOutput_of_count (Nat.le_add_right 2 n) L T hT hS hL hu

theorem fieldReserveOutput_four {M : UpperMesh} {ϑ : Cutoff} (V : Data x M ϑ)
    (j : ℕ) (hj : V.blocks.active j) (T : Op x.H) (hT : ‖T‖ ≤ 1)
    (hS : ∀ B : Set Space3, MeasurableSet B → Commute T (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hL : ∀ v, T v ∈ V.fourSpace j) (hu : u ∈ fieldFamilies x) :
    RadialOutput x ϑ (fun t => x.F.free (-t) (T (u t))) :=
  fieldReserveOutput (n := 2) (V.four j hj).lane T hT hS
    (fun v => by simpa only [Data.fourSpace, dite_eq_left hj] using hL v) hu

theorem fieldReserveOutput_large {M : UpperMesh} {ϑ : Cutoff} (V : Data x M ϑ)
    (j m : ℕ) (hj : V.blocks.active j) (hm : (V.blocks.d j)^8 < (m : ℝ))
    (T : Op x.H) (hT : ‖T‖ ≤ 1)
    (hS : ∀ B : Set Space3, MeasurableSet B → Commute T (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hL : ∀ v, T v ∈ V.largeSpace j m) (hu : u ∈ fieldFamilies x) :
    RadialOutput x ϑ (fun t => x.F.free (-t) (T (u t))) := by
  have hk : 2 ≤ m + 4 := by omega
  exact fieldReserveOutput_of_count hk (V.large j m hj hm).lane T hT hS
    (fun v => by simpa only [Data.largeSpace, dite_eq_left (And.intro hj hm)] using hL v) hu

end QG.Scalar.Scattering
