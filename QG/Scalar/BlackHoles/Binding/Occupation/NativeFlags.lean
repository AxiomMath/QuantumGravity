import QG.Scalar.BlackHoles.Binding.Occupation.NativeSelected
import QG.Canonical.BlackHoles.IncidentCalibration

/-! The native spatial flag laws transported from the original eligible rows. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.BH QG.Canonical
open QG.ScalarModel hiding Index
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.NativeFlags

open IncidentCalibration (AnnularSplit SpatialFlags classified conditionalRecords sampleAt)
open NativeAmbient (Eligible Row encode encode_measurable eligible_of_massRange)
open NativeSelected (law)
open NativeRows (Index multiplier)

private def labels (j : ℕ) (b z : ℝ) : Set Front.Fine :=
  {q | q.1.1 = j ∧ total q.1 = b ∧ q.1.2.2.1 = z ∧ q.1.2.2.2.2.2.2 = q.1.2.2.2.2.2.1}

private theorem labels_measurable (j : ℕ) (b z : ℝ) : MeasurableSet (labels j b z) := by
  refine (measurableSet_eq_fun (by fun_prop) measurable_const).inter ?_
  refine (measurableSet_eq_fun (by unfold BH.total; fun_prop) measurable_const).inter ?_
  exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter
    (measurableSet_eq_fun (by fun_prop) (by fun_prop))

private def decode (q : Front.Fine) : Row :=
  (q.1.2.2.2.1, q.1.2.2.2.2.1, q.1.2.2.2.2.2.1, q.2)

private theorem range_encode (j : ℕ) (b z : ℝ) : Set.range (encode j b z) = labels j b z := by
  ext q
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨hj, hb, hz, hf⟩
    refine ⟨decode q, ?_⟩
    rcases q with ⟨⟨j', b', z', t, X, live, vacant⟩, sample, record⟩
    change j' = j at hj
    change b' = b at hb
    change z' = z at hz
    change vacant = live at hf
    subst j' b' z' vacant
    rfl

/-- The fine-label encoding preserves sigma-finiteness of the original row law. -/
theorem law_sigmaFinite (σ : ℕ → ℝ → ℝ → Measure Row) (j : ℕ) (b z : ℝ)
    (h : SigmaFinite (σ j b z)) : SigmaFinite (law σ j b z) := by
  have hdecode : Measurable decode := by unfold decode; fun_prop
  have he : MeasurableEmbedding (encode j b z) :=
    MeasurableEmbedding.of_measurable_inverse (encode_measurable j b z)
      (range_encode j b z ▸ labels_measurable j b z) hdecode (fun _ => rfl)
  exact he.sigmaFinite_map

private theorem law_labels (σ : ℕ → ℝ → ℝ → Measure Row) (j : ℕ) (b z : ℝ) :
    ∀ᵐ q ∂law σ j b z, q ∈ labels j b z :=
  (ae_map_iff (encode_measurable j b z).aemeasurable (labels_measurable j b z)).2
    (ae_of_all _ fun _ => ⟨rfl, rfl, rfl, rfl⟩)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
    {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {a : QG.Canonical.BH.Inputs B} (A : AnnularSplit a)
    (σ : ℕ → ℝ → ℝ → Measure Row) (S : SpatialInput.Residual x)

/-- The original full-column tests on the keys queried by `SpatialFlags`. -/
def OriginalTests : Prop :=
  ∀ j, B.clock.s.floor ≤ j → ∀ b z, b ∈ Aperture.massRange j →
    (∃ k : ℤ, b = k * weight B.clock.s j ∧ 0 < b) →
    (∃ k : ℕ, z = k * B.clock.s.ζ j ∧ z ≤ 1/8) →
    ∀ v, ⟪x.o, v⟫_ℂ = 0 →
      let ν := (law σ j b z).prod (volume : Measure Space3)
      let y := S.full j b z v
      MemLp y 2 ν ∧
      (∀ᵐ p : Index ∂ν, p.1.1.2.2.2.2.2.1 = false →
        S.split.right.pull (QG.ScalarModel.outer x.o x.o) (y p) = y p) ∧
      ∀ U : Set Space3, MeasurableSet U → ∀ live vacant sample,
        conditionalRecords A v (sampleAt U sample)
          (∫ p in {p : Index | p.2 ∈ U ∧ p.1.1.2.2.2.2.2.1 = live ∧ p.1.2.1 = sample},
            ‖classified a live vacant (y p)‖ ^ 2 ∂ν) live vacant

variable (hσ : ∀ j b z, Eligible B j b z → SFinite (σ j b z))

local notation "μ" => NativePreplacement.measure a.read σ hσ

/-- The rescaled native column satisfies the actual system's spatial flag laws. -/
theorem spatialFlags (hfinite : ∀ j b z, Eligible B j b z → SigmaFinite (law σ j b z))
    (hμ : ∀ R, (a.released.placement R).labelMeasure = μ)
    (hS : a.released.spatial = NativeSelected.spatial a.read σ hσ S)
    (ht : OriginalTests A σ S) : SpatialFlags A := by
  constructor
  intro R j hj b z hb hm hz v hv
  dsimp only
  rw [hμ R, hS]
  have hk : Eligible B j b z := eligible_of_massRange B hb hm hz
  let ρ := law σ j b z
  let _ : SigmaFinite ρ := hfinite j b z hk
  have hdom : ρ ≪ μ := NativePreplacement.row_dominated a.read σ hσ hk
  let y := S.full j b z v
  let y' := (NativeSelected.spatial a.read σ hσ S).full j b z v
  have hy (p : Index) : y' p = (multiplier ρ μ p.1 : ℂ) • y p :=
    NativeSelected.full_of_eligible a.read σ hσ S hk v p
  obtain ⟨hLp, hfallback, hrecords⟩ := ht j hj b z hb hm hz v hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (NativeRows.scaled_memLp x.H hdom hLp).ae_eq (ae_of_all _ fun p => (hy p).symm)
  · have hfst : Measure.QuasiMeasurePreserving (Prod.fst : Index → Front.Fine) (ρ.prod volume) ρ :=
      Measure.quasiMeasurePreserving_fst
    have hs := hfst.ae (law_labels σ j b z)
    filter_upwards [NativeDensity.ae_of_density_ne_zero hdom hs] with p hp hn
    apply hp
    intro hz
    apply hn
    change y' p = 0
    rw [hy]
    simp [multiplier, hz]
  · filter_upwards [NativeDensity.ae_of_density_ne_zero hdom hfallback] with p hp hflag
    change S.split.right.pull (QG.ScalarModel.outer x.o x.o) (y' p) = y' p
    rw [hy, map_smul]
    by_cases hz : (ρ.rnDeriv μ p.1).toReal = 0
    · simp [multiplier, hz]
    · rw [hp hz hflag]
  · intro U hU live vacant sample
    let E : Set Index := {p | p.2 ∈ U ∧ p.1.1.2.2.2.2.2.1 = live ∧ p.1.2.1 = sample}
    have hE : MeasurableSet E := (hU.preimage measurable_snd).inter
      ((measurableSet_eq_fun (by fun_prop) measurable_const).inter
        (measurableSet_eq_fun (by fun_prop) measurable_const))
    let K := classified a live vacant
    have hclass : MemLp (fun p => K (y p)) 2 (ρ.prod volume) := hLp.continuousLinearMap_comp K
    let W := hclass.toLp (fun p => K (y p))
    have hscaled : (fun p => K (y' p)) =ᵐ[(μ).prod volume] NativeDensity.J x.H hdom W := by
      filter_upwards [NativeRows.J_toLp_ae x.H hdom hclass] with p hp
      rw [hy, map_smul, hp]
    have hIntegral : (∫ p in E, ‖K (y' p)‖ ^ 2 ∂(μ).prod volume) =
        ∫ p in E, ‖K (y p)‖ ^ 2 ∂ρ.prod volume := by
      calc
        _ = ∫ p in E, ‖NativeDensity.J x.H hdom W p‖ ^ 2 ∂(μ).prod volume := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_of_ae hscaled] with p hp
          rw [hp]
        _ = ∫ p in E, ‖W p‖ ^ 2 ∂ρ.prod volume := NativeDensity.J_sqIntegral x.H hdom W hE
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_of_ae hclass.coeFn_toLp] with p hp
          rw [hp]
    rw [hIntegral]
    exact hrecords U hU live vacant sample

/-- It suffices for each original eligible row measure to be sigma-finite. -/
theorem spatialFlags_of_sigmaFinite (hfinite : ∀ j b z, Eligible B j b z → SigmaFinite (σ j b z))
    (hμ : ∀ R, (a.released.placement R).labelMeasure = μ)
    (hS : a.released.spatial = NativeSelected.spatial a.read σ hσ S)
    (ht : OriginalTests A σ S) : SpatialFlags A :=
  spatialFlags A σ S hσ (fun j b z hk => law_sigmaFinite σ j b z (hfinite j b z hk)) hμ hS ht

end QG.Scalar.Binding.NativeFlags
