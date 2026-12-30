import QG.Scalar.Scattering.Transport.FieldAzimuthFlow
import QG.Scalar.Scattering.Transport.FieldEllipsoid
import QG.Scalar.Scattering.Transport.FieldOrbit
import QG.Scalar.Scattering.Transport.FieldPairEnergy
import QG.Scalar.Scattering.Clustering.FieldPairSwap

/-! Decay of the actual positive group phase on a conserving pair sphere.
One unused leg in the first group suffices even if the second is a singleton. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel

private theorem fieldAngularPair_good :
    ∃ G : Set (Four × Space3 × Space3), MeasurableSet G ∧
      (∀ P ∈ futureCone, ∀ b : Space3, ∀ᵐ a : Space3 ∂volume, (P,a,b) ∈ G) ∧
      ∀ (P : Four) (a b : Space3), P ∈ futureCone → (P,a,b) ∈ G →
      ∀ (D : ℝ) (f : Angle → ℂ), Integrable f phaseTwo →
        Tendsto (fun t : ℝ => ∫ l, f l * cis (-t * (D +
          (‖boostedRestPair P l 0 + a‖ + ‖boostedRestPair P l 1 + b‖))) ∂phaseTwo)
          (cocompact ℝ) (𝓝 0) := by
  obtain ⟨R,V,hm,hR,ha,h₀,hV,hne,hd⟩ := exists_fieldAzimuthFlow
  obtain ⟨G,hG,hfull,hreg⟩ := fieldEllipsoid_good R V h₀ hV hne hd
  refine ⟨G,hG,hfull,?_⟩
  intro P a b hP hz D f hf
  let e (l : Angle) := D + (‖boostedRestPair P l 0 + a‖ + ‖boostedRestPair P l 1 + b‖)
  have hp : Measurable (boostedRestPair P) := measurable_boostedRestPair.of_uncurry_left
  have he : Measurable e := measurable_const.add
    ((((measurable_pi_apply 0).comp hp).add measurable_const).norm.add
      (((measurable_pi_apply 1).comp hp).add measurable_const).norm)
  simp only [neg_mul]
  refine fieldOrbit_tendsto R hm hR ha e he ?_ f hf
  filter_upwards [hreg P a b hP hz] with l hl
  obtain ⟨d, hd, hder⟩ := hl
  exact ⟨d, hd, hder.const_add D⟩

private theorem fieldAngularPair_time (c : Constants) :
    Tendsto (fun t : ℝ => t / c.hbar) (cocompact ℝ) (cocompact ℝ) := by
  nth_rewrite 2 [← Metric.cobounded_eq_cocompact]
  rw [← comap_norm_atTop, tendsto_comap_iff]
  change Tendsto (fun t : ℝ => ‖t / c.hbar‖) (cocompact ℝ) atTop
  simp only [norm_div, Real.norm_of_nonneg c.quantum.le]
  exact tendsto_norm_cocompact_atTop.atTop_div_const c.quantum

variable {c : Constants} {x : Realized c} {a b n g : ℕ}

local notation "X" => Shell n × (Shell (2+a) × Shell (2+b))

/-- Pull the incoming group phase back to the physical conserving measure. -/
def fieldIncomingPhase (c : Constants) (π : SignedPhasePartition (2+a+n)) (t : ℝ)
    (z : X) : ℂ := signedPhaseFactor c π t (Fin.append (c.hbar⁻¹ • z.2.1) z.1)

theorem fieldIncomingPhase_measurable (c : Constants) (π : SignedPhasePartition (2+a+n)) (t : ℝ) :
    Measurable (fieldIncomingPhase (a := a) (b := b) (n := n) c π t) :=
  (signedPhaseFactor_measurable c π t).comp
    ((fin_append_volume_preserving (V := Space3) (2+a) n).measurable.comp
      (((measurable_const (a := c.hbar⁻¹)).smul (measurable_snd.fst : Measurable
        (fun z : X => z.2.1))).prodMk measurable_fst))

/-- For almost every original point, the same ordering gives decay against
every integrable rest-pair amplitude, at either infinite date. -/
theorem fieldAngularPair (p : Packets x) {π : SignedPhasePartition (2+a+n)}
    (hp : FieldBlocks g π) (B C : Finset (Fin (2+a+n))) (i j : Fin (2+a))
    (hb : (B,false) ∈ π) (hc : (C,false) ∈ π) (hbc : B ≠ C)
    (hi : i.castAdd n ∈ B) (hj : j.castAdd n ∈ C) (hB : 2 ≤ B.card) :
    ∃ σ : Equiv.Perm (Fin (2+a)),
      ∀ᵐ z ∂(volume : Measure (Shell n)).prod (p.measure (2+a) (2+b)),
      ∀ f : Angle → ℂ, Integrable f phaseTwo →
        Tendsto (fun t : ℝ => ∫ l, f l * fieldIncomingPhase c π t
          (clusterReplace σ (z,l)) ∂phaseTwo) (cocompact ℝ) (𝓝 0) := by
  have hE := fieldPairEnergy c hp hb hc hbc _ _ hi hj
  have hdis := (hE 0).1
  obtain ⟨G,hm,hG,hd⟩ := fieldAngularPair_good
  obtain ⟨σ,hσ⟩ := fieldPairSwap_ae (b := b) p i j B C hi hj hdis hB G hm hG
  refine ⟨σ, ?_⟩
  filter_upwards [hσ] with z hz
  let q := Fin.append (z.2.1 ∘ σ) (c.hbar • z.1)
  obtain ⟨D,hD⟩ := (hE q).2
  intro f hf
  refine ((hd _ _ _ hz.1 hz.2.1 D f hf).comp (fieldAngularPair_time c)).congr fun t => ?_
  apply integral_congr_ae
  refine .of_forall fun l => ?_
  let u := Fin.append (replacePair z.2.1 l ∘ σ) (c.hbar • z.1)
  have hu : c.hbar⁻¹ • u = Fin.append (c.hbar⁻¹ • (replacePair z.2.1 l ∘ σ)) z.1 := by
    funext k
    refine Fin.addCases (fun r => ?_) (fun r => ?_) k
    · simp [u]
    · simp [u, inv_smul_smul₀ c.quantum.ne']
  obtain ⟨h₁,h₂,h₃⟩ := hz.2.2 l
  have he := hD u h₃
  rw [hu, show u (i.castAdd n) = _ from h₁, show u (j.castAdd n) = _ from h₂] at he
  simp only [fieldIncomingPhase, clusterReplace, signedPhaseFactor, he]
  rfl

end QG.Scalar.Scattering
