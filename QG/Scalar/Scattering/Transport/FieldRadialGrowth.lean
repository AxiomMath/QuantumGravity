import QG.Scalar.Scattering.Products.FieldPhase
import QG.Scalar.Scattering.Transport.FieldRadialAnalytic
import QG.Scalar.Scattering.Radial.OccupationLogMassInverse
import QG.Scalar.Scattering.Radial.RadialPrincipalValue

/-! Almost-everywhere growth of the positive field phase on radial fibres. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private fieldRadialCross fieldRadial_continuous_cross fieldRadial_cross_ne
  from QG.Scalar.Scattering.Transport.FieldRadialAnalytic
open private shellAt_radial_explicit from QG.Scalar.Scattering.Radial.RadialChartDerivative

private theorem fieldRadial_sum_ae_off_submodule {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : Submodule ℝ Space3) (hS : S ≠ ⊤) :
    ∀ᵐ k : ι → Space3 ∂volume, (∑ i, k i) ∉ S := by
  classical
  let L : (ι → Space3) →ₗ[ℝ] Space3 := ∑ i, LinearMap.proj i
  have hL (k : ι → Space3) : L k = ∑ i, k i := by
    simp [L, LinearMap.sum_apply]
  have hp : S.comap L ≠ ⊤ := by
    intro h
    apply hS
    apply top_unique
    intro v _
    let j : ι := Classical.choice inferInstance
    have hv : Pi.single j v ∈ S.comap L := h.symm ▸ Submodule.mem_top
    change L (Pi.single j v) ∈ S at hv
    simpa [hL, Finset.sum_pi_single] using hv
  rw [ae_iff]
  simp only [not_not, ← hL]
  exact Measure.addHaar_submodule volume (S.comap L) hp

private theorem fieldRadial_product_cross {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] :
    ∀ᵐ z ∂(volume : Measure (ι → Space3)).prod (volume : Measure (κ → Space3)),
      fieldRadialCross (∑ i, z.1 i) (∑ j, z.2 j) ≠ 0 := by
  classical
  have hι : Measurable (fun k : ι → Space3 => ∑ i, k i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hκ : Measurable (fun k : κ → Space3 => ∑ j, k j) :=
    Finset.measurable_sum _ fun j _ => measurable_pi_apply j
  have hm := fieldRadial_continuous_cross.measurable.comp
    ((hι.comp measurable_fst).prodMk (hκ.comp measurable_snd))
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm measurable_const).compl).mpr
  filter_upwards [fieldRadial_sum_ae_off_submodule (ι := ι) ⊥ bot_ne_top] with k hk
  have hq : (∑ i, k i) ≠ 0 := by simpa using hk
  let S := Submodule.span ℝ ({∑ i, k i} : Set Space3)
  have hS : S ≠ ⊤ := by
    intro he
    have hd : Module.finrank ℝ S = 1 := finrank_span_singleton hq
    rw [he, finrank_top, finrank_euclideanSpace_fin] at hd
    omega
  filter_upwards [fieldRadial_sum_ae_off_submodule (ι := κ) S hS] with l hl
  exact fieldRadial_cross_ne hq hl

private theorem fieldRadial_cartesian_cross {n : ℕ} (B : Finset (Fin n))
    (hb : B.Nonempty) (hc : B ≠ Finset.univ) :
    ∀ᵐ k : Shell n ∂volume, fieldRadialCross (∑ i ∈ B, k i) (∑ i ∈ Bᶜ, k i) ≠ 0 := by
  classical
  have hc' : ∃ j : Fin n, j ∉ B := by
    by_contra! h
    exact hc (Finset.eq_univ_of_forall h)
  let ι := {i : Fin n // i ∈ B}
  let κ := {i : Fin n // i ∉ B}
  let : Fintype ι := Subtype.fintype _
  let : Fintype κ := Subtype.fintype _
  have : Nonempty ι := by
    obtain ⟨i, hi⟩ := hb
    exact ⟨⟨i, hi⟩⟩
  have : Nonempty κ := by
    obtain ⟨j, hj⟩ := hc'
    exact ⟨⟨j, hj⟩⟩
  have h := fieldRadial_product_cross (ι := ι) (κ := κ)
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Space3) (· ∈ B)
  have hsplit := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n => Space3) (· ∈ B)
  filter_upwards [hsplit.quasiMeasurePreserving.ae h] with k hk
  change fieldRadialCross (∑ i, (split k).1 i) (∑ j, (split k).2 j) ≠ 0 at hk
  have hB : (∑ i : ι, (split k).1 i) = ∑ i ∈ B, k i :=
    (Finset.sum_subtype B (fun _ => Iff.rfl) k).symm
  have hC : (∑ j : κ, (split k).2 j) = ∑ j ∈ Bᶜ, k j :=
    (Finset.sum_subtype Bᶜ (fun _ => Finset.mem_compl) k).symm
  rwa [hB, hC] at hk

private theorem fieldRadial_sum_shellAt (ϑ : Cutoff) {n : ℕ}
    (B : Finset (Fin n)) (P : Space3) (q : Shell n) (y : ℝ) :
    (∑ i ∈ B, shellAt q (massAt ϑ y) (momentumAt ϑ P y) i) =
      fieldRadialBlockVector ϑ P (∑ i ∈ B, q i) 0 (∑ i ∈ B, ‖q i‖) y := by
  simp only [shellAt_radial_explicit, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← Finset.sum_smul, ← inner_sum, ← Finset.sum_div, fieldRadialBlockVector, add_zero]

/-- A nonempty proper block has nonzero spatial momentum on almost every rest shape. -/
theorem fieldRestSum_ne (m : ℕ) (B : Finset (Fin (2+m))) (hb : B.Nonempty)
    (hc : B ≠ Finset.univ) :
    ∀ᵐ q ∂occupationRestMeasure m, (∑ i ∈ B, q i) ≠ 0 := by
  classical
  let ϑ := radialCutoff 1 one_pos
  let : IsFiniteMeasure (occupationRestMeasure m) := finite_occupationRestMeasure m
  have hac : occupationPacketMeasure m ≪ (volume : Measure (Shell (2+m))) :=
    withDensity_absolutelyContinuous _ _
  have hcross := ((quasiMeasurePreserving_occupationLogMassShell ϑ m).mono_right hac).ae
    (fieldRadial_cartesian_cross B hb hc)
  -- A vanishing rest sum would make both reconstructed block sums parallel to P.
  have h : ∀ᵐ z ∂occupationLogMassProduct m, (∑ i ∈ B, z.1.2 i) ≠ 0 := by
    filter_upwards [hcross, ae_occupationLogMassProduct_restTotal m] with z hz hrest
    intro hzero
    let P := z.1.1
    let a := ∑ i ∈ B, ‖z.1.2 i‖
    let p := occupationLogMassShell ϑ z
    have hB : (∑ i ∈ B, p i) = a • P := by
      change (∑ i ∈ B, shellAt z.1.2 (massAt ϑ z.2) (momentumAt ϑ P z.2) i) = _
      rw [fieldRadial_sum_shellAt, hzero]
      simp [fieldRadialBlockVector, a]
    have htotal : (∑ i, p i) = P := by
      have hp := congrArg Prod.snd (total_shellAt_momentumAt ϑ z.1.2 hrest P z.2)
      simpa [p, P, occupationLogMassShell, total, nullVec, momentumAt, Prod.snd_sum] using hp
    have hC : (∑ i ∈ Bᶜ, p i) = (1 - a) • P := by
      rw [sub_smul, one_smul]
      apply eq_sub_of_add_eq'
      rw [← hB, B.sum_add_sum_compl, htotal]
    apply hz
    change fieldRadialCross (∑ i ∈ B, p i) (∑ i ∈ Bᶜ, p i) = 0
    rw [hB, hC]
    simp [fieldRadialCross, WithLp.ofLp_smul, map_smul, LinearMap.smul_apply]
  change ∀ᵐ z ∂((volume : Measure Space3).prod (occupationRestMeasure m)).prod
    (volume : Measure ℝ), (∑ i ∈ B, z.1.2 i) ≠ 0 at h
  -- The predicate depends only on the rest shape, so discard the Lebesgue factors.
  have h' : ∀ᵐ z ∂(volume : Measure Space3).prod (occupationRestMeasure m),
      (∑ i ∈ B, z.2 i) ≠ 0 :=
    (Measure.ae_ae_of_ae_prod h).mono fun _ hz => hz.exists.choose_spec
  obtain ⟨_, hq⟩ := (Measure.ae_ae_of_ae_prod h').exists
  exact hq

private theorem fieldRadial_norm_atTop (ϑ : Cutoff) (P q : Space3) (a : ℝ) (hq : q ≠ 0) :
    Tendsto (fun y => ‖fieldRadialBlockVector ϑ P q 0 a y‖) atTop atTop := by
  let M := massAt ϑ
  let E := fun y => (momentumAt ϑ P y).1
  let d := ⟪P, q⟫_ℝ
  let C := (|a| + |d|) * ‖P‖
  let b := fun y => (a + d / (E y + M y)) • P
  have hM : Tendsto M atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ϑ.massUnit_pos).mpr Real.tendsto_exp_atTop
  have hMQ : Tendsto (fun y => M y * ‖q‖) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos (norm_pos_iff.mpr hq)).mpr hM
  rw [tendsto_atTop]
  intro t
  filter_upwards [tendsto_atTop.mp hM 1, tendsto_atTop.mp hMQ (t + C)] with y hy hyq
  have hden : 1 ≤ E y + M y := by
    have hE : 0 ≤ E y := Real.sqrt_nonneg _
    linarith
  have hdiv : |d / (E y + M y)| ≤ |d| := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hden)]
    exact div_le_self (abs_nonneg _) hden
  have hb : ‖b y‖ ≤ C := by
    change ‖(a + d / (E y + M y)) • P‖ ≤ C
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((abs_add_le ..).trans (add_le_add le_rfl hdiv)) (norm_nonneg _)
  have htri : M y * ‖q‖ ≤ ‖fieldRadialBlockVector ϑ P q 0 a y‖ + ‖b y‖ := by
    simpa [fieldRadialBlockVector, b, norm_smul, Real.norm_of_nonneg (massAt_pos ϑ y).le, M, E, d]
      using norm_sub_le (M y • q + b y) (b y)
  linarith

/-- Two or more positive blocks force the field phase energy to diverge on
almost every fixed spatial-total and rest-shape fibre. -/
theorem fieldRadialGrowth (c : Constants) (ϑ : Cutoff) {m g : ℕ}
    {π : SignedPhasePartition (2+m)} (hp : FieldBlocks g π) (hg : 2 ≤ g) :
    ∀ᵐ z ∂(volume : Measure Space3).prod (occupationRestMeasure m),
      Tendsto (fun y => signedPhaseEnergy c π
        (c.hbar⁻¹ • shellAt z.2 (massAt ϑ y) (momentumAt ϑ z.1 y))) atTop atTop := by
  classical
  let : IsFiniteMeasure (occupationRestMeasure m) := finite_occupationRestMeasure m
  have hcard : 1 < π.card := hp.2.2 ▸ hg
  obtain ⟨b, d, hb, hd, hbd⟩ := Finset.one_lt_card_iff.mp hcard
  have hproper : b.1 ≠ Finset.univ := by
    intro hall
    obtain ⟨i, hi⟩ := hp.1.1 d hd
    obtain ⟨x, _, hu⟩ := hp.1.2.1 i
    exact hbd ((hu b ⟨hb, hall ▸ Finset.mem_univ i⟩).trans (hu d ⟨hd, hi⟩).symm)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (fieldRestSum_ne m b.1 (hp.1.1 b hb) hproper)] with z hz
  apply tendsto_atTop_mono (f := fun y => ‖fieldRadialBlockVector ϑ z.1
    (∑ i ∈ b.1, z.2 i) 0 (∑ i ∈ b.1, ‖z.2 i‖) y‖) _ (fieldRadial_norm_atTop _ _ _ _ hz)
  intro y
  rw [← fieldRadial_sum_shellAt]
  let p := shellAt z.2 (massAt ϑ y) (momentumAt ϑ z.1 y)
  change ‖∑ i ∈ b.1, p i‖ ≤ signedPhaseEnergy c π (c.hbar⁻¹ • p)
  calc
    _ ≤ ∑ a ∈ π, ‖∑ i ∈ a.1, p i‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) hb
    _ = _ := by
      unfold signedPhaseEnergy
      refine Finset.sum_congr rfl fun a ha => ?_
      simp [hp.2.1 a ha, Pi.smul_apply, smul_inv_smul₀ c.quantum.ne']

end QG.Scalar.Scattering
