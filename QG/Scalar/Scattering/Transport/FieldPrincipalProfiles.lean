import QG.Scalar.Scattering.Transport.FieldAffineClosure
import QG.Scalar.Scattering.Transport.FieldAffineWeight
import QG.Scalar.Scattering.Transport.FieldCutSequence
import QG.Scalar.Scattering.Transport.FieldCutSpan
import QG.Scalar.Scattering.Transport.FieldDilationMeasure

/-! Countable patchwise finite radial profiles supply the principal cut tests. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel

namespace QG.Scalar.Scattering

set_option autoImplicit false

/-- The spin wave of a bounded sequence in a closed generator span has the cut test
when the generators have finite radial profiles on a countable shell cover. -/
theorem FieldCutTest.of_profiles {c : Constants} (x : Realized c) {k g : ℕ} (s : Spins k)
    {S : Set x.H.E} {ι : Type*} [Countable ι]
    (D : ι → Set (Shell k)) (B : ι → Finset (Fin k)) (V : ι → Shell k → Submodule ℂ (ℝ → ℂ))
    (hD : ∀ i, MeasurableSet (D i)) (hB : ∀ i, 3 ≤ (B i).card)
    (hV : ∀ i z, FiniteDimensional ℂ (V i z))
    (hCover : ∀ u ∈ S, ∀ᵐ q ∂volume, x.F.wave k u q s ≠ 0 → ∃ i, q ∈ D i)
    (hProfile : ∀ i, ∀ u ∈ S, ∀ᵐ z ∂volume, ∃ b ∈ V i z, ∀ᵐ r ∂volume,
      r ∈ Ioo (1 : ℝ) 2 → fieldCentredDilation (B i) z r ∈ D i →
        b r = x.F.wave k u (fieldCentredDilation (B i) z r) s)
    (v : ℕ → x.H.E) (hv : ∃ C : ℝ, ∀ j, ‖v j‖ ≤ C)
    (hSpan : ∀ j, v j ∈ closure (Submodule.span ℂ S : Set x.H.E)) :
    FieldCutTest c g (fun j q => x.F.wave k (v j) q s) := by
  let w (j : ℕ) (q : Shell k) := x.F.wave k (v j) q s
  have hLp (j : ℕ) : MemLp (w j) 2 volume := (x.F.valid k (v j)).1 s
  refine FieldCutTest.of_cover D hD hLp (fieldCut_bound hv s)
    (fun j => fieldCut_span_support (x := x) s (fun q => ∃ i, q ∈ D i) hCover (hSpan j)) ?_
  intro i
  let q (y : Shell k × ℝ) := fieldCentredDilation (B i) y.1 y.2
  let Ω₀ : Set (Shell k × ℝ) := univ ×ˢ Ioo (1 : ℝ) 2
  let Ω := Ω₀ ∩ q ⁻¹' D i
  let σ := (volume : Measure (Shell k)).prod (volume : Measure ℝ)
  have hq : Measurable q := fieldCentredDilation_measurable (B i)
  have hΩ : MeasurableSet Ω := (MeasurableSet.univ.prod measurableSet_Ioo).inter (hq (hD i))
  have hMap : (σ.restrict Ω).map q = ((σ.restrict Ω₀).map q).restrict (D i) := by
    rw [Measure.restrict_map hq (hD i), Measure.restrict_restrict (hq (hD i)), inter_comm]
  have hChart : (σ.restrict Ω).map q ≪ volume.restrict (D i) := by
    rw [hMap]
    exact (fieldCentredDilation_joint_ac (B i)).1.restrict (D i)
  have hTarget : volume.restrict (D i) ≪ (σ.restrict Ω).map q := by
    rw [hMap]
    exact (fieldCentredDilation_joint_ac (B i)).2.restrict (D i)
  have hRadial : FieldRadialChart q Ω (B i) := by
    apply FieldRadialChart.of_ratio (fun _ _ hr => zero_lt_one.trans hr.1.2.1)
    intro z r r₀ _ hr₀
    exact (fieldCentredDilation_ratio (B i) z (zero_lt_one.trans hr₀.1.2.1).ne' r).symm
  have hGenerator (u : x.H.E) (hu : u ∈ S) :
      ∀ᵐ z ∂volume, ∃ b ∈ V i z, ∀ᵐ r ∂volume, (z, r) ∈ Ω → b r = x.F.wave k u (q (z, r)) s := by
    filter_upwards [hProfile i u hu] with z hz
    obtain ⟨b, hb, hEq⟩ := hz
    exact ⟨b, hb, hEq.mono fun r hr hzr => hr hzr.1.2 hzr.2⟩
  have hMembers (j : ℕ) : ∀ᵐ z ∂volume, ∃ b ∈ V i z, ∀ᵐ r ∂volume,
      (z, r) ∈ Ω → b r = w j (q (z, r)) :=
    fieldCut_span_fibre x s volume q hq Ω hΩ
      (hChart.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))
      (V i) (hV i) hGenerator (hSpan j)
  refine FieldCutTest.of_chart volume q hq Ω hΩ c (B i) (hB i) hRadial (D i) (hD i)
    hChart hTarget (fun j => (D i).indicator (w j))
    (fun j => (hLp j).indicator (hD i).nullMeasurableSet)
    (fieldCut_bound_indicator hv s (hD i))
    (fun j => ae_of_all _ fun y hy => indicator_of_notMem hy (w j)) ?_
  filter_upwards [ae_all_iff.mpr hMembers] with z hz
  refine ⟨V i z, hV i z, fun j => ?_⟩
  obtain ⟨b, hb, hEq⟩ := hz j
  refine ⟨b, hb, hEq.mono fun r hr hzr => ?_⟩
  rw [indicator_of_mem (show q (z, r) ∈ D i from hzr.2)]
  exact hr hzr

/-- For a fixed occupation and spin, the generators admit a countable cover with
finite raw profiles along the designated centred dilations. -/
def FieldCutProfiles {c : Constants} (x : Realized c) (S : Set x.H.E) {k : ℕ} (s : Spins k) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (D : ι → Set (Shell k)) (B : ι → Finset (Fin k))
    (V : ι → Shell k → Submodule ℂ (ℝ → ℂ)),
    (∀ i, MeasurableSet (D i)) ∧ (∀ i, 3 ≤ (B i).card) ∧ (∀ i z, FiniteDimensional ℂ (V i z)) ∧
    (∀ u ∈ S, ∀ᵐ q ∂volume, x.F.wave k u q s ≠ 0 → ∃ i, q ∈ D i) ∧
    (∀ i, ∀ u ∈ S, ∀ᵐ z ∂volume, ∃ b ∈ V i z, ∀ᵐ r ∂volume,
      r ∈ Ioo (1 : ℝ) 2 → fieldCentredDilation (B i) z r ∈ D i →
        b r = x.F.wave k u (fieldCentredDilation (B i) z r) s)

/-- An operator mapping into a closed generator span has the cut action when the
generators admit a countable finite-profile cover at every occupation and spin. -/
theorem FieldCutAction.of_profiles {c : Constants} {x : Realized c} (A : Op x.H)
    (S : Set x.H.E) (hRange : ∀ v, A v ∈ closure (Submodule.span ℂ S : Set x.H.E))
    (hProfiles : ∀ (k : ℕ) (s : Spins k), FieldCutProfiles x S s) : FieldCutAction x A := by
  intro v hv g k s
  obtain ⟨ι, hι, D, B, V, hD, hB, hV, hCover, hProfile⟩ := hProfiles k s
  let : Countable ι := hι
  exact FieldCutTest.of_profiles x s D B V hD hB hV hCover hProfile
    (fun j => A (v j)) (fieldCut_bound_op A hv) (fun j => hRange (v j))

end QG.Scalar.Scattering
