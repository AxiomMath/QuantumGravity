import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellInternal
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Differentiation provides linear shell representatives with a joint read law. -/

noncomputable section

open Filter Set Metric MeasureTheory QG.ScalarModel
open scoped Classical ENNReal Topology

namespace QG.Scalar.Binding.MovingShellRepresentative

abbrev ShellL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Shell n))

private def radius (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

private theorem radius_pos (j : ℕ) : 0 < radius j := by
  unfold radius
  positivity

private theorem radius_tendsto : Tendsto radius atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall radius_pos⟩

private theorem locallyIntegrable_shell {n : ℕ} (f : ShellL2 n) :
    LocallyIntegrable f volume :=
  (Lp.memLp f).locallyIntegrable (by norm_num)

private def averageAt {n : ℕ} (k : Shell n) (j : ℕ) : ShellL2 n →ₗ[ℂ] ℂ where
  toFun f := ⨍ y in closedBall k (radius j), f y
  map_add' f g := by
    have hf := (locallyIntegrable_shell f).integrableOn_isCompact
      (isCompact_closedBall k (radius j))
    have hg := (locallyIntegrable_shell g).integrableOn_isCompact
      (isCompact_closedBall k (radius j))
    simp only [setAverage_eq]
    rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))]
    simp only [Pi.add_apply, integral_add hf hg, smul_add]
  map_smul' a f := by
    simp only [setAverage_eq, RingHom.id_apply]
    rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul a f))]
    simp only [Pi.smul_apply, integral_smul]
    exact smul_comm _ _ _

private theorem ae_averageAt {n : ℕ} (f : ShellL2 n) :
    ∀ᵐ k ∂volume, Tendsto (fun j => averageAt k j f) atTop (𝓝 (f k)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume (locallyIntegrable_shell f) 1]
    with k hk
  exact hk (fun _ => k) radius radius_tendsto
    (Eventually.of_forall fun j => mem_closedBall_self (by simpa using (radius_pos j).le))

private def convergenceDomain {n : ℕ} (k : Shell n) : Submodule ℂ (ShellL2 n) where
  carrier := {f | ∃ a, Tendsto (fun j => averageAt k j f) atTop (𝓝 a)}
  zero_mem' := ⟨0, by simpa only [map_zero] using tendsto_const_nhds⟩
  add_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by simpa only [map_add] using ha.add hb⟩
  smul_mem' := by
    rintro c f ⟨a, ha⟩
    exact ⟨c • a, by simpa only [map_smul] using ha.const_smul c⟩

private def limitAt {n : ℕ} (k : Shell n) : convergenceDomain k →ₗ[ℂ] ℂ where
  toFun f := limUnder atTop (fun j => averageAt k j f.val)
  map_add' f g := by
    have ht := (tendsto_nhds_limUnder f.property).add (tendsto_nhds_limUnder g.property)
    apply Tendsto.limUnder_eq
    simpa only [Submodule.coe_add, map_add] using ht
  map_smul' a f := by
    have ht := (tendsto_nhds_limUnder f.property).const_smul a
    apply Tendsto.limUnder_eq
    simpa only [Submodule.coe_smul, map_smul, RingHom.id_apply] using ht

/-- A literal complex-linear representative, equal to the local average limit whenever it exists. -/
def representative (n : ℕ) : ShellL2 n →ₗ[ℂ] (Shell n → ℂ) :=
  LinearMap.pi fun k => (LinearMap.exists_extend (limitAt k)).choose

private theorem representative_of_tendsto {n : ℕ} (f : ShellL2 n) (k : Shell n) (a : ℂ)
    (ha : Tendsto (fun j => averageAt k j f) atTop (𝓝 a)) :
    representative n f k = a := by
  let u : convergenceDomain k := ⟨f, a, ha⟩
  have he := DFunLike.congr_fun (LinearMap.exists_extend (limitAt k)).choose_spec u
  change representative n f k = limitAt k u at he
  exact he.trans ha.limUnder_eq

/-- The linear representative agrees almost everywhere with the scalar shell class. -/
theorem representative_ae {n : ℕ} (f : ShellL2 n) :
    representative n f =ᵐ[volume] f :=
  (ae_averageAt f).mono fun k hk => representative_of_tendsto f k (f k) hk

/-- Select these representatives in the exact moving-cell internal split. -/
def shellRepresentatives : MovingCellInternal.ShellRepresentatives where
  read := representative
  agrees _ := representative_ae

section Joint

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {n : ℕ}

private def jointAverage (g : A × Shell n → ℂ) (j : ℕ) (p : A × Shell n) : ℂ :=
  ⨍ k in closedBall p.2 (radius j), g (p.1, k)

private theorem measurable_jointAverage {g : A × Shell n → ℂ} (hg : Measurable g) (j : ℕ) :
    Measurable (jointAverage g j) := by
  let S : Set ((A × Shell n) × Shell n) := {p | dist p.2 p.1.2 ≤ radius j}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_snd.dist (measurable_snd.comp measurable_fst)) measurable_const
  have hm : Measurable (fun p : A × Shell n => volume.real (closedBall p.2 (radius j))) :=
    (measurable_measure_prodMk_left (ν := volume) hS).ennreal_toReal
  have hi : Measurable (fun p : A × Shell n => ∫ k, S.indicator
      (fun w : (A × Shell n) × Shell n => g (w.1.1, w.2)) (p, k)) :=
    (((hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator
      hS).stronglyMeasurable.integral_prod_right').measurable
  have hnum (p : A × Shell n) :
      (∫ k, S.indicator (fun w : (A × Shell n) × Shell n => g (w.1.1, w.2)) (p, k)) =
        ∫ k in closedBall p.2 (radius j), g (p.1, k) := by
    rw [← integral_indicator measurableSet_closedBall]
    rfl
  have hrewrite : jointAverage g j = fun p =>
      (volume.real (closedBall p.2 (radius j)))⁻¹ •
        ∫ k, S.indicator (fun w : (A × Shell n) × Shell n => g (w.1.1, w.2)) (p, k) := by
    funext p
    rw [hnum, jointAverage, setAverage_eq]
  rw [hrewrite]
  exact hm.inv.smul hi

omit [MeasurableSpace A] in
private theorem jointAverage_eq {g : A × Shell n → ℂ} {z : A}
    {f : ShellL2 n} (h : ⇑f =ᵐ[volume] fun k => g (z, k)) (k : Shell n) (j : ℕ) :
    jointAverage g j (z, k) = averageAt k j f := by
  simp only [jointAverage, averageAt, LinearMap.coe_mk, AddHom.coe_mk, setAverage_eq]
  rw [integral_congr_ae (ae_restrict_of_ae h)]

/-- A shell class with the prescribed slice identification reads the original
coefficient jointly almost everywhere. The measurable convergence event is
formed from ball averages of a joint representative of the coefficient. -/
theorem representative_joint {g : A × Shell n → ℂ} (hg : AEStronglyMeasurable g (μ.prod volume))
    (F : A → ShellL2 n) (hF : ∀ᵐ z ∂μ, ⇑(F z) =ᵐ[volume] fun k => g (z, k)) :
    (fun p : A × Shell n => representative n (F p.1) p.2) =ᵐ[μ.prod volume] g := by
  let G := hg.mk g
  have hG : Measurable G := hg.stronglyMeasurable_mk.measurable
  have hslice : ∀ᵐ z ∂μ, ⇑(F z) =ᵐ[volume] fun k => G (z, k) := by
    filter_upwards [hF, Measure.ae_ae_eq_curry_of_prod hg.ae_eq_mk] with z hf hmod
    exact hf.trans hmod
  have hconv : ∀ᵐ p ∂μ.prod volume,
      Tendsto (fun j => jointAverage G j p) atTop (𝓝 (G p)) := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_tendsto_fun (measurable_jointAverage hG) hG)).mpr
    filter_upwards [hslice] with z hz
    filter_upwards [ae_averageAt (F z), hz] with k hk he
    rw [← he]
    exact hk.congr' (Eventually.of_forall fun j => (jointAverage_eq hz k j).symm)
  apply EventuallyEq.trans (g := G) _ hg.ae_eq_mk.symm
  filter_upwards [hconv, Measure.quasiMeasurePreserving_fst.ae hslice] with p hp hsection
  exact representative_of_tendsto _ _ _ <|
    hp.congr' (Eventually.of_forall fun j => jointAverage_eq hsection p.2 j)

/-- The same joint read holds in the selected moving-cell multiplicity split. -/
theorem coefficient_joint {c : Constants} (x : Realized c) {N : ℕ}
    (F : A → (MovingCellInternal.internal x.H N).E) (i : MovingCellInternal.Allowed N)
    (σ : Spins n) {g : A × Shell n → ℂ} (hg : AEStronglyMeasurable g (μ.prod volume))
    (hF : ∀ᵐ z ∂μ, ⇑(MovingCellInternal.travellingClass x ⟨n, σ⟩ (F z i)) =ᵐ[volume]
      fun k => g (z, k)) :
    (fun p : A × Shell n => MovingCellInternal.coefficient x shellRepresentatives N n
      (F p.1) i.val p.2 σ) =ᵐ[μ.prod volume] g := by
  have hr := representative_joint hg (fun z => MovingCellInternal.travellingClass x ⟨n, σ⟩ (F z i)) hF
  filter_upwards [hr] with p hp
  exact (congrFun (MovingCellInternal.coefficient_repr x shellRepresentatives (F p.1) i σ) p.2).trans hp

local instance shellMeasureSeparable (n : ℕ) : IsSeparable (volume : Measure (Shell n)) :=
  isSeparable_of_sigmaFinite volume

/-- Scalar Bochner currying followed by the linear representative recovers the
original joint L² class. -/
theorem productFubini_joint (g : Lp ℂ 2 (μ.prod (volume : Measure (Shell n)))) :
    (fun p : A × Shell n => representative n (BindingSourceFubini.productFubini μ volume g p.1) p.2)
      =ᵐ[μ.prod volume] g :=
  representative_joint (Lp.aestronglyMeasurable g) _ (BindingSourceFubini.ae_productFubini_coe g)

end Joint

end QG.Scalar.Binding.MovingShellRepresentative
