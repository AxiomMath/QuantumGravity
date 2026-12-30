import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction
import QG.Scalar.BlackHoles.Binding.MovingFibres.HardPlaced

/-! Pull the residual condition and the full recoil bound through ordered
sampling at every nonzero coefficient. The residual condition is a
predicate on a single fibre, so no joint measurability of the body data
is needed. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical Canonical.PolygonView Canonical.EmissionSpace
open QG.Scalar.Microscopic.PhysicalPolygonRead (orderedWave ordered_sampling chart_push_ae chart_factor_pos)
open private splitCoordinates splitCoordinates_qmp insert_splitCoordinates
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction
open private rowBase_qmp from QG.Scalar.BlackHoles.Binding.MovingFibres.HardPlaced

set_option autoImplicit false
set_option maxHeartbeats 550000

/-- A measurable joint restriction and an arbitrary restriction on the
second variable can be tested slice by slice on a jointly measurable wave.
Only the measurable envelope of its forbidden residual set enters Fubini. -/
private theorem joint_of_fibres {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {m : Measure U} {ν : Measure V} [SFinite ν] {f : U × V → ℂ}
    {G : Set (U × V)} {P : V → Prop} (hf : AEMeasurable f (m.prod ν)) (hG : MeasurableSet G)
    (h : ∀ᵐ q ∂m, ∀ᵐ k ∂ν, f (q,k) ≠ 0 → (q,k) ∈ G ∧ P k) :
    ∀ᵐ p ∂m.prod ν, f p ≠ 0 → p ∈ G ∧ P p.2 := by
  let bad := {k | ¬P k}
  let T := toMeasurable ν bad
  have hm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hj : ∀ᵐ p ∂m.prod ν, hf.mk f p = 0 ∨ p ∈ G ∧ p.2 ∉ T := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_fun hf.measurable_mk measurable_const).union
        (hG.inter (measurable_snd hm).compl))).mpr
    filter_upwards [h, Measure.ae_ae_eq_curry_of_prod hf.ae_eq_mk] with q hq he
    have hz : ∀ᵐ k ∂ν.restrict T, hf.mk f (q,k) = 0 := by
      rw [show T = toMeasurable ν bad from rfl, Measure.restrict_toMeasurable_of_sFinite]
      apply (ae_restrict_iff (measurableSet_eq_fun
        (hf.measurable_mk.comp (measurable_const.prodMk measurable_id)) measurable_const)).mpr
      filter_upwards [hq, he] with k hk heq hb
      exact heq.symm.trans (not_ne_iff.mp fun hn => hb (hk hn).2)
    filter_upwards [hq, he, ae_imp_of_ae_restrict hz] with k hk heq hzero
    by_cases hn : hf.mk f (q,k) = 0
    · exact Or.inl hn
    · exact Or.inr ⟨(hk (fun h0 => hn (heq.symm.trans h0))).1, fun hT => hn (hzero hT)⟩
  filter_upwards [hj, hf.ae_eq_mk] with p hp he hn
  obtain ⟨hg, ht⟩ := hp.resolve_left (fun h0 => hn (he.trans h0))
  exact ⟨hg, Classical.byContradiction fun hbad => ht (subset_toMeasurable ν bad hbad)⟩

variable {c : Constants} {x : Realized c} {b : Radius} {s : IdleLaw.Setting}
    {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}
    {price : Body.Calibration b} {initial : ℕ} {e τ C : ℝ}
    {F : Mat3 × Space3 → x.H.E} {f : ℝ → Shape41 → ℂ} {v : x.H.E}

theorem insert_momentum {odd : Bool} {a : Row} (ha : a ∈ A.domain odd)
    (c : Constants) {n : ℕ} (k : Shell n) :
    Body.momentum c (insertMomenta c odd (A.momenta a) k) =
      a.momentum + Body.momentum c k := by
  have hc : c.length ≠ 0 := (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)).ne'
  unfold Body.momentum insertMomenta
  rw [Fin.sum_univ_add, Fin.sum_univ_add, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
  simp only [Fin.addCases_left, Fin.addCases_right, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hs : (∑ _ : Fin (scalarCount odd), (A.momenta a).2) = (A.momenta a).2 := by
    cases odd
    · have hz : a.scalar = 0 := (A.regular false a ha).2.2.2.2.1
      simp [scalarCount, Chart.momenta, coordinates, hz]
    · exact Fin.sum_univ_one _
  rw [hs, A.momentum ha]

private theorem placed_fibres (hF : Residual x price s μ initial e τ C F)
    (hv : Placed x A f F v) (odd : Bool) :
    ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ t, orderedWave odd n v (A.momenta a) k σ t ≠ 0 →
        ‖Body.momentum c (insertMomenta c odd (A.momenta a) k)‖ ≤ 0.02 * r s.1 ∧
        EmissionRest.Allowed c price s initial e τ C k σ := by
  filter_upwards [hv.2 odd, (rowBase_qmp μ odd).ae hF.2] with a ha hr hd n
  filter_upwards [ha hd n, hr n] with k he hk σ t hn
  have hw : x.F.wave n (F (a.frame,a.momentum)) k σ ≠ 0 := by
    intro hz
    have eq := he σ t
    rw [hz, mul_zero, smul_zero] at eq
    exact smul_ne_zero (chart_factor_pos (c := c) A hd n).ne' hn eq
  rw [insert_momentum hd]
  exact (hk σ hw).2

private theorem placed_joint (hF : Residual x price s μ initial e τ C F)
    (hv : Placed x A f F v) (odd : Bool) (n : ℕ) :
    ∀ᵐ p : CarrierMomenta × Shell n ∂((momenta odd).restrict
      (A.momenta '' A.domain odd)).prod volume, ∀ σ t, orderedWave odd n v p.1 p.2 σ t ≠ 0 →
        ‖Body.momentum c (insertMomenta c odd p.1 p.2)‖ ≤ 0.02 * r s.1 ∧
        EmissionRest.Allowed c price s initial e τ C p.2 σ := by
  refine ae_all_iff.mpr fun σ => ae_all_iff.mpr fun t => ?_
  have hs := ordered_sampling c odd n (A.momenta '' A.domain odd)
  have hm : Measurable (fun p : Shell (16 + scalarCount odd + n) => ‖Body.momentum c p‖) := by
    unfold Body.momentum
    fun_prop
  refine joint_of_fibres (G := {p | ‖Body.momentum c (insertMomenta c odd p.1 p.2)‖ ≤ 0.02 * r s.1})
    (P := fun k => EmissionRest.Allowed c price s initial e τ C k σ)
    (((x.F.valid _ v).1 (insertSpins odd t σ)).aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving hs)
    (measurableSet_le (hm.comp hs.measurable) measurable_const) ?_
  filter_upwards [chart_push_ae A (placed_fibres hF hv odd), ae_restrict_mem (A.measurable odd).1]
    with q hq hm
  have hr : A.momenta (A.read odd q) = q := A.rightInverse odd hm
  rw [hr] at hq
  exact (hq n).mono fun k hk => hk σ t

/-- The ordered prefix of any sector can be removed without changing
either the actual recoil test or the residual support. -/
theorem ordered_support (hF : Residual x price s μ initial e τ C F)
    (hv : Placed x A f F v) (odd : Bool) (n : ℕ) :
    ∀ᵐ p : Shell (16 + scalarCount odd + n) ∂volume,
      (splitCoordinates c odd n p).1 ∈ A.momenta '' A.domain odd →
      ∀ (σ : Spins n) t, x.F.wave _ v p (insertSpins odd t σ) ≠ 0 →
        ‖Body.momentum c p‖ ≤ 0.02 * r s.1 ∧
        EmissionRest.Allowed c price s initial e τ C (fun i : Fin n =>
          p (Fin.natAdd (16 + scalarCount odd) i)) σ := by
  let : SFinite (momenta odd) := by
    cases odd
    · change SFinite ((volume : Measure (Shell 16)).prod (Measure.dirac (0 : Space3)))
      infer_instance
    · change SFinite ((volume : Measure (Shell 16)).prod (volume : Measure Space3))
      infer_instance
  have h := placed_joint hF hv odd n
  rw [Measure.restrict_prod_eq_prod_univ] at h
  have hh := (ae_restrict_iff' ((A.measurable odd).1.prod MeasurableSet.univ)).mp h
  filter_upwards [(splitCoordinates_qmp c odd n).ae hh] with p hp hm σ t
  have hu := hp ⟨hm, trivial⟩ σ t
  unfold orderedWave at hu
  rw [insert_splitCoordinates] at hu
  exact hu

end QG.Scalar.Integration.RegisteredEmission
