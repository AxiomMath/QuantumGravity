import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenRemoval
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationUncut
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauBand
import QG.Scalar.Integration.LocalTests.RegisteredBandMotion

/-! Translated cube contacts on exact spectator-count joins. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering (RadialMotion)
open Scattering.RadialRegistration (base)

open private countSpatial countSpatial_wave from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private wickSpatial_cancel from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationUncut
open private join_motion from QG.Scalar.Integration.LocalTests.RegisteredBandMotion

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {V : Set Space3}

private theorem exact_count_inner_zero {u u' : (base c).H.E} {k l : ℕ}
    (hk : (base c).F.number.P {(k : ℝ)} u = u)
    (hl : (base c).F.number.P {(l : ℝ)} u' = u') (hkl : k ≠ l) :
    ⟪u, u'⟫_ℂ = 0 := by
  let E := (base c).F.number
  have hEmpty : ({(k : ℝ)} : Set ℝ) ∩ {(l : ℝ)} = ∅ :=
    disjoint_iff_inter_eq_empty.mp (disjoint_singleton.mpr (by exact_mod_cast hkl))
  have hh := DFunLike.congr_fun (E.inter {(k : ℝ)} {(l : ℝ)}
    (measurableSet_singleton _) (measurableSet_singleton _)) u'
  rw [hEmpty, mul_apply_eq_comp, hl] at hh
  have hz : E.P {(k : ℝ)} u' = 0 :=
    hh.symm.trans ((lawZero E MeasurableSet.empty u').mp measure_empty)
  calc
    ⟪u, u'⟫_ℂ = ⟪(E.P {(k : ℝ)}).adjoint u, u'⟫_ℂ := by
      rw [(E.symm _ (measurableSet_singleton _)).adjoint_eq, hk]
    _ = 0 := by rw [ContinuousLinearMap.adjoint_inner_left, hz, inner_zero_right]

private theorem hiddenContact_origin (hV : MeasurableSet V) (K : Op (bandSpace c V))
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hfV : ∀ᵐ p ∂volume, p ∉ V → f p = 0) (hgV : ∀ᵐ p ∂volume, p ∉ V → g p = 0)
    {u v u' v' : (base c).H.E}
    (hu : InRegion (base c) Vᶜ u) (hv : InRegion (base c) V v)
    (hu' : InRegion (base c) Vᶜ u') (hv' : InRegion (base c) V v')
    {k l : ℕ} (hk : (base c).F.number.P {(k : ℝ)} u = u)
    (hl : (base c).F.number.P {(l : ℝ)} u' = u') (m : ℕ) :
    let A (n : ℕ) := relativeEntry_countAnnihilation completedSectors n
      (relativeEntry_countProbe_memLp hf 0)
    let B (n : ℕ) := relativeEntry_countAnnihilation completedSectors n
      (relativeEntry_countProbe_memLp hg 0)
    let T := bandLift c hV K
    ⟪A (m+1) (join hV hu hv), T (B m (join hV hu' hv'))⟫_ℂ =
      if k = l ∧ l ≤ m then ⟪u, u'⟫_ℂ * ⟪A ((m-l)+1) v, T (B (m-l) v')⟫_ℂ else 0 := by
  intro A B T
  have hA := newton_hidden_removal hV hf hfV hu hv hk
  have hB := newton_hidden_removal hV hg hgV hu' hv' hl
  change (∀ n, ∃ hz : InRegion (base c) V (A n v),
      A (n+k) (join hV hu hv) = join hV hu hz) ∧
    (∀ n < k, A n (join hV hu hv) = 0) at hA
  change (∀ n, ∃ hz : InRegion (base c) V (B n v'),
      B (n+l) (join hV hu' hv') = join hV hu' hz) ∧
    (∀ n < l, B n (join hV hu' hv') = 0) at hB
  by_cases hr : l ≤ m
  · by_cases hs : k ≤ m+1
    · obtain ⟨ha, hLeft⟩ := hA.1 (m+1-k)
      obtain ⟨hb, hRight⟩ := hB.1 (m-l)
      rw [Nat.sub_add_cancel hs] at hLeft
      rw [Nat.sub_add_cancel hr] at hRight
      obtain ⟨hz, hMiddle⟩ := bandLift_join hV K hu' hb
      change T (join hV hu' hb) = join hV hu' hz at hMiddle
      rw [hLeft, hRight, hMiddle]
      refine (join_inner hV hu ha hu' hz).trans ?_
      by_cases he : k = l
      · rw [ite_eq_left ⟨he, hr⟩]
        have hIndex : m+1-k = (m-l)+1 := by omega
        rw [hIndex]
        rfl
      · rw [ite_eq_right (fun h => he h.1), exact_count_inner_zero hk hl he, zero_mul]
    · rw [hA.2 _ (by omega), inner_zero_left, ite_eq_right (fun h => hs (by omega))]
  · rw [hB.2 _ (by omega), map_zero, inner_zero_right, ite_eq_right (fun h => hr h.2)]

private theorem spatial_input_act {ħ : ℝ} (hħ : ħ ≠ 0) (b : Space3) (u : (base c).H.E) :
    countSpatial completedSectors ħ (-b) u = (RadialMotion.spatial b).act (base c) u := by
  calc
    _ = countSpatial completedSectors c.hbar (-b) u := by
      apply completedSectors.ext
      intro n
      filter_upwards [countSpatial_wave completedSectors hħ (-b) n u,
        countSpatial_wave completedSectors c.quantum.ne' (-b) n u] with q h₁ h₂
      exact h₁.trans h₂.symm
    _ = _ := by
      simp only [countSpatial, neg_neg, RadialMotion.act, freeTranslation]
      rfl

private theorem inRegion_spatial_input (hħ : c.hbar ≠ 0) (b : Space3) {u : (base c).H.E}
    (hu : InRegion (base c) V u) : InRegion (base c) V ((RadialMotion.spatial b).act (base c) u) := by
  rw [← spatial_input_act hħ]
  intro n
  filter_upwards [hu n, countSpatial_wave completedSectors hħ (-b) n u]
    with q hs hWave σ hn
  apply hs σ
  intro hz
  apply hn
  change completedSectors.wave n (countSpatial completedSectors c.hbar (-b) u) q σ = 0
  rw [hWave, Pi.smul_apply, show completedSectors.wave n u q σ = 0 from hz, smul_zero]

private theorem hiddenContact_conjugate {ħ : ℝ} (hħ : ħ ≠ 0)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (T : Op completedHilbert) (u v : (base c).H.E) (m : ℕ) (b : Space3) :
    ⟪relativeEntry_countAnnihilation completedSectors (m+1)
        (relativeEntry_countProbe_memLp hf b) u,
      countMiddleTranslate completedSectors ħ T b
        (relativeEntry_countAnnihilation completedSectors m (relativeEntry_countProbe_memLp hg b) v)⟫_ℂ =
    ⟪relativeEntry_countAnnihilation completedSectors (m+1)
        (relativeEntry_countProbe_memLp hf 0) ((RadialMotion.spatial b).act (base c) u),
      T (relativeEntry_countAnnihilation completedSectors m (relativeEntry_countProbe_memLp hg 0)
        ((RadialMotion.spatial b).act (base c) v))⟫_ℂ := by
  rw [relativeEntry_countAnnihilation_spatial completedSectors hħ (m+1) hf u b,
    relativeEntry_countAnnihilation_spatial completedSectors hħ m hg v b,
    ← spatial_input_act hħ b u, ← spatial_input_act hħ b v]
  have hCancel (w : completedHilbert.E) :
      countSpatial completedSectors ħ (-b) (countSpatial completedSectors ħ b w) = w := by
    simpa only [neg_neg] using wickSpatial_cancel completedSectors ħ (-b) w
  simp only [countMiddleTranslate, ContinuousLinearMap.comp_apply, unitaryOp,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, hCancel]
  exact (countSpatial completedSectors ħ b).inner_map_map _ _

/-- A translated contact with a middle operator confined to the active band
factors pointwise on joins with equal spectator counts. -/
theorem newton_hidden_contact_integrand (hV : MeasurableSet V) (K : Op (bandSpace c V))
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hfV : ∀ᵐ p ∂volume, p ∉ V → f p = 0) (hgV : ∀ᵐ p ∂volume, p ∉ V → g p = 0)
    {u v u' v' : (base c).H.E}
    (hu : InRegion (base c) Vᶜ u) (hv : InRegion (base c) V v)
    (hu' : InRegion (base c) Vᶜ u') (hv' : InRegion (base c) V v')
    {k l : ℕ} (hk : (base c).F.number.P {(k : ℝ)} u = u)
    (hl : (base c).F.number.P {(l : ℝ)} u' = u')
    {ħ : ℝ} (hħ : ħ ≠ 0) (m : ℕ) (b : Space3) :
    let A (n : ℕ) := relativeEntry_countAnnihilation completedSectors n
      (relativeEntry_countProbe_memLp hf b)
    let B (n : ℕ) := relativeEntry_countAnnihilation completedSectors n
      (relativeEntry_countProbe_memLp hg b)
    let T := countMiddleTranslate completedSectors ħ (bandLift c hV K) b
    ⟪A (m+1) (join hV hu hv), T (B m (join hV hu' hv'))⟫_ℂ =
      if k = l ∧ l ≤ m then ⟪u, u'⟫_ℂ * ⟪A ((m-l)+1) v, T (B (m-l) v')⟫_ℂ else 0 := by
  dsimp only
  let M := RadialMotion.spatial b
  have huB := inRegion_spatial_input c.quantum.ne' b hu
  have hvB := inRegion_spatial_input c.quantum.ne' b hv
  have huB' := inRegion_spatial_input c.quantum.ne' b hu'
  have hvB' := inRegion_spatial_input c.quantum.ne' b hv'
  have hkB : (base c).F.number.P {(k : ℝ)} (M.act (base c) u) = M.act (base c) u :=
    (M.number_commute (x := base c) (measurableSet_singleton _) u).trans
      (congrArg (M.act (base c)) hk)
  have hlB : (base c).F.number.P {(l : ℝ)} (M.act (base c) u') = M.act (base c) u' :=
    (M.number_commute (x := base c) (measurableSet_singleton _) u').trans
      (congrArg (M.act (base c)) hl)
  rw [hiddenContact_conjugate hħ hf hg _ _ _ m b, hiddenContact_conjugate hħ hf hg _ _ _ (m-l) b,
    join_motion hV M hu hv huB hvB, join_motion hV M hu' hv' huB' hvB']
  simpa only [M, RadialMotion.inner_act, RadialMotion.scalar, RingHom.id_apply] using
    hiddenContact_origin hV K hf hg hfV hgV huB hvB huB' hvB' hkB hlB m

/-- The normalized cube form retains the same middle profile on the active
factors and reduces both outer removal indices by the spectator count. -/
theorem newton_hidden_contact (hV : MeasurableSet V) (K : Op (bandSpace c V))
    {N : ℕ} (C : WickVertexCubeFamily N) (labels : Fin 3 → WickVertexCubeLabel N)
    (cap : ℕ) (F : ℕ → ℝ)
    (hMiddle : relativeEntry_countMiddle (wickVertexCubeColumns C labels completedSectors) cap
      (wickVertexCubeSlot labels 1) F = bandLift c hV K)
    (hLeft : ∀ᵐ p ∂volume, p ∉ V → C.mode (labels 0) p = 0)
    (hRight : ∀ᵐ p ∂volume, p ∉ V → C.mode (labels 2) p = 0)
    {u v u' v' : (base c).H.E}
    (hu : InRegion (base c) Vᶜ u) (hv : InRegion (base c) V v)
    (hu' : InRegion (base c) Vᶜ u') (hv' : InRegion (base c) V v')
    {k l : ℕ} (hk : (base c).F.number.P {(k : ℝ)} u = u)
    (hl : (base c).F.number.P {(l : ℝ)} u' = u')
    {ħ : ℝ} (hħ : ħ ≠ 0) (m : ℕ) :
    wickVertexCubeTranslatedForm C labels completedSectors ħ m cap F
      (join hV hu hv) (join hV hu' hv') =
      if k = l ∧ l ≤ m then ⟪u, u'⟫_ℂ *
        wickVertexCubeTranslatedForm C labels completedSectors ħ (m-l) cap F v v' else 0 := by
  have hPoint := newton_hidden_contact_integrand hV K (C.amplitude (labels 0))
    (C.amplitude (labels 2)) hLeft hRight hu hv hu' hv' hk hl hħ m
  unfold wickVertexCubeTranslatedForm
  simp only [hMiddle]
  by_cases he : k = l ∧ l ≤ m
  · rw [ite_eq_left he, ← mul_div_assoc, ← integral_const_mul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun b => by simpa only [ite_eq_left he] using hPoint b)
  · rw [ite_eq_right he, ← zero_div (((2 * Real.pi)^3 : ℝ) : ℂ)]
    congr 1
    exact (integral_congr_ae (ae_of_all _ fun b => by
      simpa only [ite_eq_right he] using hPoint b)).trans (integral_zero _ _)

end QG.Scalar.Fields
