import QG.Scalar.Measurements.Stations.Optics.SignedRestart
import QG.Scalar.Integration.Charts.Proper
import QG.Scalar.Integration.Experiments.RegisteredSlab

/-! Signed Green solutions on the actual diamond slab, including sources
whose time support crosses the equator. -/

noncomputable section
open Filter Set QG.ScalarModel
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Fields QG.Scalar.Geometry
open private connection_germ d4_germ fieldEq_germ from QG.Scalar.Integration.Charts.Proper

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {z : Label} {I : Set ℝ} {g g' : Metric4} {φ φ' : Function4}
  {K v : Source}

private theorem completeSource_eqOn (hI : IsOpen I)
    (hg : EqOn g g' (Prod.fst ⁻¹' I)) (hφ : EqOn φ φ' (Prod.fst ⁻¹' I))
    (h : CompleteSource g φ I K) : CompleteSource g' φ' I K := by
  obtain ⟨hs,hc,hd,hl,hW⟩ := h
  refine ⟨hs,hc,hd,hl,fun p hp j => ?_⟩
  have hu := (hI.preimage (continuous_fst : Continuous (Prod.fst : Four → ℝ))).mem_nhds hp
  have hgm : g =ᶠ[𝓝 p] g' := mem_of_superset hu fun _ hq => hg hq
  have hφm : φ =ᶠ[𝓝 p] φ' := mem_of_superset hu fun _ hq => hφ hq
  have hΓ (i j r) := (connection_germ hgm i j r).eq_of_nhds
  have hψ (i) := (d4_germ hφm i).eq_of_nhds
  simpa only [hΓ,hψ,hgm.eq_of_nhds] using hW p hp j

private theorem reaches_eqOn (hg : EqOn g g' (Prod.fst ⁻¹' I))
    {p q : Four} (h : Reaches g I p q) : Reaches g' I p q := by
  induction h with
  | refl => exact .refl
  | tail _ hpq ih =>
    obtain ⟨f,h₀,h₁,hd,hf⟩ := hpq
    refine ih.tail ⟨f,h₀,h₁,hd,fun t ht => ?_⟩
    obtain ⟨hI,hm,hc⟩ := hf t ht
    exact ⟨hI,hm,by rwa [← hg (show f t ∈ Prod.fst ⁻¹' I from hI)]⟩

private theorem green_eqOn (hI : IsOpen I)
    (hg : EqOn g g' (Prod.fst ⁻¹' I)) (hφ : EqOn φ φ' (Prod.fst ⁻¹' I))
    {forward : Bool} (h : Green c g φ I K v forward) : Green c g' φ' I K v forward := by
  refine ⟨h.1,fun p hp => ?_⟩
  obtain ⟨hs,hd,hr⟩ := h.2 p hp
  refine ⟨hs,?_,fun hn => ?_⟩
  · have hu := (hI.preimage (continuous_fst : Continuous (Prod.fst : Four → ℝ))).mem_nhds hp
    have hgm : g =ᶠ[𝓝 p] g' := mem_of_superset hu fun _ hq => hg hq
    have hφm : φ =ᶠ[𝓝 p] φ' := mem_of_superset hu fun _ hq => hφ hq
    have he (s : ℝ) : fieldEq c (g + s • v.1) (φ + s • v.2) p =
        fieldEq c (g' + s • v.1) (φ' + s • v.2) p :=
      fieldEq_germ c (hgm.add EventuallyEq.rfl) (hφm.add EventuallyEq.rfl)
    simpa only [he] using hd
  · obtain ⟨q,hq,hreach⟩ := hr hn
    refine ⟨q,hq,?_⟩
    cases forward <;> simp only [Bool.false_eq_true, ↓reduceIte] at hreach ⊢ <;>
      exact reaches_eqOn hg hreach

/-- Compact spatial carrier in the coordinates of the original field. -/
def stripCarrier (I : Set ℝ) (v : Source) : Prop :=
  ∀ {a d : ℝ}, Icc a d ⊆ I →
    ∃ R : ℝ, ∀ p : Four, p.1 ∈ Icc a d → R < ‖p.2‖ →
      (v.1 =ᶠ[𝓝 p] 0) ∧ (v.2 =ᶠ[𝓝 p] 0)

private theorem carrier_translate (a : ℝ) (h : stripCarrier I v) :
    stripCarrier ((fun t : ℝ => t+a) ⁻¹' I) (faceTranslateSource a v) := by
  intro l u hsub
  have hI : Icc (l+a) (u+a) ⊆ I := by
    intro t ht
    have hmem := hsub (show t-a ∈ Icc l u from ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    change t-a+a ∈ I at hmem
    rwa [sub_add_cancel] at hmem
  obtain ⟨R,hR⟩ := h hI
  refine ⟨R,fun p hp hr => ?_⟩
  obtain ⟨hm,hs⟩ := hR (faceTimeTranslate a p)
    ⟨add_le_add_left hp.1 a,add_le_add_left hp.2 a⟩ (by simpa using hr)
  have hc := ((faceTimeTranslate a).continuous.continuousAt (x := p)).tendsto
  exact ⟨hm.comp_tendsto hc,hs.comp_tendsto hc⟩

private theorem strip_dates (z : Label) (hτ : 0 < τ) :
    (fun t : ℝ => t + -τ) ⁻¹' Ioo (-τ) τ = ScalarModel.interior (stripHistory z τ) 1 ∧
    (fun t : ℝ => t + τ) ⁻¹' ScalarModel.interior (stripHistory z τ) 1 = Ioo (-τ) τ := by
  rw [stripHistory_interior z hτ]
  constructor <;> ext t <;> simp only [mem_preimage,mem_Ioo] <;>
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

private theorem strip_complete (D : Canonical.Null.Diamond e b z) (hτ : 0 < τ)
    (hSlab : D.slab = Ioo (-τ) τ) (hd : Canonical.Regular e (stripHistory z τ))
    (hK : CompleteSource D.g D.field D.slab K) :
    let d := stripHistory z τ
    CompleteSource (Canonical.waitMetric e d 1) (Canonical.waitScalar e d 1)
      (ScalarModel.interior d 1) (faceTranslateSource (-τ) K) := by
  have h := faceCompleteSource_translate hK (-τ)
  rw [hSlab,(strip_dates z hτ).1] at h
  obtain ⟨hg,hφ⟩ := stripHistory_fields D hτ hd
  exact completeSource_eqOn isOpen_Ioo hg.symm hφ.symm h

private theorem strip_return (D : Canonical.Null.Diamond e b z) (hτ : 0 < τ)
    (hSlab : D.slab = Ioo (-τ) τ) (hd : Canonical.Regular e (stripHistory z τ))
    {forward : Bool} :
    let d := stripHistory z τ
    Green c (Canonical.waitMetric e d 1) (Canonical.waitScalar e d 1)
      (ScalarModel.interior d 1) (faceTranslateSource (-τ) K) v forward →
    WaitSpatialCarrier d 1 v →
    Green c D.g D.field D.slab K (faceTranslateSource τ v) forward ∧
      stripCarrier D.slab (faceTranslateSource τ v) := by
  intro d hG hc
  obtain ⟨hg,hφ⟩ := stripHistory_fields D hτ hd
  have h := faceGreen_translate (green_eqOn (I := ScalarModel.interior d 1) isOpen_Ioo hg hφ hG) τ
  have h' : stripCarrier ((fun t : ℝ => t+τ) ⁻¹' ScalarModel.interior d 1) (faceTranslateSource τ v) :=
    carrier_translate τ hc
  have hinv : faceTimeTranslate (-τ) ∘ faceTimeTranslate τ = id := by
    ext p <;> simp [faceTimeTranslate]
  have hdate : (fun t : ℝ => t+τ) ⁻¹' ScalarModel.interior d 1 = D.slab :=
    (strip_dates z hτ).2.trans hSlab.symm
  rw [hdate] at h'
  refine ⟨?_,h'⟩
  simpa only [hdate,faceTranslateSource,Function.comp_assoc,hinv,Function.comp_id,Prod.mk.eta] using h

/-- Use the second wait for both orientations of one source. The two
carriers remain available for the Legendre identity at the equator. -/
theorem strip_signed_green {G : EinsteinFlow c} {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M)
    (D : Canonical.Null.Diamond e b z) (hτ : 0 < τ) (hSlab : D.slab = Ioo (-τ) τ)
    (hd : Canonical.Regular e (stripHistory z τ)) (hK : CompleteSource D.g D.field D.slab K) :
    ∃ R A, Green c D.g D.field D.slab K R true ∧ Green c D.g D.field D.slab K A false ∧
      stripCarrier D.slab R ∧ stripCarrier D.slab A := by
  obtain ⟨_,_,_,_,both⟩ := hGreen hd (show 1 < (stripHistory z τ).length by simp [stripHistory])
  obtain ⟨R,A,hR,hA,hRC,hAC,_⟩ := both _ (strip_complete D hτ hSlab hd hK)
  obtain ⟨hr,hrc⟩ := strip_return D hτ hSlab hd hR hRC
  obtain ⟨ha,hac⟩ := strip_return D hτ hSlab hd hA hAC
  exact ⟨_,_,hr,ha,hrc,hac⟩

end QG.Scalar.Measurements.Stations
