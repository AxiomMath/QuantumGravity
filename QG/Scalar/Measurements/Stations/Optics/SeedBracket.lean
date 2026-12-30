import QG.Scalar.Measurements.Stations.Optics.SignedIncoming
import QG.Scalar.Measurements.NullFaces.Charts.SeedVacuumFace

/-! Uniform brackets for the entire incoming arc, before designing the
stations or taking a positive parameter ball. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Measurements.Stations.IncomingTube

open QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {χ : Test} {hχ : Completion χ} {b τ a : ℝ} {T : IncomingTube}

def Spans (T : IncomingTube) (b : ℝ) (V : Set Param) : Prop :=
  0 < b ∧ 2*b < T.ε ∧ ∃ d > (0 : ℝ), ∀ θ ∈ V,
    T.σ ((θ,b),2*b) < -d ∧ 3*b/2 < T.σ ((θ,b),-b) ∧
    T.σ ((θ,b),0) < 3*b/2 ∧ 7*b/8 < T.σ ((θ,b),b/12)

private theorem flat_marks (hb : 0 < b) (hWide : 2*b < T.ε)
    {D : Canonical.Null.Diamond e b z} (hz : z = 0)
    (h : T.Tracks hχ τ (0,a) D) :
    let s := fun t => T.σ (((0,a),b),t)
    s (2*b) < 0 ∧ s (-b) = 2*b ∧ s 0 = b ∧ s (b/12) = 11*b/12 := by
  subst z
  obtain ⟨E,hs,rfl,hG⟩ := h.chart
  let s := fun t => T.σ (((0,a),b),t)
  have hD : ∀ t ∈ Icc (-b) (2*b), t ∈ Ioo (-T.ε) T.ε := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have hB := hD b ⟨by linarith,by linarith⟩
  have hFuture : E.future = b := (E.vacuum_face hχ hs).tips.2
  have hEnd : s b = 0 := by
    have he : E.q (0,s b) = (b,T.R (((0,a),b),b)) := (hG b hB).2.1
    have h0 : (0 : ℝ) ∈ E.S := E.arc ⟨le_rfl,E.rim_pos.le⟩
    have hMono := (date_strictAnti E).injOn (hG b hB).1 h0
    apply hMono
    change (E.q (0,s b)).1 = (E.q (0,0)).1
    rw [he,E.tip,hFuture]
  have hm (t : ℝ) (ht : t ∈ Icc (-b) b) : s t = b-t := by
    have hts := hD t ⟨ht.1,ht.2.trans (by linarith)⟩
    have hnn : 0 ≤ s t := hEnd ▸ hG.strictAnti.antitoneOn hts hB ht.2
    exact (E.vacuum_marked_graph hχ hs (hG t hts).1 hnn (hG t hts).2.1).1
  have hNeg : s (2*b) < s b :=
    hG.strictAnti hB (hD _ ⟨by linarith,le_rfl⟩) (by linarith)
  change s (2*b) < 0 ∧ s (-b) = 2*b ∧ s 0 = b ∧ s (b/12) = 11*b/12
  rw [hm (-b) ⟨le_rfl,by linarith⟩,hm 0 ⟨by linarith,hb.le⟩,
    hm (b/12) ⟨by linarith,by linarith⟩]
  exact ⟨hNeg.trans_eq hEnd,by ring,sub_zero _,by ring⟩

/-- The negative reading beyond the tip and the positive one before the rim
leave a two-sided margin after the zero-strength specialization. -/
theorem spans_near_zero (hb : 0 < b) (hWide : 2*b < T.ε)
    {D : Canonical.Null.Diamond e b z} (hz : z = 0)
    (h : T.Tracks hχ τ (0,a) D) :
    ∃ V : Set Param, IsOpen V ∧ (0,a) ∈ V ∧ T.Spans b V := by
  obtain ⟨h2,hm,h0,h12⟩ := flat_marks hb hWide hz h
  let d := -T.σ (((0,a),b),2*b)/2
  have hd : 0 < d := by unfold d; linarith
  have hc (t : ℝ) (ht : t ∈ Icc (-b) (2*b)) :
      ContinuousAt (fun θ : Param => T.σ ((θ,b),t)) (0,a) := by
    have ht' : t ∈ Ioo (-T.ε) T.ε := by constructor <;> linarith [ht.1,ht.2]
    exact (h.continuous t ht').comp (f := fun θ => ((θ,b),t))
      ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt
  have ha : ∀ᶠ θ in 𝓝 ((0,a) : Param), T.σ ((θ,b),2*b) < -d ∧
      3*b/2 < T.σ ((θ,b),-b) ∧ T.σ ((θ,b),0) < 3*b/2 ∧
      7*b/8 < T.σ ((θ,b),b/12) := by
    refine Filter.Eventually.and ((hc _ ⟨by linarith,le_rfl⟩).eventually_lt continuousAt_const ?_)
      (Filter.Eventually.and (continuousAt_const.eventually_lt (hc _ ⟨le_rfl,by linarith⟩) ?_)
        (Filter.Eventually.and ((hc _ ⟨by linarith,by linarith⟩).eventually_lt continuousAt_const ?_)
          (continuousAt_const.eventually_lt (hc _ ⟨by linarith,by linarith⟩) ?_)))
    · unfold d
      linarith
    all_goals linarith
  obtain ⟨V,hV,ho,href⟩ := mem_nhds_iff.mp ha
  exact ⟨V,ho,href,hb,hWide,d,hd,fun _ hv => hV hv⟩

end QG.Scalar.Measurements.Stations.IncomingTube
