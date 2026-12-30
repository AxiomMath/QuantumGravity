import QG.Scalar.Measurements.Stations.Optics.SeedBracket
import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingDateGraph

/-! Recover joint smoothness of the original chart up to and through both
endpoints by inverting the signed ADM date graph on one common bracket. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations.IncomingTube

open QG.Scalar.Laboratory
open private seedIncoming_bracket_inverse from QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingDateGraph

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {T : IncomingTube}

/-- The joint chart and rim on the positive part of the original open seed
set. The time argument on this entire rectangle lies in the solved slab. -/
theorem smooth_arc {V : Set Param} (ho : IsOpen V) (hs : T.Spans b V)
    {z : Param → Label} {D : ∀ θ, Canonical.Null.Diamond e b (z θ)}
    (hD : ∀ θ ∈ V, T.Tracks hχ τ θ (D θ)) :
    let W := V ∩ {θ : Param | 0 < θ.1}
    ContDiffOn ℝ ∞ (fun θ => (D θ).rim) W ∧
      ∃ d > (0 : ℝ), let I := Ioo (-d) (3*b/2)
        (∀ θ ∈ W, Icc 0 (D θ).rim ⊆ I) ∧
        ContDiffOn ℝ ∞ (fun a : Param × ℝ => (D a.1).q (0,a.2)) (W ×ˢ I) ∧
        ∀ a ∈ W ×ˢ I, ((D a.1).q (0,a.2)).1 ∈ (D a.1).slab := by
  intro W
  obtain ⟨hb,hWide,d,hd,hBrackets⟩ := hs
  let J := Ioo (-T.ε) T.ε
  have hw : IsOpen W := ho.inter (isOpen_lt continuous_const continuous_fst)
  have hBracket : Icc (-b) (2*b) ⊆ J := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  let arg (p : Param × ℝ) := ((p.1,b),p.2)
  have harg : ContDiff ℝ ∞ arg := (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
  have hR : ContDiffOn ℝ ∞ (T.R ∘ arg) (W ×ˢ J) := by
    intro p hp
    exact (((hD _ hp.1.1).smooth hp.1.2 _ hp.2).1.comp p harg.contDiffAt).contDiffWithinAt
  have hσ : ContDiffOn ℝ ∞ (T.σ ∘ arg) (W ×ˢ J) := by
    intro p hp
    exact (((hD _ hp.1.1).smooth hp.1.2 _ hp.2).2.comp p harg.contDiffAt).contDiffWithinAt
  have h0 : (0 : ℝ) ∈ J := hBracket ⟨by linarith,by linarith⟩
  refine ⟨?_,d,hd,?_⟩
  · exact (hσ.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hy => ⟨hy,h0⟩)).congr
      (fun θ hθ => (hD θ hθ.1).rim.symm)
  let F (p : Param × ℝ) := -T.σ (arg p)
  have hO : IsOpen (W ×ˢ J) := hw.prod isOpen_Ioo
  have hBox : W ×ˢ Icc (-b) (2*b) ⊆ W ×ˢ J := Set.prod_mono Subset.rfl hBracket
  have hSlope (θ : Param) (hθ : θ ∈ W) (t : ℝ) (ht : t ∈ Ioo (-b) (2*b)) :
      0 < deriv (fun u => F (θ,u)) t := by
    obtain ⟨E,_,_,hG⟩ := (hD _ hθ.1).chart
    have ht' := hBracket (Ioo_subset_Icc_self ht)
    apply hG.slope ht'
    have htσ := hσ.contDiffAt (hO.mem_nhds (show (θ,t) ∈ W ×ˢ J from ⟨hθ,ht'⟩))
    exact (htσ.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hEnds (θ : Param) (hθ : θ ∈ W) :
      F (θ,-b) ≤ -(3*b/2) ∧ d ≤ F (θ,2*b) := by
    obtain ⟨h2,hm,_⟩ := hBrackets θ hθ.1
    exact ⟨neg_le_neg hm.le,le_neg.mpr h2.le⟩
  obtain ⟨s,hs,hInv⟩ := seedIncoming_bracket_inverse hO
    (show ContDiffOn ℝ ∞ F (W ×ˢ J) from hσ.neg) hw (by linarith) hBox hSlope hEnds
  let I := Ioo (-d) (3*b/2)
  let time (p : Param × ℝ) := s (p.1,-p.2)
  have ht (p : Param × ℝ) (hp : p ∈ W ×ˢ I) : -p.2 ∈ Ioo (-(3*b/2)) d :=
    ⟨neg_lt_neg hp.2.2,neg_lt.mp hp.2.1⟩
  have htime : ContDiffOn ℝ ∞ time (W ×ˢ I) :=
    hs.comp (contDiffOn_fst.prodMk contDiffOn_snd.neg) (fun p hp => ⟨hp.1,ht p hp⟩)
  have hRange (p : Param × ℝ) (hp : p ∈ W ×ˢ I) : time p ∈ J :=
    hBracket (Ioo_subset_Icc_self (hInv p.1 hp.1 _ (ht p hp)).1)
  have hRead (p : Param × ℝ) (hp : p ∈ W ×ˢ I) :
      (D p.1).q (0,p.2) = (time p,T.R (arg (p.1,time p))) ∧
        ((D p.1).q (0,p.2)).1 ∈ (D p.1).slab := by
    obtain ⟨E,hseed,hE,hG⟩ := (hD _ hp.1.1).chart
    obtain ⟨hm,hq,_⟩ := hG (time p) (hRange p hp)
    have he : T.σ ((p.1,b),time p) = p.2 :=
      neg_injective ((hInv p.1 hp.1 _ (ht p hp)).2.1)
    rw [he] at hm hq
    rw [← hE]
    exact ⟨hq,E.date _ ⟨E.zero_u,hm⟩⟩
  refine ⟨?_,?_,fun p hp => (hRead p hp).2⟩
  · intro θ hθ r hr
    have hrim := (hBrackets θ hθ.1).2.2.1
    rw [(hD θ hθ.1).rim] at hrim
    exact ⟨(neg_lt_zero.mpr hd).trans_le hr.1,hr.2.trans_lt hrim⟩
  · exact (htime.prodMk (hR.comp (contDiffOn_fst.prodMk htime)
      (fun p hp => ⟨hp.1,hRange p hp⟩))).congr (fun p hp => (hRead p hp).1)

end QG.Scalar.Measurements.Stations.IncomingTube
