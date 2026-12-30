import QG.Approximation.FiniteNets.PlaneApproximation
import QG.Approximation.FiniteNets.FinitePrices
import QG.Approximation.FiniteNets.MirroredLists

/-! A single finite real plane pays for all current tests and allows a subsequent change of the finitely many vectors in one energy graph. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

variable {H : Hilbert} {c : Constants} {D : Dynamics H c.hbar} {L : LabelLists}
    {l : ℕ → ℕ} {j k : ℕ} {v : Fin k → H.E} {ε : ℝ}

def LabelLists.pool (L : LabelLists) (j : ℕ) : Set Label :=
  ⋃ n ∈ Iic j, L.sets n j

theorem LabelLists.pack {w : List Pulse} (h : L.tested j w) : Pack (L.pool j) j w := by
  obtain ⟨n,hn,hw⟩ := h
  exact ⟨hw.1.trans hn,fun e he => mem_iUnion₂.mpr ⟨n,hn,hw.2 e he⟩⟩

theorem LabelLists.sub {u w : List Pulse} (h : L.tested j w) (hu : u.Sublist w) :
    L.tested j u := by
  obtain ⟨n,hn,hw⟩ := h
  exact ⟨n,hn,hu.length_le.trans hw.1,fun e he => hw.2 e (hu.subset he)⟩

def pairL2 : Label →L[ℝ] SliceL2 × SliceL2 := inL2.prodMap inL2

theorem pairL2_gauge (p : ℕ) (z w : Label) :
    dist (pairL2 z) (pairL2 w) ≤ 4 * dist (gauge p z) (gauge p w) := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub]
  exact max_le ((inL2_row _ _).trans (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)))
    ((inL2_row _ _).trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)))

theorem PricedLists.pool (h : PricedLists (c := c) D L l) (j : ℕ) :
    TotallyBounded (pairL2 '' L.pool j) := by
  rw [LabelLists.pool,image_iUnion₂]
  exact (totallyBounded_biUnion (finite_Iic _)).mpr fun n _ =>
    tb_lipschitz (h.small n j) (by norm_num : (0:ℝ) < 4) fun z _ w _ => pairL2_gauge _ z w

theorem PricedLists.plane (h : PricedLists (c := c) D L l) (j : ℕ)
    (hv : ∀ i, v i ∈ regularSet D.energy) (he : 0 < ε) :
    ∃ (V : ActivePlane) (p : ℕ) (δ : ℝ), 0 < δ ∧
      (∀ z ∈ L.pool j, dist (pairL2 (V.pr z)) (pairL2 z) ≤ ε) ∧
      ∀ i, ∀ y ∈ regularSet D.energy, grade D.energy p (y-v i) ≤ δ →
      ∀ w, L.tested j w → dist ((current D).act (w.map (Pulse.relabel V.pr)) y)
        ((current D).act w (v i)) ≤ ε := by
  let X (n : Fin (j+1)) := L.sets n j
  have hX (n) : TotallyBounded (gauge (l n.val) '' X n) := h.small n j
  obtain ⟨p,δ,hδ,hp⟩ := finite_prices h.stable (fun n : Fin (j+1) => h.words n) hX hv he
  obtain ⟨V,hV⟩ := active_projection _ _ hX (lt_min hδ (by positivity : 0 < ε/4))
  refine ⟨V,p,δ,hδ,?_,fun i y hy hq w hw => ?_⟩
  · intro z hz
    obtain ⟨n,hn,hz⟩ := mem_iUnion₂.mp hz
    have ha := hV ⟨n,Nat.lt_succ_of_le hn⟩ z hz
    exact (pairL2_gauge _ _ _).trans ((le_div_iff₀' (by norm_num : (0:ℝ) < 4)).mp
      (ha.trans (min_le_right ..)))
  obtain ⟨n,hn,hw⟩ := hw
  exact hp V.pr (fun n z hz => (hV n z hz).trans (min_le_left ..)) i y hy hq
    ⟨n,Nat.lt_succ_of_le hn⟩ w hw

end QG.Approximation
