import QG.Approximation.FiniteNets.WordVariation

/-! Vary the input vector and all labels together on one finite list of lengths. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {A : Snapshot H}
    {x y : H.E} {p q n l : ℕ} {R ε C : ℝ} {K : Set Label} {u : List Pulse}

theorem WordPrices.near (a : WordPrices D l p n)
    (hs : Preserved (current D) (regularSet D.energy)) (hK : TotallyBounded (gauge l '' K))
    (hx : x ∈ regularSet D.energy) (he : 0 < ε) :
    ∃ q : ℕ, ∃ δ > 0, ∀ f : Label → Label,
      (∀ z ∈ K, dist (gauge l (f z)) (gauge l z) ≤ δ) →
      ∀ y ∈ regularSet D.energy, grade D.energy q (y-x) ≤ δ →
      ∀ w, Pack K n w → dist ((current D).act (w.map (Pulse.relabel f)) y)
        ((current D).act w x) ≤ ε := by
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  let T := max 0 R + 1
  have ht : 1 ≤ T := le_add_of_nonneg_left (le_max_left ..)
  obtain ⟨q,C,_,hC,hc⟩ := a.bound hs ht
  have hp := zero_lt_one.trans_le hC
  obtain ⟨δ,hδ,hd⟩ := a.vary hs ht hx (half_pos he)
  let η := min δ (min 1 (ε/2/C))
  have hη : 0 < η := lt_min hδ (lt_min one_pos (div_pos (half_pos he) hp))
  refine ⟨q,η,hη,fun f hf y hy hb w hw => ?_⟩
  have hz (z) (h : z ∈ K) : ‖gauge l z‖ ≤ max 0 R :=
    le_max_of_le_right (hR _ (mem_image_of_mem _ h))
  have hB : K ⊆ gaugeBall l T :=
    fun z h => (hz z h).trans (le_add_of_nonneg_right one_pos.le)
  have hm (z) (h : z ∈ K) : f z ∈ gaugeBall l T := by
    change ‖gauge l (f z)‖ ≤ max 0 R + 1
    rw [add_comm]
    exact (norm_le_norm_sub_add _ _).trans
      (add_le_add ((dist_eq_norm ..).symm.trans_le
        ((hf z h).trans ((min_le_right ..).trans (min_le_left ..)))) (hz z h))
  have ht' := hd K hB f hm (fun z h => (hf z h).trans (min_le_left ..)) w hw
  refine (dist_triangle _ _ _).trans ((add_le_add ?_ ht').trans_eq (add_halves _))
  rw [dist_eq_norm,Snapshot.act_sub hs hy hx]
  apply (le_grade D.positive (hs.act (reg_sub hy hx) _) p).trans
  exact (hc _ (reg_sub hy hx) _ (hw.change hm)).trans
    ((le_div_iff₀' hp).mp (hb.trans ((min_le_right ..).trans (min_le_right ..))))

theorem finite_prices {ι : Type} [Finite ι] {X : ι → Set Label} {r m : ι → ℕ}
    (hs : Preserved (current D) (regularSet D.energy))
    (h : ∀ i, WordPrices D (r i) 0 (m i)) (hX : ∀ i, TotallyBounded (gauge (r i) '' X i))
    {k : ℕ} {v : Fin k → H.E} (hv : ∀ i, v i ∈ regularSet D.energy) (he : 0 < ε) :
    ∃ q : ℕ, ∃ δ > 0, ∀ f : Label → Label,
      (∀ i, ∀ z ∈ X i, dist (gauge (r i) (f z)) (gauge (r i) z) ≤ δ) →
      ∀ a, ∀ y ∈ regularSet D.energy, grade D.energy q (y-v a) ≤ δ →
      ∀ i w, Pack (X i) (m i) w → dist ((current D).act (w.map (Pulse.relabel f)) y)
        ((current D).act w (v a)) ≤ ε := by
  choose t η hη ht using fun i a => (h i).near hs (hX i) (hv a) he
  obtain ⟨q,hq⟩ := (eventually_all.mpr fun i => eventually_all.mpr fun a =>
    eventually_ge_atTop (t i a)).exists
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hd⟩ := (hp.and (eventually_all.mpr fun i => eventually_all.mpr fun a =>
    (eventually_le_nhds (hη i a)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨q,δ,hδ,fun f hf a y hy hb i w hw =>
    ht i a f (fun z hz => (hf i z hz).trans (hd i a)) y hy
      ((grade_mono D.positive (reg_sub hy (hv a)) (hq i a)).trans (hb.trans (hd i a))) w hw⟩

end QG.Approximation
