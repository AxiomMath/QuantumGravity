import QG.Scalar.Scattering.Delay.DelayMeshUnitary
import QG.Scalar.Scattering.Delay.DelayPieceEnergyBand
import QG.Scalar.Scattering.Radial.OccupationRadialEnergyGraph

/-! Homogeneous energy powers on the actual logarithmic mesh. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay

variable {c : Constants} {x : Realized c} {M : UpperMesh}

open private Piece P correction correction_support correction_summable from QG.Scalar.Scattering.Delay.DelayMeshUnitary
open private delaySinglePieceSet from QG.Scalar.Scattering.Delay.DelayPieceProjection

/-- The exact momentum projection commutes with every physical energy graph,
since it multiplies the Cartesian waves by a scalar indicator on each sector. -/
theorem delayPna_map_energyGraph (d : Design c M) (n : ℕ) (a : ℤ) {f : ℝ → ℂ}
    (hf : Measurable f) {v w : x.H.E} (h : Graph (x.F.energy.mult f) v w) :
    Graph (x.F.energy.mult f) (Pna x d n a v) (Pna x d n a w) := by
  rw [fock_energy_graph_wave x.F hf] at h ⊢
  intro j
  filter_upwards [delayPna_wave x d n a v j, delayPna_wave x d n a w j, h j]
    with k hv hw he
  by_cases hk : k ∈ delaySinglePieceSet c d n a j <;> simp [hv, hw, he, Set.indicator, hk]

private def pieceBand (d : Design c M) (i : Piece) : Set ℝ :=
  Icc (delayPieceEnergyFloor c d.windows i.1 i.2) (delayPieceEnergyCap c d.windows i.1 i.2) ∩ Ioi 0

private theorem pieceBand_measurable (d : Design c M) (i : Piece) :
    MeasurableSet (pieceBand d i) := measurableSet_Icc.inter measurableSet_Ioi

private def ratioSymbol (d : Design c M) (i : Piece) (q : ℝ) : ℝ → ℂ :=
  (pieceBand d i).indicator
    (fun e => ((e / delayPieceEnergyFloor c d.windows i.1 i.2) ^ q : ℝ))

private def ratioBound (d : Design c M) (q : ℝ) : ℝ := (1 + d.windows.δ) ^ max q 0

private theorem ratioBound_nonneg (d : Design c M) (q : ℝ) : 0 ≤ ratioBound d q :=
  Real.rpow_nonneg (by linarith [d.windows.ratio.1]) _

private theorem ratioSymbol_bound (d : Design c M) (i : Piece) (q e : ℝ) :
    ‖ratioSymbol d i q e‖ ≤ ratioBound d q := by
  by_cases he : e ∈ pieceBand d i
  · have hpos : 0 < i.1 := by
      by_contra! hn
      have hz : i.1 = 0 := Nat.eq_zero_of_le_zero hn
      have hcap := he.1.2
      simp [delayPieceEnergyCap, hz] at hcap
      exact (not_lt_of_ge hcap) he.2
    let L := delayPieceEnergyFloor c d.windows i.1 i.2
    have hL : 0 < L := delayPieceEnergyFloor_pos c d.windows hpos i.2
    have hlo : 1 ≤ e / L := (le_div_iff₀ hL).mpr (by simpa only [one_mul] using he.1.1)
    have hhi : e / L ≤ 1 + d.windows.δ := by
      apply (div_le_iff₀ hL).mpr
      change e ≤ (1 + d.windows.δ) * delayPieceEnergyFloor c d.windows i.1 i.2
      rw [← delayPieceEnergyCap_eq_ratio]
      exact he.1.2
    rw [ratioSymbol, indicator_of_mem he, Complex.norm_real]
    change ‖(e / L) ^ q‖ ≤ ratioBound d q
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hlo) _)]
    exact (Real.rpow_le_rpow_of_exponent_le hlo (le_max_left q 0)).trans
      (Real.rpow_le_rpow (zero_le_one.trans hlo) hhi (le_max_right q 0))
  · simpa only [ratioSymbol, indicator_of_notMem he, norm_zero] using ratioBound_nonneg d q

private theorem ratioSymbol_boundedBorel (d : Design c M) (i : Piece) (q : ℝ) :
    IsBoundedBorel (ratioSymbol d i q) := by
  refine ⟨?_, ratioBound d q, ratioSymbol_bound d i q⟩
  unfold ratioSymbol
  apply Measurable.indicator _ (pieceBand_measurable d i)
  fun_prop

private def pieceRatio (d : Design c M) (i : Piece) (q : ℝ) : Op x.H :=
  x.F.energy.bounded (ratioSymbol d i q)

private theorem pieceRatio_bound (d : Design c M) (i : Piece) (q : ℝ) (v : x.H.E) :
    ‖pieceRatio d i q v‖ ≤ ratioBound d q * ‖v‖ :=
  (pieceRatio d i q).le_of_opNorm_le
    (boundedNorm x.F.energy (ratioSymbol_boundedBorel d i q) (ratioBound_nonneg d q)
      (ratioSymbol_bound d i q)) v

private theorem delayPna_zero_count (d : Design c M) (i : Piece) (hi : i.1 = 0)
    (v : x.H.E) : P (x := x) d i v = 0 := by
  apply wave_extensionality x.F
  intro m
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hz : x.F.wave m (0 : x.H.E) =ᵐ[volume] 0 := by
    simpa [S] using S.wave_smul m 0 v
  filter_upwards [delayPna_wave x d i.1 i.2 v m, hz] with k hk h0
  have h : k ∉ delaySinglePieceSet c d i.1 i.2 m := by
    by_cases hm : i.1 = m
    · subst m
      simp only [delaySinglePieceSet, dite_true]
      intro hs
      have hcount : 5 ≤ i.1 := hs.1.1
      omega
    · simp [delaySinglePieceSet, hm]
  rw [hk, Set.indicator_of_notMem h, h0]
  rfl

private theorem pieceBand_projection (d : Design c M) (i : Piece) (v : x.H.E) :
    x.F.energy.P (pieceBand d i) (P d i v) = P d i v := by
  by_cases hn : 0 < i.1
  · have hp := delayPieceEnergyFloor_pos c d.windows hn i.2
    have he : pieceBand d i =
        Icc (delayPieceEnergyFloor c d.windows i.1 i.2)
          (delayPieceEnergyCap c d.windows i.1 i.2) := by
      apply inter_eq_left.mpr
      intro e h
      exact hp.trans_le h.1
    rw [he]
    exact delayPna_energyBand x d i.1 i.2 v
  · have hi : i.1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hn)
    rw [delayPna_zero_count d i hi, map_zero]

private theorem pieceRatio_inverse (d : Design c M) (i : Piece) (q : ℝ) (v : x.H.E) :
    pieceRatio d i (-q) (pieceRatio d i q (P d i v)) = P d i v := by
  have hm : ratioSymbol d i (-q) * ratioSymbol d i q = ind (pieceBand d i) := by
    funext e
    by_cases he : e ∈ pieceBand d i
    · have hpos : 0 < i.1 := by
        by_contra! hn
        have hz : i.1 = 0 := Nat.eq_zero_of_le_zero hn
        have hcap := he.1.2
        simp [delayPieceEnergyCap, hz] at hcap
        exact (not_lt_of_ge hcap) he.2
      have hp := div_pos he.2 (delayPieceEnergyFloor_pos c d.windows hpos i.2)
      simp only [Pi.mul_apply, ratioSymbol, indicator_of_mem he, ← Complex.ofReal_mul,
        ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, ind, Pi.one_apply]
    · simp [ratioSymbol, Set.indicator, ind, he]
  change x.F.energy.bounded (ratioSymbol d i (-q))
    (x.F.energy.bounded (ratioSymbol d i q) (P d i v)) = _
  rw [boundedMul x.F.energy (ratioSymbol_boundedBorel d i (-q))
    (ratioSymbol_boundedBorel d i q), hm, boundedInd x.F.energy (pieceBand_measurable d i)]
  exact pieceBand_projection d i v

private theorem pieceRatio_support (d : Design c M) (i : Piece) (q : ℝ) (v : x.H.E) :
    P d i (pieceRatio d i q v) = pieceRatio d i q (P d i v) := by
  exact Spectral.graphUnique
    (delayPna_map_energyGraph d i.1 i.2 (ratioSymbol_boundedBorel d i q).1
      (Spectral.graphBounded x.F.energy (ratioSymbol_boundedBorel d i q) v))
    (Spectral.graphBounded x.F.energy (ratioSymbol_boundedBorel d i q) (P d i v))

private theorem pieceRatio_energyGraph (d : Design c M) (i : Piece) (q : ℝ) (v : x.H.E) :
    Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (P d i v)
      (((delayPieceEnergyFloor c d.windows i.1 i.2 ^ q : ℝ) : ℂ) • pieceRatio d i q (P d i v)) := by
  let E := x.F.energy
  let L := delayPieceEnergyFloor c d.windows i.1 i.2
  let S := pieceBand d i
  change Graph (E.mult (radialFockEnergySymbol 0 q)) (P d i v)
    (((L ^ q : ℝ) : ℂ) • pieceRatio d i q (P d i v))
  have heq : radialFockEnergySymbol 0 q * ind S = ((L ^ q : ℝ) : ℂ) • ratioSymbol d i q := by
    funext e
    by_cases he : e ∈ S
    · have hpos : 0 < i.1 := by
        by_contra! hn
        have hz : i.1 = 0 := Nat.eq_zero_of_le_zero hn
        have hcap := he.1.2
        simp [delayPieceEnergyCap, hz] at hcap
        exact (not_lt_of_ge hcap) he.2
      have hL : 0 < L := delayPieceEnergyFloor_pos c d.windows hpos i.2
      have hLn : L ^ q ≠ 0 := (Real.rpow_pos_of_pos hL q).ne'
      have he0 : 0 < e := he.2
      simp only [Pi.mul_apply, radialFockEnergySymbol, zero_add, ind, indicator_of_mem he,
        Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul, ratioSymbol,
        indicator_of_mem (show e ∈ pieceBand d i from he), ← Complex.ofReal_mul]
      change ((e ^ q : ℝ) : ℂ) = ((L ^ q * (e / L) ^ q : ℝ) : ℂ)
      rw [Real.div_rpow he0.le hL.le, mul_comm (L ^ q), div_mul_cancel₀ _ hLn]
    · simp [S, ratioSymbol, Set.indicator, ind, he]
  have hq := ratioSymbol_boundedBorel d i q
  have hh := Spectral.graphSmul hq.1 (Spectral.graphBounded E hq (P d i v)) ((L ^ q : ℝ) : ℂ)
  rw [← heq] at hh
  have hS := pieceBand_measurable d i
  have hP := Spectral.graphBounded E (indBB hS) (P d i v)
  rw [boundedInd E hS, pieceBand_projection] at hP
  apply (Spectral.graphProduct (indBB hS).1 (radialFockEnergySymbol_measurable 0 q) hP).mpr
  exact hh

private def graphCorrection (d : Design c M) (U : Piece → Op x.H) (q : ℝ)
    (w : x.H.E) (i : Piece) : x.H.E :=
  pieceRatio d i q (correction U i (pieceRatio d i (-q) (P d i w)))

private theorem graphCorrection_support (d : Design c M) (U : Piece → Op x.H)
    (hP : ∀ i, P (x := x) d i * U i = U i * P d i ∧ (1 - P d i) * U i = 1 - P d i)
    (q : ℝ) (w : x.H.E) (i : Piece) :
    P d i (graphCorrection d U q w i) = graphCorrection d U q w i := by
  rw [graphCorrection, pieceRatio_support]
  have h (y : x.H.E) : P d i (correction U i y) = correction U i y :=
    DFunLike.congr_fun (correction_support d U hP i).1 y
  rw [h]

private theorem graphCorrection_graph (d : Design c M) (U : Piece → Op x.H)
    (hP : ∀ i, P (x := x) d i * U i = U i * P d i ∧ (1 - P d i) * U i = 1 - P d i)
    (q : ℝ) {v w : x.H.E}
    (hw : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v w) (i : Piece) :
    Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (correction U i v)
      (graphCorrection d U q w i) := by
  let L := delayPieceEnergyFloor c d.windows i.1 i.2
  have hp := delayPna_map_energyGraph d i.1 i.2 (radialFockEnergySymbol_measurable 0 q) hw
  have hy : P d i w = ((L ^ q : ℝ) : ℂ) • pieceRatio d i q (P d i v) :=
    Spectral.graphUnique hp (pieceRatio_energyGraph d i q v)
  have hz := congrArg (pieceRatio (x := x) d i (-q)) hy
  rw [map_smul, pieceRatio_inverse] at hz
  have hh : P d i (correction U i v) = correction U i v :=
    DFunLike.congr_fun (correction_support d U hP i).1 v
  have hs : correction U i (P d i v) = correction U i v :=
    DFunLike.congr_fun (correction_support d U hP i).2 v
  have hg := pieceRatio_energyGraph d i q (correction U i v)
  rw [hh] at hg
  rw [graphCorrection, hz, map_smul, map_smul, hs]
  exact hg

private theorem graphCorrection_norm_le (d : Design c M) (U : Piece → Op x.H)
    (hU : ∀ i, U i ∈ unitary (Op x.H)) (q : ℝ) (w : x.H.E) (i : Piece) :
    ‖graphCorrection d U q w i‖ ≤
      (ratioBound d q * (2 * ratioBound d (-q))) * ‖P d i w‖ := by
  let y := pieceRatio d i (-q) (P d i w)
  have h : ‖correction U i y‖ ≤ 2 * ‖y‖ := by
    change ‖U i y - y‖ ≤ _
    simpa only [(U i).norm_map_of_mem_unitary (hU i), two_mul] using norm_sub_le (U i y) y
  calc
    _ ≤ ratioBound d q * ‖correction U i y‖ := pieceRatio_bound d i q _
    _ ≤ ratioBound d q * (2 * ‖y‖) := mul_le_mul_of_nonneg_left h (ratioBound_nonneg d q)
    _ ≤ ratioBound d q * (2 * (ratioBound d (-q) * ‖P d i w‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pieceRatio_bound d i (-q) _) (by norm_num))
        (ratioBound_nonneg d q)
    _ = _ := by ring

private theorem graphCorrection_summable (d : Design c M) (U : Piece → Op x.H)
    (hU : ∀ i, U i ∈ unitary (Op x.H))
    (hP : ∀ i, P (x := x) d i * U i = U i * P d i ∧ (1 - P d i) * U i = 1 - P d i)
    (q : ℝ) (w : x.H.E) : Summable (graphCorrection d U q w) := by
  let C := ratioBound d q * (2 * ratioBound d (-q))
  have hbound (i : Piece) : ‖graphCorrection d U q w i‖ ^ 2 ≤ C ^ 2 * ‖P d i w‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (graphCorrection_norm_le d U hU q w i) 2
    simpa only [C, mul_pow] using h
  have hs := Summable.of_nonneg_of_le (fun i => sq_nonneg ‖graphCorrection d U q w i‖) hbound
    ((delayPiece_norm_sq_summable x d w).mul_left (C ^ 2))
  exact (delayPiece_hasSum_normSq x d (graphCorrection_support d U hP q w) hs).1.summable

/-- A unitary assembled on the exact energy-ratio pieces preserves every
homogeneous energy graph. The graph image is the original homogeneous
energy vector plus the orthogonal series of weighted corrections. -/
theorem delayMeshIsometry_homogeneousGraph (d : Design c M) (U : Piece → Op x.H)
    (hU : ∀ i, U i ∈ unitary (Op x.H))
    (hP : ∀ i, P (x := x) d i * U i = U i * P d i ∧ (1 - P d i) * U i = 1 - P d i)
    (q : ℝ) {v w : x.H.E}
    (hw : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v w) :
    Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (delayMeshIsometry d U hU hP v)
      (w + ∑' i, graphCorrection d U q w i) := by
  let G := x.F.energy.mult (radialFockEnergySymbol 0 q)
  have hc : G.IsClosed := Spectral.multClosed x.F.energy (radialFockEnergySymbol_measurable 0 q)
  have he (s : Finset Piece) :
      (∑ i ∈ s, correction U i v, ∑ i ∈ s, graphCorrection d U q w i) ∈ G.graph := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change (0 : x.H.E × x.H.E) ∈ G.graph
      exact G.graph.zero_mem
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact G.graph.add_mem (graphMem.mp (graphCorrection_graph d U hP q hw i)) ih
  have hsum := (correction_summable d U hU hP v).hasSum.prodMk_nhds
    (graphCorrection_summable d U hU hP q w).hasSum
  have hclose := hc.mem_of_tendsto hsum (Eventually.of_forall he)
  exact graphMem.mpr (G.graph.add_mem (graphMem.mp hw) hclose)

open Canonical.LogMass
open private circleMeshPiece from QG.Scalar.Scattering.Delay.DelayMeshUnitary

/-- The full circle evolution acts on the domain of every real homogeneous
power of the physical free energy. -/
theorem delayCircleMesh_homogeneousGraph (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (s q : ℝ) {v w : x.H.E}
    (hw : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v w) :
    ∃ y, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (delayCircleMesh p A d ϑ s v) y :=
  ⟨_, delayMeshIsometry_homogeneousGraph d (circleMeshPiece p A d ϑ s)
    (fun i => delayCircleEvolution_unitary p A d ϑ i.1 i.2 s)
    (fun i => delayCircleEvolution_piece p A d ϑ i.1 i.2 s) q hw⟩

/-- Strong convergence on each piece gives convergence of the full mesh in
every real homogeneous energy graph, using the common energy ratio. -/
theorem delayMeshIsometry_homogeneous_tendsto (d : Design c M) {l : Filter ℝ}
    (U : ℝ → Piece → Op x.H) (V : Piece → Op x.H)
    (hU : ∀ t i, U t i ∈ unitary (Op x.H)) (hV : ∀ i, V i ∈ unitary (Op x.H))
    (hP : ∀ t i, P (x := x) d i * U t i = U t i * P d i ∧
      (1 - P d i) * U t i = 1 - P d i)
    (hQ : ∀ i, P d i * V i = V i * P d i ∧ (1 - P d i) * V i = 1 - P d i)
    (q : ℝ) {v w : x.H.E}
    (hw : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v w)
    (hlim : ∀ i (y : x.H.E), Tendsto (fun t => U t i y) l (𝓝 (V i y))) :
    ∃ y : ℝ → x.H.E, (∀ t, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q))
      (delayMeshIsometry d (U t) (hU t) (hP t) v - delayMeshIsometry d V hV hQ v) (y t)) ∧
      Tendsto y l (𝓝 0) := by
  let f (t : ℝ) (i : Piece) := graphCorrection d (U t) q w i - graphCorrection d V q w i
  let C := ratioBound d q * (2 * ratioBound d (-q))
  have hf (t : ℝ) (i : Piece) : P d i (f t i) = f t i := by
    dsimp only [f]
    rw [map_sub, graphCorrection_support d (U t) (hP t), graphCorrection_support d V hQ]
  have hb (t : ℝ) (i : Piece) : ‖f t i‖ ^ 2 ≤ (2 * C)^2 * ‖P d i w‖ ^ 2 := by
    have h := (norm_sub_le (graphCorrection d (U t) q w i) (graphCorrection d V q w i)).trans
      (add_le_add (graphCorrection_norm_le d (U t) (hU t) q w i)
        (graphCorrection_norm_le d V hV q w i))
    rw [← two_mul, ← mul_assoc] at h
    simpa only [f, C, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
  have hl (i : Piece) : Tendsto (fun t => f t i) l (𝓝 0) := by
    let y := pieceRatio d i (-q) (P d i w)
    have h := (hlim i y).sub (tendsto_const_nhds (x := V i y))
    rw [sub_self] at h
    have ht := ((pieceRatio (x := x) d i q).continuous.tendsto 0).comp h
    rw [map_zero] at ht
    refine ht.congr fun t => ?_
    change pieceRatio d i q (U t i y - V i y) =
      pieceRatio d i q (U t i y - y) - pieceRatio d i q (V i y - y)
    simp only [map_sub]
    abel
  refine ⟨fun t => ∑' i, f t i, ?_,
    delayPiece_sum_tendsto x d hf ((delayPiece_norm_sq_summable x d w).mul_left ((2 * C)^2)) hb hl⟩
  intro t
  let G := x.F.energy.mult (radialFockEnergySymbol 0 q)
  have hUt := delayMeshIsometry_homogeneousGraph d (U t) (hU t) (hP t) q hw
  have hVt := delayMeshIsometry_homogeneousGraph d V hV hQ q hw
  have h := graphMem.mpr (G.graph.sub_mem (graphMem.mp hUt) (graphMem.mp hVt))
  change Graph G (delayMeshIsometry d (U t) (hU t) (hP t) v -
    delayMeshIsometry d V hV hQ v)
    ((w + ∑' i, graphCorrection d (U t) q w i) - (w + ∑' i, graphCorrection d V q w i)) at h
  rw [add_sub_add_left_eq_sub, ← (graphCorrection_summable d (U t) (hU t) (hP t) q w).tsum_sub
    (graphCorrection_summable d V hV hQ q w)] at h
  exact h

end QG.Scalar.Scattering
