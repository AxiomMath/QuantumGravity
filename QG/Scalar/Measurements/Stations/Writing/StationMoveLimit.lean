import QG.Scalar.Measurements.Stations.Writing.StationMoveFrames
import QG.Scalar.Measurements.Stations.Writing.StationMoveLines
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticGraph

/-! Strong convergence of the Weyl identifications for converging finite frames. -/

noncomputable section

open Filter
open scoped Classical Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical.StationFlags
open QG.Canonical.CompactModes (numberGraph)
open QG.Scalar.Laboratory (faceOneDate_metaplecticFactor)
open QG.Scalar.Evaporation.TerminalQuadraticGraph (numberCut numberCut_tendsto)
open private numberCut_sector from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticGraph

set_option autoImplicit false

private theorem stationMove_numberCut_graph {c : Constants} (x : Realized c) (m : ℕ)
    (v : x.H.E) : ∃ G, numberGraph x (numberCut x m v) G := by
  let weight (k : ℕ) := (1 + (k : ℝ))^3 * ‖x.F.number.P {(k : ℝ)} (numberCut x m v)‖^2
  let mass := ∑ k ∈ Finset.range (m + 1), weight k
  have hMass : 0 ≤ mass := Finset.sum_nonneg fun k _ => by dsimp only [weight]; positivity
  have hZero (k : ℕ) (hk : k ∉ Finset.range (m + 1)) : weight k = 0 := by
    have hk' : ¬ k ≤ m := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
    simp only [weight, numberCut_sector, hk', ite_false, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero]
  refine ⟨Real.sqrt mass, Real.sqrt_nonneg _, ?_⟩
  rw [Real.sq_sqrt hMass]
  exact hasSum_sum_of_ne_finset_zero hZero

theorem stationMoveLimit {ι α : Type} [Fintype ι] {l : Filter α} {c : Constants}
    (x : Realized c) (f : AxisIndex ι → Amp) (g : α → AxisIndex ι → Amp)
    (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    (hg : ∀ᶠ a in l, Shift (fun i => g a (i,false)) (fun i => g a (i,true)))
    (hd : ∀ j, Tendsto (fun a => normAmp (g a j - f j)) l (𝓝 0)) :
    ∃ U : α → Unitary x.H x.H, (∀ᶠ a in l, ∀ j (t : ℝ) v,
      U a (x.F.D (t • f j) v) = x.F.D (t • g a j) (U a v)) ∧
      ∀ v, Tendsto (fun a => U a v) l (𝓝 v) := by
  let M := ∑ j : AxisIndex ι, normAmp (f j)
  let η (a : α) := ∑ j : AxisIndex ι, normAmp (g a j - f j)
  let n : ℝ := Fintype.card ι
  let T := 1 + 4 * n * M
  let d (a : α) := 4 * n * η a
  let b (a : α) := faceOneDate_metaplecticFactor * T^5 * d a
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hη (a : α) : 0 ≤ η a := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hF (j : AxisIndex ι) : normAmp (f j) ≤ M :=
    Finset.single_le_sum (f := fun k => normAmp (f k))
      (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ j)
  have hG (a : α) (j : AxisIndex ι) : normAmp (g a j - f j) ≤ η a :=
    Finset.single_le_sum (f := fun k => normAmp (g a k - f k))
      (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ j)
  have hηLim : Tendsto η l (𝓝 0) := by
    simpa only [η, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun j _ => hd j
  have hdLim : Tendsto d l (𝓝 0) := by
    simpa only [d, mul_zero] using hηLim.const_mul (4 * n)
  have hbLim : Tendsto b l (𝓝 0) := by
    simpa only [b, mul_zero] using hdLim.const_mul (faceOneDate_metaplecticFactor * T^5)
  have hSmallLim : Tendsto (fun a => 3 * T * d a) l (𝓝 0) := by
    simpa only [mul_zero] using hdLim.const_mul (3 * T)
  let Good (a : α) := Shift (fun i => g a (i,false)) (fun i => g a (i,true)) ∧
    3 * T * d a ≤ 1/2 ∧ b a ≤ Real.log (3/2)
  have hGood : ∀ᶠ a in l, Good a := by
    filter_upwards [hg, hSmallLim.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2),
      hbLim.eventually_lt_const (Real.log_pos (by norm_num : (1 : ℝ) < 3/2))] with a ha hs hb
    exact ⟨ha, hs.le, hb.le⟩
  have hChoose (a : α) : ∃ U : Unitary x.H x.H, Good a →
      (∀ j (t : ℝ) v, U (x.F.D (t • f j) v) = x.F.D (t • g a j) (U v)) ∧
      ∀ v G, numberGraph x v G → ‖U v - v‖ ≤ ((56*n+2112*n^2)*b a)*G := by
    by_cases ha : Good a
    · obtain ⟨V, hRows, hGraph⟩ := stationMoveFrames x
        (fun i => f (i,false)) (fun i => f (i,true))
        (fun i => g a (i,false)) (fun i => g a (i,true))
        hf ha.1 hM (hη a) (fun i => ⟨hF (i,false), hF (i,true)⟩)
        (fun i => ⟨hG a (i,false), hG a (i,true)⟩) ha.2.1 ha.2.2
      exact ⟨V, fun _ => ⟨stationMoveLines f (g a) V hRows, fun v G hv => (hGraph v G hv).1⟩⟩
    · exact ⟨LinearIsometryEquiv.refl ℂ _, fun h => (ha h).elim⟩
  choose U hU using hChoose
  refine ⟨U, hGood.mono (fun a ha => (hU a ha).1), ?_⟩
  intro v
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp (numberCut_tendsto x v) (ε / 3) (by positivity)).exists
  let v₀ := numberCut x m v
  have hApprox : dist v₀ v < ε / 3 := hm
  obtain ⟨G, hGraph⟩ := stationMove_numberCut_graph x m v
  have hRate : Tendsto (fun a => ((56*n+2112*n^2)*b a)*G) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hbLim.const_mul (56*n+2112*n^2)).mul_const G
  filter_upwards [hGood, hRate.eventually_lt_const (by positivity : 0 < ε / 3)] with a ha hSmall
  have hMove : ‖U a v₀ - v₀‖ ≤ ((56*n+2112*n^2)*b a)*G :=
    (hU a ha).2 v₀ G hGraph
  calc
    dist (U a v) v ≤ dist (U a v) (U a v₀) + (dist (U a v₀) v₀ + dist v₀ v) :=
      (dist_triangle _ _ _).trans (add_le_add_right (dist_triangle _ v₀ _) _)
    _ = dist v₀ v + (‖U a v₀ - v₀‖ + dist v₀ v) := by
      rw [(U a).dist_map, dist_comm v v₀, dist_eq_norm (U a v₀) v₀]
    _ < ε := by linarith only [hApprox, hMove, hSmall]

end QG.Scalar.Measurements.Stations
