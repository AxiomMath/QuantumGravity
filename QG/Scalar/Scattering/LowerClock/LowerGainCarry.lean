import QG.Scalar.Scattering.LowerClock.LowerGainInsertionWeight
import QG.Scalar.Scattering.LowerClock.LowerGainPrices
import QG.Scalar.Scattering.Delay.StarStripKernel
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialReduction
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialProductWeight

/-! Both signed radial maps preserve homogeneous weights below the first edge. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Fields Canonical QG.Spectral

open private rareReturn_shift_weight_registered from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialProductWeight
open private rareReturn_group_symm from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialWeightedFlow

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {f : Factors x}

/-- Below the first edge, the radial map and its inverse both preserve all
homogeneous integer energy graphs through a prescribed finite order. -/
theorem lowerGain_radial_carry (R : RadialProduct.Data p A f)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (G : LowerClockGatedOperator p A R.ϑ R.bands (c.mass * R.M.B))
    (hrows : LowerOrdinaryRows p A) (hB : 0 < c.mass * R.M.B)
    (hhalf : c.mass * R.M.B ≤ c.mass/2) (hR : R.low.shifts = hardShiftData c hB hhalf) :
    ∀ j : ℕ, ∃ C ≥ (0 : ℝ), ∀ U ∈ [f.radial, f.radial.symm], ∀ i ≤ j,
      ∀ {v z : x.H.E}, x.F.energy.P (Iio (c.mass * R.M.B)) v = v →
        Graph (x.F.energy.mult (fun e : ℝ => ((e^i : ℝ) : ℂ))) v z →
          ∃ w, Graph (x.F.energy.mult (fun e : ℝ => ((e^i : ℝ) : ℂ))) (U v) w ∧
            ‖w‖ ≤ C * ‖z‖ := by
  let B := c.mass * R.M.B
  obtain ⟨D, _, hD, _, _, hcut, _⟩ := radialCutoff_bounds R.ϑ
  obtain ⟨M, hM, hprice⟩ := lowerGain_band_price h g B
  let hscreen := occupationRadialCarrier_restScreen x R.ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ))))
  have hone (i : ℕ) : ∃ C ≥ (0 : ℝ), ∀ U ∈ [f.radial, f.radial.symm],
      ∀ {v z : x.H.E}, x.F.energy.P (Iio B) v = v →
        Graph (x.F.energy.mult (fun e : ℝ => ((e^i : ℝ) : ℂ))) v z →
          ∃ w, Graph (x.F.energy.mult (fun e : ℝ => ((e^i : ℝ) : ℂ))) (U v) w ∧
            ‖w‖ ≤ C * ‖z‖ := by
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst i
      have hsym : (fun e : ℝ => ((e^0 : ℝ) : ℂ)) = (1 : ℝ → ℂ) := by
        funext e
        simp
      refine ⟨1, zero_le_one, ?_⟩
      intro U _ v z _ hz
      rw [hsym] at hz ⊢
      rw [graphUnique hz (graphOne x.F.energy v), one_mul]
      exact ⟨U v, graphOne x.F.energy (U v), (U.norm_map v).le⟩
    let q : ℝ := (i : ℝ)
    have hq : 0 < q := Nat.cast_pos.mpr hi
    obtain ⟨K, hK, hW⟩ := lowerGain_insert_weight G h.ratio_eq h.mark_radius hrows g
      R.low.total hscreen R.low.insert R.low.lifted hD hcut hq.le hM hprice
    let L := Real.exp ((2 : ℝ)^q * ‖hardShiftGatedSkew (x := x) hB hhalf‖)
    have hL : 0 ≤ L := Real.exp_nonneg _
    have hsym : radialFockEnergySymbol 0 q = (fun e : ℝ => ((e^i : ℝ) : ℂ)) := by
      funext e
      simp only [q, radialFockEnergySymbol, zero_add, Real.rpow_natCast]
    have hinsert {t : ℝ} (ht : |t| ≤ 1) {v z : x.H.E}
        (hz : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v z) :
        ∃ w, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (R.low.insert.run t v) w ∧
          ‖w‖ ≤ (K+2) * ‖z‖ :=
      rareReturn_lowerClock_splice_preserves_homogeneous G h.ratio_eq h.mark_radius hrows g
        R.low.total R.low.insert R.low.lifted hq.le hK hW ht hz
    have hshift {t : ℝ} (ht : |t| ≤ 1) {v z : x.H.E}
        (hz : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v z) :
        ∃ w, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (R.low.shift.run t v) w ∧
          ‖w‖ ≤ L * ‖z‖ :=
      rareReturn_shift_weight_registered R.low hB hhalf hR hq ht hz
    refine ⟨(K+2)*L, by positivity, ?_⟩
    intro U hU v z hv hz
    rw [← hsym] at hz ⊢
    rcases List.mem_cons.mp hU with rfl | hU
    · obtain ⟨y, hy, hyn⟩ := hshift (by norm_num : |(1 : ℝ)| ≤ 1) hz
      obtain ⟨w, hw, hwn⟩ := hinsert (by norm_num : |(1 : ℝ)| ≤ 1) hy
      refine ⟨w, ?_, (hwn.trans (mul_le_mul_of_nonneg_left hyn (by positivity))).trans_eq (by ring)⟩
      rw [rareReturn_radial_eq_lower R hv]
      exact hw
    · have hU' : U = f.radial.symm := List.mem_singleton.mp hU
      obtain ⟨y, hy, hyn⟩ := hinsert (by norm_num : |(-1 : ℝ)| ≤ 1) hz
      obtain ⟨w, hw, hwn⟩ := hshift (by norm_num : |(-1 : ℝ)| ≤ 1) hy
      refine ⟨w, ?_, (hwn.trans (mul_le_mul_of_nonneg_left hyn hL)).trans_eq (by ring)⟩
      rw [hU', rareReturn_radial_symm_eq_lower R hv]
      change Graph (x.F.energy.mult (radialFockEnergySymbol 0 q))
        ((R.low.shift.run 1).symm ((R.low.insert.run 1).symm v)) w
      rw [rareReturn_group_symm, rareReturn_group_symm]
      exact hw
  choose C hC hcarry using hone
  intro j
  refine ⟨∑ i ∈ Finset.range (j+1), C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  intro U hU i hi v z hv hz
  obtain ⟨w, hw, hwn⟩ := hcarry i U hU hv hz
  have hbound : C i ≤ ∑ k ∈ Finset.range (j+1), C k :=
    Finset.single_le_sum (fun k _ => hC k) (Finset.mem_range_succ_iff.mpr hi)
  exact ⟨w, hw, hwn.trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))⟩

end QG.Scalar.Scattering
