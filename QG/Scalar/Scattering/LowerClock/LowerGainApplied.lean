import QG.Scalar.Scattering.LowerClock.LowerGainProduct
import QG.Scalar.Scattering.LowerClock.LowerGainInsertDecay
import QG.Scalar.Scattering.LowerClock.LowerGainCarry

/-! The energy difference on the lower interval of the installed radial
product. The graph price is joint in the energy and the occupation of
the actual input. The output is the raw difference before applying the
radial factor in the signed closing integral. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields
open private rareReturn_cutoff_sup from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialFixedCount

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {f : Factors x}

/-- A strict portion of the energy loss pays for the high occupation
tail. The remaining portion pays for translating the insertion input
by the hard shift. -/
private theorem lowerGain_installed_weight (R : RadialProduct.Data p A f)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) (hrows : LowerOrdinaryRows p A)
    (hgain : LowerGainOrdinaryRows p A)
    (G : LowerClockGatedOperator p A R.ϑ R.bands (c.mass * R.M.B))
    (hB : 0 < c.mass * R.M.B) (hhalf : c.mass * R.M.B ≤ c.mass/2)
    (hR : R.low.shifts = hardShiftData c hB hhalf)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {loss : ℝ} (hloss : 0 < loss) (hloss' : loss < 1) (i ℓ : ℕ) :
    let B := c.mass * R.M.B
    let Y := R.low.apply
    let E := rareReturn_lowerWeight x B 1
    let W := rareReturn_lowerWeight x B (i : ℝ)
    ∃ C ≥ (0 : ℝ), ∀ {v z : x.H.E}, boundedEnergy x B v →
      Graph (((markedEnergyOccupation c.hbar).spectral S).mult
        (fun a => ((a.1^((i : ℝ)+3-loss)/(1+a.2)^ℓ : ℝ) : ℂ))) v z →
        ‖W (E (Y v) - Y (E v))‖ ≤ C * ‖z‖ := by
  intro B Y E W
  obtain ⟨δ,hδ,C,hC,hsmall⟩ := lowerGain_small_graph h g hr
  obtain ⟨D,hD,hcut⟩ := rareReturn_cutoff_sup R.ϑ
  obtain ⟨M,hM,hprice⟩ := lowerGain_band_price h g B
  have hs := occupationRadialCarrier_restScreen x R.ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ))))
  have hW (q : ℝ) (hq : 0 ≤ q) := lowerGain_insert_weight G h.ratio_eq h.mark_radius
    hrows g R.low.total hs R.low.insert R.low.lifted hD hcut hq hM hprice
  have ht : |(1 : ℝ)| ≤ 1 := by norm_num
  have henergy := lowerGain_insert_energy G h.ratio_eq h.mark_radius hrows hgain g
    R.low.total hs R.low.insert R.low.lifted hδ hC hsmall (half_pos hloss) (by linarith) i hW ht
  have hcount := lowerGain_insert_decay h g hr R.low G hrows hgain i
  obtain ⟨K,hK,hprop⟩ := hW i (Nat.cast_nonneg _)
  have hp : 0 < (i : ℝ)+3-loss := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hprod := lowerGain_product S hF hB hhalf (R.low.insert.run 1) i ℓ hp
    (show (i : ℝ)+3-loss < (i : ℝ)+3-loss/2 by linarith) (by linarith)
    ⟨K,hK,hprop 1 ht⟩ ⟨henergy,hcount⟩
  dsimp only [Y, LowerClock.Data.apply, LinearIsometryEquiv.trans_apply]
  rw [rareReturn_hardShift_flow_eq_of_data R.low hB hhalf hR]
  exact hprod

/-- The two estimates used together by the compensated closing clock.
The constants are common to the finite list of orders. The choice of
the denominator exponent is unrestricted. -/
def AppliedLowerGain (R : RadialProduct.Data p A f) (S : Sectors x.H)
    (loss : ℝ) (j ℓ : ℕ) : Prop :=
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
    (∀ i ≤ j, ∀ {v z : x.H.E},
      x.F.energy.P (Iio (c.mass*R.M.B)) v = v →
      Graph (x.F.energy.mult (fun e : ℝ => ((e^i : ℝ) : ℂ))) v z →
      ∃ w, Graph (x.F.energy.mult (fun e : ℝ => ((e^i : ℝ) : ℂ))) (f.radial v) w ∧
        ‖w‖ ≤ K₂*‖z‖) ∧
    ∀ {v : x.H.E}, x.F.energy.P (Iio (c.mass*R.M.B)) v = v →
      let Y := R.low.apply
      let T := coarseFreeEnergy x (c.mass*R.M.B/32)
      let k := Y.symm (T (Y v)) - T v
      ∀ i ≤ j, ∀ {u : x.H.E},
        Graph (((markedEnergyOccupation c.hbar).spectral S).mult
          (fun q => ((q.1^((i : ℝ)+3-loss)/(1+q.2)^ℓ : ℝ) : ℂ))) v u →
        ∃ z, Graph (x.F.energy.mult (fun e : ℝ => ((e^i : ℝ) : ℂ))) k z ∧ ‖z‖ ≤ K₁*‖u‖

theorem lowerGain_applied (R : RadialProduct.Data p A f)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) (hrows : LowerOrdinaryRows p A)
    (hgain : LowerGainOrdinaryRows p A)
    (G : LowerClockGatedOperator p A R.ϑ R.bands (c.mass * R.M.B))
    (hB : 0 < c.mass * R.M.B) (hhalf : c.mass * R.M.B ≤ c.mass/2)
    (hR : R.low.shifts = hardShiftData c hB hhalf)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {loss : ℝ} (hloss : 0 < loss) (hloss' : loss < 1) (j ℓ : ℕ) :
    AppliedLowerGain R S loss j ℓ := by
  obtain ⟨K,hK,hcarry⟩ := lowerGain_radial_carry R h g G hrows hB hhalf hR j
  choose C hC hprice using fun i => lowerGain_installed_weight R h g hr hrows hgain G
    hB hhalf hR S hF hloss hloss' i ℓ
  let L := ∑ i ∈ Finset.range (j+1), C i
  have hL : 0 ≤ L := Finset.sum_nonneg (fun i _ => hC i)
  refine ⟨K*L,K,mul_nonneg hK hL,hK,hcarry f.radial (by simp),?_⟩
  intro v hv Y T k i hi u hu
  let B := c.mass * R.M.B
  have hv' : boundedEnergy x B v := by
    have hcap : x.F.energy.P (Iic B) * x.F.energy.P (Iio B) = x.F.energy.P (Iio B) := by
      rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iio,
        inter_eq_right.mpr (fun _ he => mem_Iic.mpr (mem_Iio.mp he).le)]
    have he := DFunLike.congr_fun hcap v
    change x.F.energy.P (Iic B) (x.F.energy.P (Iio B) v) = x.F.energy.P (Iio B) v at he
    rwa [show x.F.energy.P (Iio B) v = v from hv] at he
  obtain ⟨hbelow,hgraph⟩ := lowerGain_output_graph R hB i hv
  obtain ⟨z,hz,hzn⟩ := hcarry f.radial.symm (by simp) i hi hbelow hgraph
  have hCi : C i ≤ L := Finset.single_le_sum (fun a _ => hC a) (Finset.mem_range_succ_iff.mpr hi)
  refine ⟨z, ?_, hzn.trans ?_⟩
  · rwa [f.radial.symm_apply_apply] at hz
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((hprice i hv' hu).trans (mul_le_mul_of_nonneg_right hCi (norm_nonneg _))) hK

end QG.Scalar.Scattering
