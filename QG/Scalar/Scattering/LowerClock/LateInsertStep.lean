import QG.Scalar.Scattering.LowerClock.LateCompression
import QG.Scalar.Scattering.LowerClock.LateHighTail
import QG.Scalar.Scattering.LowerClock.LateSpliceCut
import QG.Scalar.Scattering.LowerClock.LowerGainAdjusted
import QG.Scalar.Scattering.LowerClock.LowerClockDataEnds
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceColumn

/-! One derivative of the prescribed insertion on a low-energy count band.
The same angular gate may be used at all steps of a finite expansion. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass Fields

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ}

/-- At arbitrary precision the count-projected derivative is the finite
compression at any threshold above the expanded energy support. -/
theorem late_insert_step (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (core : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hgain : LowerGainOrdinaryRows p A) (hprice : LateOrdinaryRows p A) (N k : ℕ) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ {b : ℝ}, Real.exp 1 * h < b →
      ∀ G' : LowerClockGatedOperator p A ϑ d b, ∀ u : x.H.E,
        boundedEnergy x h u → finiteCount x N u →
        let V := lateCompression G' (N+(k+2)) u
        boundedEnergy x (Real.exp 1 * h) V ∧ finiteCount x (N+(k+2)) V ∧
          ‖V‖ ≤ D * h * ‖u‖ ∧
          ∃ y, HasDerivAt (fun s => L.insert.run s u) y 0 ∧ ‖y - V‖ ≤ D * h^k * ‖u‖ := by
  obtain ⟨G⟩ := hp.gated
  obtain ⟨η,hη,K,hK,htail⟩ := late_high_tail G core.ratio_eq core.mark_radius hp.rows hprice N k
  obtain ⟨C,hC,hcut⟩ := late_splice_cut core hp.ordinary g L.total G k
  obtain ⟨ε,hε,M,hM,hsize⟩ := lowerGain_adjusted_uniform G core.ratio_eq core.mark_radius
    hp.rows hgain (ρ := 1/2) (by norm_num) (by norm_num)
  let m := N+(k+2)
  let r := Real.exp 1
  have hr := Real.exp_pos (1 : ℝ)
  let R := c.mass * Real.exp (-((m:ℝ)^2))
  have hR : 0 < R := mul_pos (planck_pos c) (Real.exp_pos _)
  refine ⟨max M (C+K),le_max_of_le_left hM,?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos,Ioo_mem_nhdsGT hε,Ioo_mem_nhdsGT hη,
    Ioo_mem_nhdsGT (div_pos G.energy.1 hr),Ioo_mem_nhdsGT (div_pos hR hr),
    Ioo_mem_nhdsGT (div_pos one_pos (mul_pos (vertex_pos c) hr))]
    with h hh he ht hB hR' hv
  intro b hb G' u hu hN V
  let z : collisionCoreSubmodule x := ⟨u,N,h,hu,hN⟩
  have hNm : finiteCount x m u := finiteCount_mono (Nat.le_add_right _ _) hN
  have hg : r * h < B := (mul_comm _ _).trans_lt ((lt_div_iff₀ hr).mp hB.2)
  have hgate : r * h ≤ R := (mul_comm _ _).trans_le ((lt_div_iff₀ hr).mp hR'.2).le
  have hs : c.vertex * (r * h) ≤ 1 := by
    rw [← mul_assoc,mul_comm]
    exact ((lt_div_iff₀ (mul_pos (vertex_pos c) hr)).mp hv.2).le
  refine ⟨lateCompression_energy G' hu hNm,lateCompression_count G' m u,?_,
    lowerClock_spliceAction g L.total G z,rareReturn_lowerClock_insert_derivative G
      core.ratio_eq core.mark_radius hp.rows g L.total L.insert L.lifted z,?_⟩
  · have hpow : h^((2:ℝ)-1/2) ≤ h :=
      (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2.le (by norm_num : (1:ℝ) ≤ 2-1/2)).trans_eq
        (Real.rpow_one _)
    have heq : G'.op u = G.op u :=
      (rareReturn_adjusted_eq_lowerThreshold G G' hh.1.le hg hb z hu).symm
    dsimp only [V]
    rw [lateCompression_apply G' hNm,heq]
    exact ((Recognition.fromSpectral x.F.number).toEvents.contract measurableSet_Iic _).trans
      ((hsize ⟨hh.1,he.2.le⟩ _ hu).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left _ _) hpow (by positivity [hh.1]) (le_max_of_le_left hM))
        (norm_nonneg _)))
  · have herr := hcut hh.1 hs N z hu hN K hK (htail ⟨hh.1,ht.2.le⟩ z hu hN)
    dsimp only at herr
    rw [lateCompression_derivative g L.total G G' hh.1 hg hb hgate z hu hNm] at herr
    exact herr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity [hh.1])) (norm_nonneg _))

end QG.Scalar.Scattering
