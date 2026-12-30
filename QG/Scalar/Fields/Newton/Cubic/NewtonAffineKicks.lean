import QG.Scalar.Fields.Newton.Cubic.NewtonAffineRadial
import QG.Scalar.Fields.Newton.Cubic.NewtonKickCover
import QG.Scalar.Fields.Newton.Cubic.NewtonKicksPair
import QG.Scalar.Laboratory.NewtonMomentumTrial
import QG.Scalar.Laboratory.NewtonOpeningMean

/-! The full affine launch on the final field from locally fitted temporal graphs. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private momentum_comparison_price from QG.Scalar.Laboratory.NewtonMomentumTrial

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The spatial centre is allowed to be nonzero. The clipped temporal
centre still approximates the chart value, by the physical cone inequality.
All three graph bounds are uniform on each compact positive piece. -/
theorem newton_kicks_of_pulsed_trials {c : Constants} {x : Realized c} {F : Factors x}
    {pack : Packets x} {collision : CollisionData}
    (R : Canonical.RadialProduct.Data pack collision F)
    (hF : Assigned x F) (ho : QG.Scalar.Integration.RegisteredCutOrders x) (w : Field x)
    (e : Canonical.Background x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) {J : ℝ}
    (hp : Canonical.BH.protectedCentres w e J) (hl : NewtonLowSquare F S J)
    (trials : ∀ z, smallData x.Q.cutoff.chart.radius z → 0 < x.Q.cutoff.chart.energy z →
      ∀ D : Set Label, IsCompact D → ∀ η > (0:ℝ), ∃ ρ > (0:ℝ), ∃ C ≥ (0:ℝ),
      ∀ᶠ L : ℝ in atTop, ∀ v ∈ D, xNorm 2 (energyData c v - energyData c z) ≤ ρ →
      let u := newtonParticleEntry F A S B L v S.vac
      ∃ (t : ℝ) (g y : x.H.E), |t - x.Q.cutoff.chart.energy z| ≤ η ∧
        ‖R.pulse.apply u - g‖ ≤ C*L^(-(7/8):ℝ) ∧
        Graph (R.upper.fit.flat.mult fun p => ((p.1 - L*t : ℝ) : ℂ)) g y ∧
        ‖y‖ ≤ C*L^(1/8:ℝ)) :
    QG.Scalar.Laboratory.NewtonKicks w e := by
  have hFree : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  obtain ⟨K₀,hK₀,retain⟩ := newton_retained_pulse R
  apply newton_kicks_of_positive_segments hF ho w e A S B hx
  intro z a K hK hChart b hb hE ε hε
  let D := (fun u : ℝ => z + u • a) '' K
  have hD : IsCompact D := hK.image (continuous_const.add (continuous_id.smul continuous_const))
  have hGood : Canonical.GoodFamily e ((fun v : Label => [(v,(0:ℝ))]) '' D) := by
    rw [show D = _ from rfl, image_image]
    exact newton_opening_strict_family e z a K hK fun u hu => (hChart u hu).2
  have hM : 0 ≤ e.bound * e.small :=
    mul_nonneg (zero_le_one.trans e.positive.2.2.2.1) e.positive.2.1.le
  have hη : 0 < ε/16 := by positivity
  apply newton_kick_cover w e z a hK hChart hη
  intro u hu
  obtain ⟨ρ,hρ,C,_,compare⟩ := trials (z + u • a) (hChart u hu).1
    (hb.trans_le (hE u hu).1) D hD _ hη
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [compare, newton_launch_spatial R A S B hFree D hD,
    newton_unplaced_launch hF w e A S B hx hp hl D hD hGood 1,
    newtonOpening_compact_powerGraph hF ho w A S B hx D hD 1 (1/8) (by norm_num),
    newtonOpening_compact_powerGraph hF ho w A S B hx D hD 2 (1/8) (by norm_num),
    newton_kicks_pair x.D.positive hM hε, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).eventually_ge_atTop (1+3*C),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/8)).eventually_ge_atTop (K₀+2*C+1)]
    with L trial spatial place graph₁ graph₂ rmsAt hL₁ hCut hGraph v hv hX hd
  let Z := z + v • a
  let q := x.Q.cutoff.chart.energy Z
  let P := momentum3 Z
  let r := newtonParticleEntry F A S B L Z S.vac
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hz : Z ∈ D := mem_image_of_mem _ hv
  obtain ⟨t,g,y,ht,hClose,hy,hyN⟩ := trial Z hz hX
  obtain ⟨k,hk,hkN⟩ := spatial Z hz
  obtain ⟨g',y',hg',hy',hPrice⟩ := retain hL r g y k hy hk
  obtain ⟨err,cost⟩ := momentum_comparison_price hL₁ hK₀ hClose hyN hkN
  have hCone : ‖P‖ ≤ q := (x.Q.cutoff.chart.positive Z (hChart v hv).1).1
  have hScalar : |max t ‖P‖ - q| ≤ ε/8 := by
    have htq : |t - q| ≤ ε/8 := by
      rw [abs_sub_comm] at hd
      exact (abs_sub_le t (x.Q.cutoff.chart.energy (z + u • a)) q).trans
        ((add_le_add ht hd).trans_eq (by ring))
    have h := (abs_max_sub_max_le_max t ‖P‖ q ‖P‖).trans
      (max_le htq (by rw [sub_self,abs_zero]; positivity))
    rwa [max_eq_left hCone] at h
  have hScale : max (L*t) ‖L • P‖ = L * max t ‖P‖ := by
    rw [norm_smul,Real.norm_of_nonneg hL.le,mul_max_of_nonneg _ _ hL.le]
  rw [hScale, show ‖r‖ = 1 from ((newtonParticleEntry F A S B L Z).norm_map _).trans S.vac_norm,
    mul_one] at hPrice
  have hFace : ‖x.energyMap (launch w Z L) - F.radial r‖ ≤ L⁻¹ := by
    have hMap : x.energyMap (newtonUnplaced F A S B L Z S.vac) = F.radial r := by
      change x.energyMap (F.particle r) = F.radial r
      rw [hF.1,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]
    rw [← hMap,← map_sub,x.energyMap.norm_map]
    simpa only [pow_one] using place Z hz
  have hPhys : Graph x.D.energy.operator (x.energyMap.symm g') (x.energyMap.symm y') := by
    apply (transportGraph (sharpReturn_energy_transport x) freqMeas _ _).mpr
    rwa [x.energyMap.apply_symm_apply,x.energyMap.apply_symm_apply]
  have hUnit : ‖launch w Z L‖ = 1 :=
    ((w.W (L • dilate L (amplitude c.hbar Z))).norm_map x.o).trans (QG.Cutoffs.vacuumNorm x.D)
  have hUpper : |q| ≤ e.bound * e.small := by
    rw [abs_of_nonneg ((norm_nonneg _).trans hCone)]
    exact (hE v hv).2
  refine rmsAt hUpper hScalar hUnit (by simpa only [Nat.cast_one] using graph₁ Z hz)
    (by simpa only [Nat.cast_ofNat] using graph₂ Z hz) ?_ hPhys ?_
  · rw [← x.energyMap.norm_map, map_sub, x.energyMap.apply_symm_apply]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F.radial r) _).trans
      ((add_le_add hFace hg').trans (err.trans
        ((mul_le_mul_of_nonneg_right hCut (Real.rpow_nonneg hL.le _)).trans_eq
          (by rw [← Real.rpow_add hL]; norm_num))))
  · rw [← Complex.coe_smul,← map_smul,← map_sub,x.energyMap.symm.norm_map,Complex.coe_smul]
    exact hPrice.trans (cost.trans
      ((mul_le_mul_of_nonneg_right hGraph (Real.rpow_nonneg hL.le _)).trans_eq
        (by rw [← Real.rpow_add hL]; norm_num)))

end QG.Scalar.Fields
