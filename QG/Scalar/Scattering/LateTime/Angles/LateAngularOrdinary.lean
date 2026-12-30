import QG.Scalar.Scattering.LateTime.Angles.LateAngularModel
import QG.Scalar.Scattering.LateTime.Angles.LateAngularPull
import QG.Scalar.Scattering.LateTime.Angles.LateOrdinaryImages
import QG.Scalar.Scattering.LateTime.Waves.LateManyLinear

/-! The ordinary angular blocks have uniformly priced charts and incoming secants. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands

open private late_ordinary_cases from QG.Scalar.Scattering.LateTime.Angles.LateOrdinaryImages
open private lateMany_mul_inv_pow from QG.Scalar.Scattering.LateTime.Waves.LateManyLinear

set_option maxHeartbeats 800000 in
theorem late_angular_ordinary (A : CollisionData) (c : Constants) (hR : A.Rs ≤ 1/2)
    (d : Data) (m l n : ℕ) : LateAngularModel c n (lateOrdinaryBands A c d m l) := by
  obtain ⟨κ, hκ, hfloor⟩ := late_lab_floor A c hR
  obtain ⟨a, C, hC, hchart⟩ := late_fixed_chart m l
  obtain ⟨b, H, hH, hjet⟩ := late_ordinary_jet A c (2+m) (2+l) (by omega) (by omega)
  let V := (occupationRestMeasure m).real univ
  let W := C^2 + (V+1)*(H+1)*C^2
  let w := b+a*2
  let N := 25*w+1
  have hV : 0 ≤ V := measureReal_nonneg
  have hW : 0 < W := by dsimp only [W]; positivity
  refine ⟨κ, hκ, 1, right_mem_Ioc.mpr zero_lt_one, N, N, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos, Ioc_mem_nhdsGT (inv_pos.mpr hW)]
    with ε hε hs α hα K hK
  let δ := ε^25
  let B := C/δ^a
  let T := (H+1)/δ^b
  let G := T*B^2
  let J := W/δ^w
  have hδ : δ ∈ Ioc (0:ℝ) 1 := ⟨pow_pos hε.1 _, pow_le_one₀ hε.1.le hε.2⟩
  have hB : 1 ≤ B := late_one_le_price hδ hC
  have hB₂ : 1 ≤ B^2 := one_le_pow₀ hB
  have hT : 0 ≤ T := div_nonneg (by linarith only [hH]) (pow_nonneg hδ.1.le _)
  have hT' : H/δ^b < T := div_lt_div_of_pos_right (by linarith) (pow_pos hδ.1 _)
  have hG : 0 ≤ G := mul_nonneg hT (sq_nonneg _)
  have hBJ : B^2 ≤ J := by
    dsimp only [B, J, w]
    rw [div_pow, ← pow_mul δ a 2]
    exact late_lab_enlarge hδ (sq_nonneg _) (le_add_of_nonneg_right (by
      positivity : 0 ≤ (V+1)*(H+1)*C^2)) (by omega)
  have hGJ : (V+1)*G ≤ J := by
    dsimp only [T, B, G, J, W, w]
    rw [div_pow, ← pow_mul δ a 2, div_mul_div_comm, ← pow_add δ b (a*2), ← mul_div_assoc]
    rw [← mul_assoc (V+1) (H+1) (C^2)]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (pow_nonneg hδ.1.le _)
  have hVG : V*G ≤ J := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hG).trans hGJ
  have hTJ : T ≤ J :=
    (le_mul_of_one_le_right hT hB₂).trans
      ((le_mul_of_one_le_left hG (le_add_of_nonneg_left hV)).trans hGJ)
  have hJ : J ≤ (ε^N)⁻¹ := by
    have hsmall : W*ε ≤ 1 := by
      rw [mul_comm, ← le_div_iff₀ hW, one_div]
      exact hs.2
    dsimp only [J, δ, N]
    rw [← pow_mul, div_eq_mul_inv]
    exact lateMany_mul_inv_pow hε.1 hsmall _
  have hαprice : (ε^N)⁻¹ ≤ (α^N)⁻¹ :=
    inv_anti₀ (pow_pos hα.1 _) (pow_le_pow_left₀ hα.1.le hα.2 _)
  have hKjet (p : Shell (2+m)) (q : Shell (2+l)) (hpq : total p = total q)
      (hq : LateLabRegion δ 1 q) (hp : ∀ a, δ ≤ ‖p a‖) (i : Spins (2+m)) (j : Spins (2+l)) :
      LateLabJet (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j) (p,q) (H/δ^b) := by
    rcases late_ordinary_cases hK with hzero | hordinary
    · rw [hzero]
      exact LateLabJet.zero (.of_forall fun _ => rfl) (div_nonneg hH (pow_nonneg hδ.1.le _))
    · rw [hordinary]
      exact hjet δ hδ p q (hpq.symm ▸ hq.future hδ.1) hpq
        (hpq.symm ▸ hq.energy) (hpq.symm ▸ hq.mass) hp hq.leg i j
  have hKchart : LateLabChart K δ 1 J := by
    refine hchart hδ le_rfl (B:=B) le_rfl hG hBJ hVG ?_
    intro _ q _ _ hq p hpq hm hp i j
    exact LateLabJet.comp (hm.pair_id hB₂) ((hKjet (p q) q hpq hq hp i j).mono hT'.le) hB₂
  have hKbound : LateAngularBound K δ 1 T := by
    intro p q hpq hq hp i j
    have hk := hKjet p q hpq hq hp i j
    refine ⟨hk.2.1.trans hT'.le, ?_⟩
    filter_upwards [hk.incoming hT'] with v hv _
    exact hv
  obtain ⟨k, _, hk⟩ := hK
  have hKfloor : LateLabFloor κ K := by rw [hk]; exact hfloor d k m l
  have hKm (i : Spins (2+m)) (j : Spins (2+l)) :
      Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j) := by
    rw [hk]
    exact measurable_lowerClock_block d A c k (2+m) (2+l) (by omega) (by omega) i j
  exact ⟨hKm, K, LateAngularCorrection.refl, hKfloor, hKm, ⟨J, hJ, hKchart⟩,
    Or.inl (hKbound.mono (hTJ.trans (hJ.trans hαprice)))⟩

end QG.Scalar.Scattering
