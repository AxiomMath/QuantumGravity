import QG.Scalar.Scattering.Shifts.LateSpatialZone
import QG.Scalar.Scattering.Shifts.LateSpatialActive
import QG.Scalar.Scattering.Shifts.LateSpatialMargins
import QG.Scalar.Scattering.Shifts.LateSpatialFloors
import QG.Scalar.Scattering.Shifts.LateSpatialCone

/-! The measured hard-shift support and the strict cone ramp provide
all the lower bounds on the region used for local secants. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_mass_pos from QG.Scalar.Scattering.Shifts.HardShiftWindow

private theorem lateSpatial_shell_norm_le {n : ℕ} (k : Shell n) : ‖k‖ ≤ (total k).1 := by
  simp only [total, Prod.fst_sum, nullVec]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (k i))).mpr
  intro i
  exact Finset.single_le_sum (fun j _ => norm_nonneg (k j)) (Finset.mem_univ i)

private theorem lateSpatial_zone_powers {m : ℝ} (hm : 0 < m) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η ≤ 1 ∧ ∀ ε : ℝ, η ≤ ε →
      let ρ := ε*(ε/m)^6
      η^18 ≤ ρ/2 ∧ η^18 ≤ ρ^2/m ∧ η^18 ≤ ρ*η := by
  let δ := min 1 (min (2*m^6)⁻¹ (m^13)⁻¹)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT hδ)] with η hη
  have hη₀ : 0 < η := hη.1
  have hη1 : η ≤ 1 := hη.2.le.trans (min_le_left _ _)
  have hηa : η ≤ (2*m^6)⁻¹ := hη.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηb : η ≤ (m^13)⁻¹ := hη.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hη.1,hη1,?_⟩
  intro ε hε
  let ρ := ε*(ε/m)^6
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity [hη.1.trans_le hε]
  have hlo : η^7/m^6 ≤ ρ := by
    calc
      _ ≤ ε^7/m^6 := div_le_div_of_nonneg_right (pow_le_pow_left₀ hη.1.le hε _) (by positivity)
      _ = ρ := by
        change ε^7/m^6 = ε*(ε/m)^6
        rw [div_pow]
        ring
  have hsmall (j : ℕ) (hj : 1 ≤ j) : η^j ≤ η := by
    simpa only [pow_one] using pow_le_pow_of_le_one hη.1.le hη1 hj
  have hhalf : η^17 ≤ ρ/2 := by
    calc
      _ = η^7 * η^10 := by rw [← pow_add]
      _ ≤ η^7 * (2*m^6)⁻¹ :=
        mul_le_mul_of_nonneg_left ((hsmall 10 (by decide)).trans hηa) (pow_nonneg hη₀.le _)
      _ = (η^7/m^6)/2 := by field_simp [hm.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hlo (by norm_num)
  refine ⟨(pow_le_pow_of_le_one hη.1.le hη1 (by decide : 17 ≤ 18)).trans hhalf, ?_, ?_⟩
  · calc
      η^18 = η^14 * η^4 := by rw [← pow_add]
      _ ≤ η^14 * (m^13)⁻¹ :=
        mul_le_mul_of_nonneg_left ((hsmall 4 (by decide)).trans hηb) (pow_nonneg hη₀.le _)
      _ = (η^7/m^6)^2/m := by field_simp [hm.ne']
      _ ≤ ρ^2/m :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (pow_nonneg hη₀.le _) (pow_nonneg hm.le _)) hlo _) hm.le
  · calc
      η^18 = η^17 * η := by rw [pow_succ]
      _ ≤ (ρ/2)*η := mul_le_mul_of_nonneg_right hhalf hη.1.le
      _ ≤ ρ*η := mul_le_mul_of_nonneg_right (by linarith) hη.1.le

theorem late_spatial_zone {c : Constants} {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ ε ∈ Icc η c.mass, ∀ i a s k p,
      (total p).2 = (total k).2 → lateSpatialFormula c B ε η i a s k p ≠ 0 →
      LateSpatialZone c η (ε,k,p) ∧ (total k).1 ≤ 2*(total p).1 ∧ (total p).1 ≤ 2*(total k).1 := by
  have hcMass := hardShift_mass_pos c
  filter_upwards [lateSpatial_zone_powers hcMass] with η hη
  intro ε hε i a s k p htot hne
  let ρ := ε*(ε/c.mass)^6
  have hεpos := hη.1.trans_le hε.1
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  obtain ⟨hhalf, hsq, hsoft⟩ := hη.2.2 ε hε.1
  have hρfloor : η^18 ≤ ρ := hhalf.trans (by linarith)
  obtain ⟨he, hcone, hk, hmask, v, o, z, hz, ho, hko, hpz, hcoeff⟩ :=
    late_spatial_active hB hb hεpos hη.1 htot hne
  have hout : (o.1,v) ∈ futureCone ∧ (o.1,v) - nullVec o.2.1 ∈ futureCone := ho
  have hεo : ε ≤ o.1 := by
    have ht : total k = (o.1,v) := by
      rw [← hko]
      exact hardShiftTriple_total hout.1 hout.2 o.2.2
    simpa only [energy, ht] using he.le
  have haxis := late_spatial_axis hz
  rw [hpz] at haxis
  change hardShiftOutputMap (hardShiftToOutput v o) = k at hko
  change hardShiftIncomingPair v z = p at hpz
  obtain ⟨hkt, hpt, hupper, hlo, hhi, hGap, hpGap, hRecoil, hOut, hIn, hTurn⟩ :=
    late_spatial_margins c hB hb hεpos hεo hcoeff
  rw [hko] at hkt hRecoil hOut hTurn
  rw [hpz] at hpt hIn
  have hkupper : energy k ≤ c.mass := by
    change (total k).1 ≤ c.mass
    rw [hkt]
    change o.1 ≤ c.mass
    linarith only [hupper, hb, hcMass]
  have hpupper : (total p).1 ≤ c.mass := by
    rw [hpt]
    change z.1 ≤ c.mass
    linarith only [hhi, hupper, hb, hcMass]
  have hkGap : 4*ρ ≤ (total k).1 - ‖(total k).2‖ := by rw [hkt]; exact hGap
  have hpairGap : ρ ≤ (total p).1 - ‖(total p).2‖ := by rw [hpt]; exact hpGap
  obtain ⟨hm, hp, hq, hqe, ha, hn, ht, hlegs⟩ :=
    late_spatial_floors hρ hkupper hkGap hpairGap hRecoil hOut
  have hdir : ‖direction k‖ = 1 :=
    (hardShiftMask_geometry c hB hb k hk hmask).1.2.2.1
  refine ⟨⟨?_,?_,?_,hρfloor.trans hqe,fun j => hρfloor.trans (hOut j),
    fun j => hhalf.trans (hIn j),hρfloor.trans hm,hρfloor.trans hp,hρfloor.trans hq,
    hhalf.trans ha,hhalf.trans hn,hsq.trans ht,fun j => hhalf.trans (hlegs j).1,
    ?_,?_,fun j => hhalf.trans (hlegs j).2.1,fun j => hsq.trans (hlegs j).2.2.1,
    fun j => hρfloor.trans (hlegs j).2.2.2⟩,?_⟩
  · change ‖(ε,k,p)‖ ≤ c.mass
    rw [Prod.norm_def, Prod.norm_def, Real.norm_of_nonneg hεpos.le, max_le_iff, max_le_iff]
    exact ⟨hε.2, (lateSpatial_shell_norm_le k).trans hkupper,
      (lateSpatial_shell_norm_le p).trans hpupper⟩
  · apply hρfloor.trans
    linarith only [hkGap, hρ, norm_nonneg (total k).2]
  · apply hρfloor.trans
    linarith only [hpairGap, norm_nonneg (total p).2]
  · intro j
    have hGapQuarter : ρ ≤ (energy k - ‖(total k).2‖)/4 := by
      change ρ ≤ ((total k).1 - ‖(total k).2‖)/4
      linarith only [hkGap]
    exact hsoft.trans ((mul_le_mul hGapQuarter hcone.le hη.1.le (hρ.le.trans hGapQuarter)).trans
      (late_spatial_cone k hk hdir j))
  · change η^18 ≤ 1 + ⟪lateSpatialAxis p,direction k⟫_ℝ
    rw [haxis, real_inner_comm (direction k) z.2.val]
    exact (pow_le_one₀ hη.1.le hη.2.1).trans hTurn
  · rw [hkt,hpt]
    exact ⟨by change o.1 ≤ 2*z.1; linarith only [hlo], hhi⟩

end QG.Scalar.Scattering
