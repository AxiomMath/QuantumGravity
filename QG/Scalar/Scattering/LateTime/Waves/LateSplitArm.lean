import QG.Scalar.Scattering.LateTime.Waves.LateManyFlight
import QG.Scalar.Scattering.LateTime.Waves.LateManyDate
import QG.Scalar.Scattering.LateTime.Waves.LateLowerPacket
import QG.Scalar.Scattering.LateTime.Waves.LateArm

/-! Recover the actual split arm at every sufficiently late date. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {p : Packets x}
    {f : Factors x} {w : Field x} {z : Residues p f w} {M : Ends z}
    {n N J d : ℕ} {T : Op x.H}

private theorem late_split_eighth {P : ℝ → Prop} (hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), P (r^8)) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), P a := by
  obtain ⟨ε,hε,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hp
  filter_upwards [Ioc_mem_nhdsGT (pow_pos hε 8)] with a ha
  let r := a^((8:ℕ) : ℝ)⁻¹
  have he : r^8 = a := Real.rpow_inv_natCast_pow ha.1.le (by decide)
  have hr : r ∈ Ioc (0 : ℝ) ε := ⟨Real.rpow_pos_of_pos ha.1 _,
    le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) hε.le (he.trans_le ha.2)⟩
  exact he ▸ (show P (r^8) from h hr)

set_option maxHeartbeats 950000 in
theorem LateLowerPacket.arm (h : LateLowerPacket M S n N (8*d) T)
    (hF : x.F = S.fock c.hbar) (hn : 2 ≤ n) (hT : LateManyAction x N J T) :
    LateArmControl M n d true := by
  obtain ⟨l,m,hp⟩ := h
  let k := 8*d
  obtain ⟨E,hE,b,hdate⟩ := hT.phase (m+l) (m+k) k
  obtain ⟨K,hK,hflight⟩ := late_many_flight hF N hE
  refine ⟨J,b,?_⟩
  intro H hH P F hP hs δ hδ hl
  obtain ⟨C,hC,htrial⟩ := hp hP hs hδ hl
  let B := C + ‖T‖*(K*C) + 1
  have hCB : C ≤ B := (le_add_of_nonneg_right (by positivity : 0 ≤ ‖T‖*(K*C))).trans
    (le_add_of_nonneg_right zero_le_one)
  refine ⟨B,hC.trans hCB,late_split_eighth ?_⟩
  filter_upwards [htrial,hdate H hH (K*C) (mul_nonneg hK hC),
    Ioc_mem_nhdsGT (div_pos (half_pos hE) c.quantum),Ioc_mem_nhdsGT one_pos]
      with r hr ha he h₁ u hu j σ t hσ ht
  have hr₀ := h₁.1
  obtain ⟨v,hv,hw⟩ := hr u hu j
  obtain ⟨htime,hy⟩ := ha hσ ht
  obtain ⟨hnorm,herr⟩ := hw t htime
  have hen : c.hbar*r ≤ E/2 := (mul_comm _ _).trans_le ((le_div_iff₀ c.quantum).mp he.2)
  have hv' : LateSplitFlight x S n N (r^9) ((r^3)^2/32) (r^l) (r^(m+k)) (E/2) (C/r^m) v :=
    ⟨hv.flight,hv.low,hv.vanish,fun t => boundedEnergy_mono hen (hv.energy t)⟩
  have hη : r^(m+k) ∈ Ioc (0 : ℝ) 1 := ⟨by positivity,pow_le_one₀ hr₀.le h₁.2⟩
  have ht' := htime.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hη.1.le hη.2 (by decide : 6 ≤ 24)) (abs_nonneg t))
  obtain ⟨a,ha₀,hwave⟩ := hflight hn (by positivity) ⟨pow_pos hr₀ _,pow_le_one₀ hr₀.le h₁.2⟩
    hη.1.le hv' t ht'
  have hsize : K*(C/r^m) ≤ K*C/r^(m+l) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_of_le_one hr₀.le h₁.2 (by omega))
  have hlip : K*(C/r^m)/r^l = K*C/r^(m+l) := by rw [← mul_div_assoc,div_div,pow_add]
  obtain ⟨y,hy₀,hy'⟩ := hy a (hwave.mono le_rfl hsize hlip.le)
  have herr' : ‖x.F.free (-t) (T (v t)) - x.F.free (-t) (T a)‖ ≤ ‖T‖*(K*C*r^k) := by
    rw [← map_sub,free_norm,← map_sub]
    apply (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ha₀.trans_eq ?_) (norm_nonneg _))
    rw [pow_add,← mul_div_assoc,div_mul_eq_mul_div]
    field_simp
  refine ⟨hnorm.trans hCB,y,?_,hy'⟩
  change ‖markedEnergyCorrection M j t (rescalePacket (r^8) u) - y‖ ≤ B*(r^8)^d
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x.F.free (-t) (T (v t))) _).trans
    ((add_le_add herr ((norm_sub_le_norm_sub_add_norm_sub _ (x.F.free (-t) (T a)) _).trans
      (add_le_add herr' hy₀))).trans_eq ?_)
  rw [← pow_mul]
  unfold B k
  ring

end QG.Scalar.Scattering
