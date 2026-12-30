import QG.Scalar.Scattering.Shifts.SoftShiftExpansion
import QG.Scalar.Scattering.Shifts.SoftShiftLinear
import QG.Scalar.Scattering.Shifts.SoftShiftSeparated
import QG.Scalar.Scattering.Shifts.SoftShiftMiss
import QG.Scalar.Scattering.Shifts.SoftShiftInputs
import QG.Scalar.Scattering.Collision.Generators.FastTrialWindow
import QG.Scalar.Scattering.DatedPackets.FastLowerTest

/-! The physical lower product on separated pair and soft tests. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {w : Field x} {z : Residues p f w} {U V : Set (Shell 2)}

private theorem softShift_cost {Z X Y F G H : ℂ} {P S T M b : ℝ} {j : ℕ}
    (hb : 0 < b) (hb₁ : b ≤ 1) (hj : j ≤ 16)
    (hP : 0 ≤ P) (hS : 0 ≤ S)
    (hz : Z = X / Complex.I)
    (hx : ‖(X - Y) / Complex.I - (F + G)‖ ≤ P * b^16)
    (hy : ‖Y‖ ≤ S * b^16 * M * M) (hg : ‖G - H‖ ≤ T * b^j) :
    ‖Z - (F + H)‖ ≤ (P + S*M*M + T) * b^j := by
  have h₀ := pow_le_pow_of_le_one hb.le hb₁ hj
  have e : Z - (F + H) = ((X - Y) / Complex.I - (F + G) + Y / Complex.I) + (G - H) := by
    rw [hz,sub_div]
    abel
  rw [e]
  have hy' : ‖Y / Complex.I‖ ≤ S * b^16 * M * M := by
    rwa [norm_div,Complex.norm_I,div_one]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hx hy')) hg).trans ?_)
  calc
    _ = (P + S*M^2)*b^16 + T*b^j := by ring
    _ ≤ (P + S*M^2)*b^j + T*b^j := by gcongr
    _ = _ := by ring

private theorem softShift_scale {D η ε K : ℝ} (c : Constants)
    (hD : 0 < D) (hη : 0 < η) (hε : 0 < ε) (hK : 0 ≤ K) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ b^5 = a*D ∧ a*D ≤ η ∧
      K*b^13 < ε*a^2 ∧ K*b^16 < ε*a^3 := by
  filter_upwards [self_mem_nhdsWithin,
    fastTrial_scale c hD one_pos hη (lt_min hε (mul_pos hε hD)) hK] with a ha hs
  have ha' : 0 < a := ha
  obtain ⟨b,hb,hb₁,he,hcap,_,herr⟩ := hs
  have hsmall (t : ℝ) (ht : min ε (ε*D) ≤ t) : K*b^16 < t*a^3 :=
    herr.trans_le (mul_le_mul_of_nonneg_right ht (by positivity))
  refine ⟨b,hb,hb₁,he,hcap,?_,hsmall _ (min_le_left _ _)⟩
  apply lt_of_mul_lt_mul_right _ (mul_pos ha' hD).le
  calc
    _ = K*b^18 := by rw [← he]; ring
    _ ≤ K*b^16 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hb.le hb₁ (by decide)) hK
    _ < ε*D*a^3 := hsmall _ (min_le_right _ _)
    _ = _ := by ring

set_option maxHeartbeats 1400000 in
/-- Uniformly in both dates, the actual unmarked product has a single
pair insertion on count two. On count three it retains the incoming
raising and the negative outgoing adjoint, each at its own time. -/
theorem softShift_product (m : Ends z) (R : RadialProduct.Data p A f)
    (hp : LowerClockPrescription R.low) (h : RadialRegistration.Calibrated p A f W start)
    (he : x.energyMap = f.particle.symm.trans f.radial)
    (hgain : LowerGainOrdinaryRows p A) (hUV : Hard U V)
    {D M ε : ℝ} (hD : 0 < D) (hM : 0 < M) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ {k : ℕ} {u : Sector 2} {v : Sector k},
      SoftShiftInput x U a D M δ 2 (p.inject 2 u) →
      SoftShiftInput x V a D M δ k (p.inject k v) →
      ∀ t : Dates,
        let X := p.inject 2 u
        let Y := p.inject k v
        let F := datedInsertion R.low.insert t
        let J := delayFreeConjugate x (hardShiftGatedRaising R.low.shifts.small.1 hp.half)
        let T := delayFreeConjugate x (hardShiftGatedRaising R.low.shifts.small.1 hp.half).adjoint
        let Z := transition m none none u v (some t)
        (k = 2 → ‖Z - F X Y‖ < ε*a^2) ∧
        (k = 3 → ‖Z - (F X Y + (F (J t.incoming X) Y - F X (T t.outgoing Y)))‖ < ε*a^3) := by
  have hB := R.low.shifts.small.1
  obtain ⟨δ,hδ,hsep⟩ := softShift_separated x hB hp.half hUV hD
  obtain ⟨S,hS,hmiss⟩ := softShift_miss x hB hp.half
  obtain ⟨η,hη,P,hP,hprod⟩ := softShift_expansion R.low hp h.core h.generator hgain hM
  obtain ⟨θ,hθ,T₀,hT,hlin⟩ := softShift_linear R.low hp h.core h.generator hgain hM
  have hcap : 0 < min η (min θ (min (c.mass / 32) (min 1 (c.mass * R.M.B / 2)))) :=
    lt_min hη (lt_min hθ (lt_min (by positivity [planck_pos c]) (lt_min one_pos (half_pos hB))))
  have hK : 0 ≤ P + S*M*M + T₀ := by positivity
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hsep,softShift_scale c hD hcap hε hK] with a hzero hs k u v hu hv t X Y F J T Z
  obtain ⟨b,hb,hb₁,hbD,hsmall,h₂,h₃⟩ := hs
  obtain ⟨hη',hθ',hmass,hone,hedge⟩ := show b^5 ≤ η ∧ b^5 ≤ θ ∧ b^5 ≤ c.mass/32 ∧
      b^5 ≤ 1 ∧ b^5 ≤ c.mass * R.M.B / 2 by
    rw [hbD]
    simpa only [le_min_iff] using hsmall
  have hE : D*a = b^5 := (mul_comm _ _).trans hbD.symm
  have heu : boundedEnergy x (b^5) X := hE ▸ softShiftRegion_energy hu.1
  have hev : boundedEnergy x (b^5) Y := hE ▸ softShiftRegion_energy hv.1
  have hnu : x.F.number.P {2} X = X := by simpa using hu.2.2
  have horth := hzero hu.1 hv.1 t.incoming t.outgoing
  have hid : ⟪Y,X⟫_ℂ = 0 := by simpa using horth 0 0 (by decide)
  have hbase := fastLower_tested m R h he u v t hone (hedge.trans_lt (half_lt_self hB)) heu hev
  let A₀ := delayFreeConjugate x (unitaryOp (R.low.insert.run 1))
  let W₀ := delayFreeConjugate x (unitaryOp (R.low.shift.run 1))
  have hz : Z = ⟪A₀ t.outgoing (W₀ t.outgoing Y),A₀ t.incoming (W₀ t.incoming X)⟫_ℂ /
      Complex.I := by
    dsimp only [Z,transition]
    rw [hbase,hid,sub_zero]
  have hy : ‖⟪W₀ t.outgoing Y,W₀ t.incoming X⟫_ℂ‖ ≤ S*b^16*M*M := by
    dsimp only [W₀]
    rw [Fields.rareReturn_hardShift_flow_eq_of_data R.low hB hp.half hp.shifts]
    refine (hmiss hb (by linarith) heu hev t.incoming t.outgoing horth).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu.2.1 (by positivity)) hv.2.1
      (norm_nonneg _) (by positivity)
  have hx := hprod hb hb₁ hη' heu hev hu.2.1 hv.2.1 hnu
  have hl := hlin hb hb₁ hθ' heu hev hu.2.1 hv.2.1 hnu t
  have hn : x.F.number.P {(k:ℝ)} Y = Y := hv.2.2
  constructor
  · intro hk
    have hnv : x.F.number.P {2} Y = Y := by
      simpa [hk] using hn
    have hX := hx (Or.inl hnv) t
    dsimp only at hX
    rw [add_assoc] at hX
    have hcost := softShift_cost (T := T₀) (j := 13) (H := 0) hb hb₁ (by decide) hP hS hz hX hy
      (by rw [sub_zero]; exact hl.1 hnv)
    rw [add_zero] at hcost
    exact hcost.trans_lt h₂
  intro hk
  have hnv : x.F.number.P {3} Y = Y := by simpa [hk] using hn
  have hX := hx (Or.inr hnv) t
  dsimp only at hX
  rw [add_assoc] at hX
  exact (softShift_cost hb hb₁ le_rfl hP hS hz hX hy (hl.2 hnv)).trans_lt h₃

end QG.Scalar.Scattering
