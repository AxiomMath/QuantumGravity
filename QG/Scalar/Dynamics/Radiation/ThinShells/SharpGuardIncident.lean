import QG.Scalar.Dynamics.Radiation.ThinShells.SharpGuardPairing
import QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

/-! True-energy and ordinary incident graph bounds for the unshifted guard. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Scalar.Fields
open private positivePower_of_upper_support incident_free_upper spectralStrip_power
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

variable {c : Constants} {x : Realized c}

/-- At every fixed inverse-power accuracy the bin leaks by at most
that accuracy outside the true strip enlarged by the same amount. -/
def SharpGuardRapidStrip (v : ℕ → x.H.E) : Prop :=
  ∀ κ > (0:ℝ), ∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
    let δ := a^(-2 : ℝ)
    let η := a^(-κ)
    let I := Icc (c.mass*(a-δ-η)) (c.mass*(a+δ+η))
    ‖x.J (v i) - x.D.energy.P I (x.J (v i))‖ ≤ η

theorem sharpGuardRows_of_rapidStrip (v : ℕ → x.H.E)
    (hNorm : ∀ᶠ i in atTop, ‖v i‖ = 1) (hStrip : SharpGuardRapidStrip v) :
    SharpGuardRows v :=
  hNorm.and (hStrip 2 zero_lt_two)

/-- A joined polynomial bound controls the higher true graph used in strip
interpolation. The resulting true graph costs its own order in the bin scale. -/
private theorem sharpGuard_truePower (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (v : ℕ → x.H.E) (hNorm : ∀ᶠ i in atTop, ‖v i‖ = 1)
    (hStrip : SharpGuardRapidStrip v)
    (hSupport : ∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (v i) k σ ≠ 0 →
        n = i^8+i^8+3 ∧ ∀ j, frequency c (k j) ≤ 2*a^(-1/4 : ℝ))
    (hJoined : GraphControl x.F.energy (x.J.trans x.energyMap))
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ i : ℕ in atTop,
      x.D.energy.graphBound r (x.J (v i)) (C*((i:ℝ)^4)^r) := by
  let a (i : ℕ) : ℝ := (i:ℝ)^4
  let A := x.D.energy
  have hA := sharpReturn_trueEnergy_nonnegative x
  have hFree := (freeOrbit x.F c.quantum).positive
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have ha : Tendsto a atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  obtain ⟨s,B,hs,hB,hCompare⟩ := hJoined (2*r) (by positivity)
  let D := B*(1+10*c.mass)^s
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let κ := 2*s+1
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨(1+2*c.mass)^r + Real.sqrt (2*D),by positivity,?_⟩
  filter_upwards [hNorm, hSupport, ha.eventually (eventually_ge_atTop (2:ℝ)),
    hStrip κ hκ] with i hrow hsup hlarge hnarrow
  have h₁ : 1 ≤ a i := by linarith
  have hai : 0 < a i := zero_lt_one.trans_le h₁
  let d := (10*c.mass)*(a i)^2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  obtain ⟨u,hu,hnu⟩ := positivePower_of_upper_support x.F.energy hFree hs hd
    (incident_free_upper S hF i h₁ hsup)
  obtain ⟨z,hz,hnz⟩ := hCompare ⟨v i,hu.choose⟩
  rw [hu.choose_spec] at hnz
  let w := x.energyMap.symm z
  have hw : Graph (A.power (2*r)) (x.J (v i)) w := by
    apply (transportPower (sharpReturn_energy_transport x) (2*r) _ _).mpr
    simpa only [w, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.trans_apply] using hz
  have hNorm : ‖w‖ ≤ D*(a i)^(2*s) := by
    rw [show ‖w‖ = ‖z‖ from x.energyMap.symm.norm_map z]
    rw [show D*(a i)^(2*s) = B*((1+10*c.mass)^s*(a i)^(2*s)) by dsimp [D]; ring]
    refine hnz.trans (mul_le_mul_of_nonneg_left (hnu.trans ?_) hB.le)
    rw [hrow,mul_one]
    have hbase : 1+d ≤ (1+10*c.mass)*(a i)^2 := by
      dsimp [d]
      nlinarith [one_le_pow₀ h₁ (n := 2)]
    have h := Real.rpow_le_rpow (show 0 ≤ 1+d by positivity) hbase hs
    refine h.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hai.le]
    push_cast
    rfl
  let δ := (a i)^(-2 : ℝ)
  let η := (a i)^(-κ)
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h₁ (by norm_num)
  have hη₁ : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h₁ (neg_nonpos.mpr hκ.le)
  let I := Icc (c.mass*(a i-δ-η)) (c.mass*(a i+δ+η))
  have hN : ‖x.J (v i) - A.P I (x.J (v i))‖ ≤ η := hnarrow
  obtain ⟨y,hy,hny⟩ := spectralStrip_power A hA hr (show 0 ≤ (2*c.mass)*a i by positivity)
    (I := I) measurableSet_Icc (fun e he => by
      apply he.2.trans
      calc
        c.mass * (a i+δ+η) ≤ c.mass * (2*a i) :=
          mul_le_mul_of_nonneg_left (by linarith) hm.le
        _ = (2*c.mass)*a i := by ring) hw hNorm hN
  refine ⟨y,hy,hny.trans ?_⟩
  rw [LinearIsometryEquiv.norm_map,hrow,mul_one,add_mul]
  apply add_le_add
  · have hbase : 1+2*c.mass*a i ≤ (1+2*c.mass)*a i := by nlinarith
    exact (Real.rpow_le_rpow (by positivity) hbase hr).trans_eq
      (Real.mul_rpow (by positivity) hai.le)
  · have hprod : η * (2*(D*(a i)^(2*s))) = (2*D)*(a i)^(-1 : ℝ) := by
      rw [show η * (2*(D*(a i)^(2*s))) = (2*D) * ((a i)^(-κ) * (a i)^(2*s)) by
        dsimp [η]; ring, ← Real.rpow_add hai]
      congr 2
      dsimp [κ]
      ring
    rw [hprod]
    have hle : (a i)^(-1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h₁ (by norm_num)
    have hRoot : Real.sqrt ((2*D) * (a i)^(-1 : ℝ)) ≤ Real.sqrt (2*D) :=
      Real.sqrt_le_sqrt (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2*D))
    exact hRoot.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.one_le_rpow h₁ hr) (Real.sqrt_nonneg (2*D)))

/-- The inverse energy-map comparison costs at most the prescribed positive
slack in the ordinary incident graph. -/
theorem sharpGuard_unscaled_of_rapidStrip (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (v : ℕ → x.H.E) (hNorm : ∀ᶠ i in atTop, ‖v i‖ = 1) (hStrip : SharpGuardRapidStrip v)
    (hSupport : ∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (v i) k σ ≠ 0 →
        n = i^8+i^8+3 ∧ ∀ j, frequency c (k j) ≤ 2*a^(-1/4 : ℝ))
    (hJoined : GraphControl x.F.energy (x.J.trans x.energyMap))
    (hInverse : SmallGraphLoss x.F.energy x.energyMap.symm) :
    ∀ p ≥ (0:ℝ), ∀ ε > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ i : ℕ in atTop,
      x.F.energy.graphBound p (x.J (v i)) (C*((i:ℝ)^4)^(p+ε)) := by
  intro p hp ε hε
  obtain ⟨D, hD, hTrue⟩ := sharpGuard_truePower S hF v hNorm hStrip hSupport hJoined
    (add_nonneg hp hε.le)
  obtain ⟨C, hC, hCompare⟩ := hInverse p hp ε hε
  refine ⟨C*D, mul_nonneg hC hD, hTrue.mono fun i ⟨w, hw, hnw⟩ => ?_⟩
  have hTransport := (transportPower (sharpReturn_energy_transport x) (p+ε) _ _).mp hw
  obtain ⟨y, hy, hny⟩ := hCompare _ _ hTransport
  rw [LinearIsometryEquiv.symm_apply_apply] at hy
  rw [LinearIsometryEquiv.norm_map] at hny
  rw [mul_assoc]
  exact ⟨y, hy, hny.trans (mul_le_mul_of_nonneg_left hnw hC)⟩

end QG.Scalar.Dynamics.Radiation
