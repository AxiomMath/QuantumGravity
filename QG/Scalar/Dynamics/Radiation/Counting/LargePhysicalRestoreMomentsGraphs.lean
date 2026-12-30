import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeBounds
import QG.Scalar.Fields.Returns.Closing.LargeReturnMoments

/-! Polynomial bounds for the centred charge graphs of the actual exit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ}

private theorem physical_exit_vacuum_power (w : Field x) {d : History}
    (hd : closing c d) (hsmall : SmallSignal L b) (hShift : PhysicalShift w)
    {m : ℝ} (hm : 0 < m) (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy x.energyMap univ m m) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop,
      x.D.energy.graphBound m (exitRun w d (L n) (b n) x.o)
        (K * (L n)^(5*m/3 + 1/120 : ℝ)) := by
  obtain ⟨C,hC,hV⟩ := hShift.small hd hsmall hm
  obtain ⟨A,hA,hEnergy⟩ := hOrder
  let p := 5*m/3
  have hp : 0 ≤ p := by dsimp [p]; positivity
  let K := A*C*(2:ℝ)^p
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  have hAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa using (tendsto_nhds_of_tendsto_nhdsWithin hsmall.2).abs
  filter_upwards [hV, hsmall.1.eventually_ge_atTop 1,
    hAbs.eventually (ge_mem_nhds zero_lt_one)] with n hV hL hb
  have hLp := zero_lt_one.trans_le hL
  let s := countScale L b n
  have hs : 0 ≤ s := by dsimp [s,countScale]; positivity
  have hsL : s ≤ L n := by
    dsimp only [s,countScale]
    exact mul_le_of_le_one_right hLp.le (by nlinarith [sq_abs (b n), abs_nonneg (b n)])
  have hA₀ : 0 ≤ 2 * L n := by positivity
  have hMeas : Measurable (fun e : ℝ => powerSymbol p (s+e)) :=
    (powerMeas p).comp (by fun_prop)
  obtain ⟨y,hy,hyN⟩ := graphOfDomination hMeas (powerMeas p) (vacuum_power x p)
    (Real.rpow_nonneg hA₀ p) (by
      filter_upwards [positiveAE (freeOrbit x.F c.quantum).positive x.o] with e he
      have hBase : 0 ≤ 1 + e := by positivity
      simp only [powerSymbol, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ 1+(s+e) by positivity) p),
        Real.norm_of_nonneg (Real.rpow_nonneg hBase p)]
      rw [← Real.mul_rpow hA₀ hBase]
      apply Real.rpow_le_rpow (by positivity) _ hp
      calc
        1 + (s+e) ≤ (2*L n) + 1*e := by linarith
        _ ≤ (2*L n) + (2*L n)*e :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) he)
        _ = _ := by ring)
  obtain ⟨z,hz,hzN⟩ := hV _ _ hy
  obtain ⟨u,hu,huN⟩ := (transportBound (sharpReturn_energy_transport x) m _ _).mpr
    (hEnergy _ (mem_univ _) _ hz)
  rw [vacuum_norm x, mul_one] at hyN
  refine ⟨u,hu,huN.trans ?_⟩
  calc
    _ ≤ A * ((C*(L n)^(1/120:ℝ)) * ((2*L n)^p)) :=
      mul_le_mul_of_nonneg_left (hzN.trans
        (mul_le_mul_of_nonneg_left hyN (by positivity))) hA
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hLp.le]
      simp only [K, p]
      rw [Real.rpow_add hLp]
      ring

/-- A polynomial bound at each positive true-energy order on the vacuum exit. -/
def ExitVacuumPrices (w : Field x) (d : History) (L b : ℕ → ℝ) : Prop :=
  ∀ m > (0:ℝ), ∃ K ≥ (0:ℝ), ∃ q ≥ (0:ℝ), ∀ᶠ n in atTop,
    x.D.energy.graphBound m (exitRun w d (L n) (b n) x.o) (K * (L n)^q)

theorem PhysicalShift.vacuum {w : Field x} (hShift : PhysicalShift w) {d : History}
    (hd : closing c d) (hsmall : SmallSignal L b)
    (hOrder : ∀ m ≥ (0:ℝ), QG.Scalar.Integration.PowerOrderOn x.F.energy x.energyMap univ m m) :
    ExitVacuumPrices w d L b := by
  intro m hm
  obtain ⟨K,hK,hEnergy⟩ := physical_exit_vacuum_power w hd hsmall hShift hm (hOrder m hm.le)
  exact ⟨K,hK,5*m/3 + 1/120,by positivity,hEnergy⟩

private theorem physical_charge_power {v z : x.H.E} {m : ℝ}
    (h : Graph (x.D.energy.power m) v z) :
    Graph (x.C.charge.mult (powerSymbol m ∘ Prod.fst)) v z := by
  let E := (marginal x.C.charge measurable_fst).spectral
  have hLaw (u : x.H.E) : E.law u = x.D.energy.law u := by
    let := E.finite u
    let := x.D.energy.finite u
    refine finiteMeasureExt fun s hs => ?_
    rw [E.mass _ _ hs, x.D.energy.mass _ _ hs, x.C.energy s hs]
    rfl
  exact (marginalGraph x.C.charge measurable_fst (powerMeas m) v z).mp
    ((transferGraph (B := x.D.energy) (L := E) (U := LinearIsometryEquiv.refl ℂ x.H.E)
      hLaw (powerMeas m) v z).mp h)

private theorem normalized_charge_symbol_le {l t : ℝ} {C : Four} {M : ℝ}
    (hl : 1 ≤ l) (hs : 1 ≤ l*t^2) (hM : 0 ≤ M) (hC : ‖C‖ ≤ l*M)
    {p : Four} (hp : p ∈ cone) :
    1 + ‖(t^2)⁻¹ • (p - C)‖ ≤ ((2+M)*l^2) * (1+p.1) := by
  have hMomentum : ‖p.2‖ ≤ p.1 := hp
  have he : 0 ≤ p.1 := (norm_nonneg p.2).trans hMomentum
  have hNorm : ‖p‖ ≤ p.1 := by
    change max ‖p.1‖ ‖p.2‖ ≤ p.1
    rw [Real.norm_of_nonneg he]
    exact max_le le_rfl hMomentum
  have ht : 0 < t^2 := by
    have h := zero_lt_one.trans_le hs
    exact pos_of_mul_pos_right h (zero_le_one.trans hl)
  have hInv : (t^2)⁻¹ ≤ l := by
    apply (inv_le_iff_one_le_mul₀ ht).mpr
    exact (mul_comm l (t^2)) ▸ hs
  have hl₂ : l ≤ l^2 := by nlinarith
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  calc
    _ ≤ 1 + l*(p.1 + l*M) := by
      exact add_le_add le_rfl (mul_le_mul hInv
        ((norm_sub_le p C).trans (add_le_add hNorm hC))
        (norm_nonneg _) (zero_le_one.trans hl))
    _ = 1 + l*p.1 + l^2*M := by ring
    _ ≤ l^2 + l^2*p.1 + l^2*M :=
      add_le_add (add_le_add (hl.trans hl₂) (mul_le_mul_of_nonneg_right hl₂ he)) le_rfl
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg l) he, mul_nonneg hM he,
      mul_nonneg (sq_nonneg l) (mul_nonneg hM he)]

/-- Every fixed centred radial power on the vacuum exit is bounded by a
polynomial in the dilation. The centre and normalization are the same as for the
limiting mixed moments. -/
theorem largePhysicalRestore_moment_radial_of_vacuum (w : Field x) {d : History}
    (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop atTop)
    (hVac : ExitVacuumPrices w d L b)
    {r : Amp} {C : ℕ → Four}
    (hCentre : Tendsto (fun n => (L n*b n^4)⁻¹ • C n) atTop (𝓝 (meanCharge c r)))
    (k : ℕ) : ∃ K ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∀ᶠ n in atTop, ∃ z,
      Graph (x.C.charge.mult fun p =>
        (((1 + ‖(b n ^ 2)⁻¹ • (p - C n)‖) ^ k : ℝ) : ℂ))
        (exitRun w d (L n) (b n) x.o) z ∧ ‖z‖ ≤ K * (L n)^q := by
  let m := (k : ℝ)+1
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨A,hA,q₀,hq₀,hEnergy⟩ := hVac m hm
  obtain ⟨M,hM,hCentreB⟩ := largeCharge_centre_bounds hsmall hs hCentre
  let q := (2*k : ℝ) + q₀
  have hq : 0 ≤ q := add_nonneg (by positivity) hq₀
  refine ⟨(2+M)^k*A, by positivity,q,hq,?_⟩
  have hAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa using (tendsto_nhds_of_tendsto_nhdsWithin hsmall.2).abs
  filter_upwards [hEnergy, hCentreB, hsmall.1.eventually_ge_atTop 1, hs.eventually_ge_atTop 1,
    hAbs.eventually (ge_mem_nhds zero_lt_one)] with n hEnergy hCentreB hL hCount hb
  let v := exitRun w d (L n) (b n) x.o
  let T (p : Four) : Four := (b n ^ 2)⁻¹ • (p - C n)
  have hT : Measurable T := by dsimp [T]; fun_prop
  have hLp := zero_lt_one.trans_le hL
  have hb₂ : b n^2 ≤ 1 := by nlinarith [sq_abs (b n), abs_nonneg (b n)]
  have hb₄ : b n^4 ≤ 1 := by nlinarith [sq_nonneg (b n)]
  have hC : ‖C n‖ ≤ L n*M := hCentreB.1.trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hLp.le hb₄) hM)
  obtain ⟨y,hy,hyN⟩ := hEnergy
  let B := (2+M)*(L n)^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hMeas : Measurable (fun p => (((1+‖T p‖)^k : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((measurable_const.add hT.norm).pow_const _)
  obtain ⟨z,hz,hzN⟩ := graphOfDomination hMeas ((powerMeas m).comp measurable_fst)
    (physical_charge_power hy) (show 0 ≤ B^k by positivity) (by
      filter_upwards [coneAE x.C v] with p hp
      have he : 0 ≤ p.1 := (norm_nonneg p.2).trans hp
      have hE : 0 ≤ 1+p.1 := by positivity
      simp only [Function.comp_apply, powerSymbol, Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ (1+‖T p‖)^k by positivity),
        Real.norm_of_nonneg (Real.rpow_nonneg hE m)]
      calc
        _ ≤ (B*(1+p.1))^k :=
          pow_le_pow_left₀ (by positivity) (normalized_charge_symbol_le hL hCount hM hC hp) _
        _ = B^k * (1+p.1)^k := by rw [mul_pow]
        _ ≤ _ := by
          rw [← Real.rpow_natCast (1+p.1) k]
          have hbase : 1 ≤ 1+p.1 := le_add_of_nonneg_right he
          have horder : (k : ℝ) ≤ m := le_add_of_nonneg_right zero_le_one
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase horder)
            (by positivity))
  refine ⟨z,hz,hzN.trans ((mul_le_mul_of_nonneg_left hyN (by positivity)).trans_eq ?_)⟩
  have hPow : ((L n)^2)^k = (L n)^(2*(k:ℝ)) := by
    rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
  dsimp only [B,q]
  rw [mul_pow, hPow, Real.rpow_add hLp (2*(k:ℝ)) q₀]
  ring

theorem largePhysicalRestore_moment_radial (w : Field x) {d : History}
    (hd : closing c d) (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop atTop)
    (hShift : PhysicalShift w)
    (hOrder : ∀ m ≥ (0 : ℝ), QG.Scalar.Integration.PowerOrderOn x.F.energy x.energyMap univ m m)
    {r : Amp} {C : ℕ → Four}
    (hCentre : Tendsto (fun n => (L n*b n^4)⁻¹ • C n) atTop (𝓝 (meanCharge c r)))
    (k : ℕ) : ∃ K ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∀ᶠ n in atTop, ∃ z,
      Graph (x.C.charge.mult fun p =>
        (((1 + ‖(b n ^ 2)⁻¹ • (p - C n)‖) ^ k : ℝ) : ℂ))
        (exitRun w d (L n) (b n) x.o) z ∧ ‖z‖ ≤ K * (L n)^q :=
  largePhysicalRestore_moment_radial_of_vacuum w hsmall hs (hShift.vacuum hd hsmall hOrder) hCentre k

end QG.Scalar.Dynamics.Radiation
