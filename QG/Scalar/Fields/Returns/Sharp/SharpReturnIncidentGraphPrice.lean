import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs
import QG.Scalar.Fields.Occupation.SpatialEnergy

/-! The incident price uses the narrow true-energy strip and only a
polynomial-order estimate on the high tail. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral

private theorem positivePower_of_upper_support {H : Hilbert} (A : Spectrum H)
    (hA : A.nonnegative) {p d : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) {v : H.E}
    (hv : ∀ᵐ e ∂A.law v, e ≤ d) : A.graphBound p v ((1+d)^p * ‖v‖) := by
  refine graphOfDomination (powerMeas p) bbOne.1 (graphOne A v) (by positivity) ?_
  filter_upwards [hv, positiveAE hA v] with e he he₀
  simpa only [powerSymbol, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ 1 + e by positivity) _),
    Pi.one_apply, norm_one, mul_one] using
    Real.rpow_le_rpow (show 0 ≤ 1 + e by positivity) (add_le_add_right he 1) hp

private theorem spectralStrip_power {H : Hilbert} (A : Spectrum H) (hA : A.nonnegative)
    {p d η K : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) {I : Set ℝ}
    (hI : MeasurableSet I) (hcap : ∀ e ∈ I, e ≤ d) {v w : H.E}
    (hw : Graph (A.power (2*p)) v w) (hK : ‖w‖ ≤ K)
    (hn : ‖v - A.P I v‖ ≤ η) :
    A.graphBound p v ((1+d)^p * ‖v‖ + Real.sqrt (η*(2*K))) := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hn
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans hK
  have hproj (u : H.E) : ‖A.P I u‖ ≤ ‖u‖ := by
    have hb := boundedNorm A (indBB hI) zero_le_one fun e => by
      by_cases he : e ∈ I <;> simp [ind, he]
    rw [boundedInd A hI] at hb
    simpa only [one_mul] using (A.P I).le_of_opNorm_le hb u
  have hwr : Graph (A.power (2*p)) (v - A.P I v) (w - A.P I w) :=
    graphSub hw (projectionGraph hI (powerMeas _) hw)
  have hwrN : ‖w - A.P I w‖ ≤ 2*K := by
    have h := (norm_sub_le w (A.P I w)).trans (add_le_add hK ((hproj w).trans hK))
    simpa [two_mul] using h
  obtain ⟨y,hy,hyn⟩ := positivePower_of_upper_support A hA hp hd (v := A.P I v) (by
    rw [projLaw A hI]
    exact (ae_restrict_mem hI).mono hcap)
  obtain ⟨z,hz,hzn⟩ := powerMidpoint hA (show (0:ℝ) ≤ 2*p by positivity)
    ((powerZero A _ _).mpr rfl) hwr
  rw [show (0 + 2*p)/2 = p by ring] at hz
  have htail : ‖z‖ ≤ Real.sqrt (η*(2*K)) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (mul_nonneg hη (by positivity))]
    exact hzn.trans (mul_le_mul hn hwrN (norm_nonneg _) hη)
  have hgraph := graphMem.mpr ((A.power p).graph.add_mem (graphMem.mp hy) (graphMem.mp hz))
  rw [add_sub_cancel] at hgraph
  exact ⟨y+z,hgraph,(norm_add_le _ _).trans
    (add_le_add (hyn.trans (mul_le_mul_of_nonneg_left (hproj v) (by positivity))) htail)⟩

variable {c : Constants} {x : Realized c} {f : Factors x}
  {b : Radius} {p : Body.Calibration b}

private theorem incident_free_upper (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (i : ℕ) {v : x.H.E} (ha : 1 ≤ (i:ℝ)^4)
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
      n = i^8+i^8+3 ∧ ∀ j, frequency c (k j) ≤ 2*((i:ℝ)^4)^(-1/4 : ℝ)) :
    ∀ᵐ e ∂x.F.energy.law v, e ≤ (10*c.mass)*((i:ℝ)^4)^2 := by
  let a : ℝ := (i:ℝ)^4
  let d : ℝ := 10*a^2
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hS (n : ℕ) : ∀ᵐ k ∂volume, sumEnergy c k id ∉ Iic d → S.wave n v k = 0 := by
    filter_upwards [hv n] with k hk hbad
    funext σ
    by_contra hne
    have hne' : x.F.wave n v k σ ≠ 0 := by rw [hF]; exact hne
    obtain ⟨hn,hfreq⟩ := hk σ hne'
    have hfreq' (j : Fin n) : frequency c (k j) ≤ 2 := by
      have hpow : a^(-1/4 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
      exact (hfreq j).trans (by linarith)
    have hn' : (n:ℝ) = a^2+a^2+3 := by
      rw [hn]
      push_cast
      dsimp [a]
      ring
    apply hbad
    change (∑ j : Fin n, frequency c (k j)) ≤ d
    calc
      _ ≤ ∑ _j : Fin n, (2 : ℝ) := Finset.sum_le_sum fun j _ => hfreq' j
      _ = 2*(n:ℝ) := by simp [mul_comm]
      _ ≤ d := by
        rw [hn']
        dsimp [d]
        nlinarith [one_le_pow₀ ha (n := 2)]
  exact (freeEnergy_support S hF v measurableSet_Iic hS).mono fun e he => by
    change e / c.mass ≤ d at he
    have hb := (div_le_iff₀ hm).mp he
    convert hb using 1
    dsimp [d,a]
    ring

/-- Every fixed true-energy graph of the normalized incident rows has its
own order in the bin scale. The joined factor law is used only to obtain
some polynomial bound on the higher graph before applying the narrow strip. -/
theorem sharpReturn_incident_truePower (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hAssigned : Assigned x f) (M : Body.Assignment f p) (v : ℕ → x.H.E)
    (hRows : ∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      ‖v i‖ = 1 ∧ M.fixed (v i) = v i ∧
        M.compressed.P (Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ))) (v i) = v i)
    (hSupport : ∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (v i) k σ ≠ 0 →
        n = i^8+i^8+3 ∧ ∀ j, frequency c (k j) ≤ 2*a^(-1/4 : ℝ))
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
  obtain ⟨s,B,hs,hB,hCompare⟩ := hAssigned.2.2.2.1 (2*r) (by positivity)
  let D := B*(1+10*c.mass)^s
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let κ := 2*s+1
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨(1+2*c.mass)^r + Real.sqrt (2*D),by positivity,?_⟩
  filter_upwards [hRows,hSupport,ha.eventually (eventually_ge_atTop (2:ℝ)),
    ha.eventually (M.narrow κ hκ)] with i hrow hsup hlarge hnarrow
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
    rw [hrow.1,mul_one]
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
  have hδ : 0 ≤ δ := Real.rpow_nonneg hai.le _
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h₁ (by norm_num)
  have hη₁ : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h₁ (neg_nonpos.mpr hκ.le)
  let I := Icc (c.mass*(a i-δ-η)) (c.mass*(a i+δ+η))
  have hN' := hnarrow (a i-δ) (by constructor <;> linarith) (a i+δ)
    (by constructor <;> linarith) (by linarith) (v i) hrow.2.1 hrow.2.2
  have hN : ‖x.J (v i) - A.P I (x.J (v i))‖ ≤ η := by
    simpa only [A,I,δ,η,hrow.1,mul_one] using hN'
  obtain ⟨y,hy,hny⟩ := spectralStrip_power A hA hr (show 0 ≤ (2*c.mass)*a i by positivity)
    (I := I) measurableSet_Icc (fun e he => by
      apply he.2.trans
      calc
        c.mass * (a i+δ+η) ≤ c.mass * (2*a i) :=
          mul_le_mul_of_nonneg_left (by linarith) hm.le
        _ = (2*c.mass)*a i := by ring) hw hNorm hN
  refine ⟨y,hy,hny.trans ?_⟩
  rw [LinearIsometryEquiv.norm_map,hrow.1,mul_one,add_mul]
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

/-- The incident comparison follows from the inverse energy-map order bound
and the normalized bin, with no separate sharp input comparison. -/
theorem sharpReturn_incident_of_energyMap (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hAssigned : Assigned x f) (M : Body.Assignment f p)
    (hMap : SmallGraphLoss x.F.energy x.energyMap.symm) : SharpIncidentComparison M := by
  intro v d hd hRows hBounds n q hq ε hε
  obtain ⟨D,hD,hTrue⟩ := sharpReturn_incident_truePower S hF hAssigned M v hRows
    (hBounds.mono fun i hi k => (hi k).mono fun _ hh σ hn => ⟨(hh σ hn).1,(hh σ hn).2.1⟩)
    (add_nonneg hq hε.le)
  obtain ⟨C,hC,hCompare⟩ := hMap q hq ε hε
  let L := sharpScale n
  have hL : 0 < L := by dsimp [L,sharpScale]; positivity
  let K := (max 1 L)^q
  refine ⟨K*(C*D),?_⟩
  filter_upwards [hTrue] with i hi
  obtain ⟨w,hw,hnw⟩ := hi
  have hFwd := (transportPower (sharpReturn_energy_transport x) (q+ε) _ _).mp hw
  obtain ⟨y,hy,hny⟩ := hCompare _ _ hFwd
  rw [LinearIsometryEquiv.symm_apply_apply] at hy
  have hScale : x.F.energy.graphBound q ((x.F.scaling L).symm (x.J (v i))) (K*‖y‖) := by
    rw [hF] at hy ⊢
    exact sharpReturn_inverseScaling_power c S hL hq hy
  obtain ⟨z,hz,hnz⟩ := hScale
  refine ⟨z,hz,hnz.trans ?_⟩
  have hK : 0 ≤ K := Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  rw [LinearIsometryEquiv.norm_map] at hny
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hny.trans (mul_le_mul_of_nonneg_left hnw hC)) hK

end QG.Scalar.Fields
