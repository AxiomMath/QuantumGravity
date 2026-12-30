import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingOrbitCentre
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerSquare
import QG.Scalar.Fields.Operators.ClosedFormSpectrum
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs

/-! Rapid comoving graph errors for a unitary which fixes the joint pulse cap. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private boundedAdd from QG.Spectral.Continuous
open private commute_of_waves from QG.Scalar.Fields.Operators.ClosedFormSpectrum
open private reached_projection_contract from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry
open private reached_wait_tail_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private movingOrbit_pulse_displacement from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingOrbitCentre

set_option autoImplicit false

variable {H : Hilbert} {c : Constants}

private theorem movingFix_joint_tail (S : Sectors H) (c : Constants) (U : Unitary H H)
    (e s : ℝ) (u : H.E)
    (hFix : ∀ v, (S.fock c.hbar).energy.P (Iic e) v = v →
      ((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Iio s) v = v → U v = v) :
    ‖U u-u‖ ≤ 2*(‖(S.fock c.hbar).energy.P (Ioi e) u‖ +
      ‖((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Ici s) u‖) := by
  let E := (S.fock c.hbar).energy
  let Q := (relativeEntry_countSquareEnergy c.hbar).spectral S
  let P := E.P (Iic e)
  let T := Q.P (Iio s)
  have hComm : Commute P T := by
    rw [show T = Q.bounded (ind (Iio s)) from (boundedInd Q measurableSet_Iio).symm]
    exact commute_of_waves Q P (fun t => ContinuousLinearMap.ext
      (relativeEntry_countEnergySquare_commutes S measurableSet_Iic t)) (indBB measurableSet_Iio)
  let a := P (T u)
  have hPa : P a = a := by
    change (P * P) (T u) = P (T u)
    rw [show P * P = P by dsimp only [P]; rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]]
  have hTa : T a = a := by
    change (T * P) (T u) = P (T u)
    rw [DFunLike.congr_fun hComm.eq.symm (T u)]
    change P ((T*T) u) = P (T u)
    rw [show T*T = T by dsimp only [T]; rw [← Q.inter _ _ measurableSet_Iio measurableSet_Iio, inter_self]]
  have hu : U a = a := hFix a hPa hTa
  have hQSum : T u + Q.P (Ici s) u = u := by
    have he : ind (Iio s) + ind (Ici s) = (1 : ℝ → ℂ) := by
      funext x
      by_cases hx : x < s
      · simp [ind, hx, not_le_of_gt hx]
      · simp [ind, hx, le_of_not_gt hx]
    rw [show T = Q.bounded (ind (Iio s)) from (boundedInd Q measurableSet_Iio).symm,
      ← boundedInd Q measurableSet_Ici, ← boundedAdd _ (indBB measurableSet_Iio) (indBB measurableSet_Ici),
      he, boundedOne]
  have he : u-a = E.P (Ioi e) u + P (Q.P (Ici s) u) := by
    have hPe : u-P u = E.P (Ioi e) u := by
      calc
        _ = (P u + E.P (Ioi e) u) - P u :=
          congrArg (fun z => z - P u) (rareReturn_spectral_compl E e u).symm
        _ = _ := by abel
    have hQe : u-T u = Q.P (Ici s) u := by
      calc
        _ = (T u + Q.P (Ici s) u) - T u := congrArg (fun z => z - T u) hQSum.symm
        _ = _ := by abel
    rw [← hPe, ← hQe,map_sub]
    dsimp only [a]
    abel
  calc
    _ = ‖U (u-a) - (u-a)‖ := by rw [map_sub, hu]; congr 1; abel
    _ ≤ 2*‖u-a‖ := by rw [two_mul]; simpa only [U.norm_map] using norm_sub_le (U (u-a)) (u-a)
    _ ≤ _ := by
      rw [he]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add le_rfl (reached_projection_contract E measurableSet_Iic _))) (by norm_num)

private theorem movingFix_energy_tail (E : Spectrum H) (hE : E.nonnegative)
    {L B : ℝ} (hL : 0 < L) {k : ℕ} {v : H.E}
    (hTop : E.graphBound k v (B)) :
    ‖E.P (Ioi (L^(1/100:ℝ))) v‖ ≤ L^(-(k:ℝ)/100)*B := by
  obtain ⟨z, hz, hzN⟩ := hTop
  have hD : 0 < L^(1/100:ℝ) := Real.rpow_pos_of_pos hL _
  obtain ⟨w, hw, hwN⟩ := reached_wait_tail_power E hE hD.le (Nat.cast_nonneg k)
    (by simpa only [zero_add] using hz : Graph (E.power (0+(k:ℝ))) v z)
  rw [← (powerZero _ _ _).mp hw] at hwN
  have hP : (1+L^(1/100:ℝ))^(-(k:ℝ)) ≤ L^(-(k:ℝ)/100) := by
    rw [show -(k:ℝ)/100 = (1/100)*(-(k:ℝ)) by ring, Real.rpow_mul hL.le]
    exact Real.rpow_le_rpow_of_nonpos hD (le_add_of_nonneg_left zero_le_one)
      (neg_nonpos.mpr (Nat.cast_nonneg k))
  exact hwN.trans ((mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hzN (Real.rpow_nonneg hL.le _)))

set_option maxHeartbeats 2000000 in
/-- A fixed joint-cap unitary becomes the identity in every fixed comoving
energy graph at any prescribed inverse power of the dilation. -/
theorem pulseCentre_fixed_joint_graph {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (U : Unitary x.H x.H)
    (hU : GraphControl x.F.energy U)
    (hFix : ∀ᶠ L : ℝ in atTop, ∀ u : x.H.E,
      x.F.energy.P (Iic (L^(1/100:ℝ))) u = u →
      ((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Iio (L^(-1/8:ℝ))) u = u → U u = u)
    (M : ℕ → ℝ) (m j : ℕ) :
    ∃ k : ℕ, m ≤ k ∧ ∀ᶠ L : ℝ in atTop, ∀ {y}, PulseCentre c L M y →
      ∀ {R : ℝ}, 1 ≤ R → R ≤ L^(901/1000:ℝ) → ∀ {v : x.H.E} {B : ℝ}, ‖v‖ ≤ B →
      x.F.energy.graphBound k v (B*R^k) →
      let D := (S.displacement (L • toAmp c y)).trans (S.scaling L)
      x.F.energy.graphBound m (D.symm (U (D v)) - v) (L^(-(j:ℝ))*B) ∧
      x.F.energy.graphBound m (D.symm (U (D v))) (3*B*R^m) := by
  rw [hF] at hU
  simp only [hF] at hFix ⊢
  let E := (S.fock c.hbar).energy
  let n := m+1
  let a := j+n+1
  let h := j+a*m+1
  obtain ⟨p,C,_,hC,hRun⟩ := hU n (Nat.cast_nonneg n)
  obtain ⟨p₀,hp₀⟩ := exists_nat_ge p
  let k := max (200*(h+1)) (max p₀ n)
  have hpk : p ≤ (k:ℝ) := hp₀.trans (by exact_mod_cast (show p₀ ≤ k by dsimp only [k]; omega))
  have hnk : n ≤ k := by dsimp only [k]; omega
  have hmk : m ≤ k := by dsimp only [n] at hnk; omega
  have hhk : 100*h ≤ k := by dsimp only [k]; omega
  have hsk : 200*(h+1) ≤ k := le_max_left _ _
  obtain ⟨A,hA,hLab⟩ := pulseCentre_lab (x := x) S M k
  obtain ⟨C₁,hC₁,hMove⟩ := movingOrbit_pulse_displacement S c M n
  let K := C₁*(C*A)+2
  refine ⟨k,hmk,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), hFix, pulseCentre_square S c M h,
    eventually_ge_atTop (4*A+K)] with L hL hFix hSquare hLarge
  intro y hy R hR hRange v B hv hTop
  let D := (S.displacement (L • toAmp c y)).trans (S.scaling L)
  have hL₀ := zero_lt_one.trans_le hL
  have hR₀ := zero_le_one.trans hR
  have hB := (norm_nonneg _).trans hv
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  let u := D v
  let z := D.symm (U u)
  let w := z-v
  have hR₁ : R ≤ L := hRange.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
      (by norm_num : (901/1000:ℝ) ≤ 1))
  have hRL : R ≤ L^(181/200:ℝ) := hRange.trans
    (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  obtain ⟨t,ht,htN⟩ := id hTop
  have hLabTop : E.graphBound k u (A*B) := hLab hL hy hv
    ⟨t,ht,htN.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀ hR₁ _) hB)⟩
  have hSquareTail : ‖((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Ici (L^(-1/8:ℝ))) u‖ ≤
      L^(-(h:ℝ))*B :=
    hSquare hy hsk hv ⟨t,ht,htN.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀ hRL _) hB)⟩
  have hEtail : ‖E.P (Ioi (L^(1/100:ℝ))) u‖ ≤ L^(-(h:ℝ))*(A*B) := by
    have hh' : (100:ℝ)*(h:ℝ) ≤ (k:ℝ) := by exact_mod_cast hhk
    exact (movingFix_energy_tail E hE hL₀ hLabTop).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL (by linarith [hh']))
        (mul_nonneg (zero_le_one.trans hA) hB))
  have hNorm : ‖w‖ ≤ (4*A) * (L^(-(h:ℝ))*B) := by
    have hPull : w = D.symm (U u-u) := by
      dsimp only [w,z]
      rw [map_sub, show D.symm u = v from D.symm_apply_apply v]
    rw [hPull, LinearIsometryEquiv.norm_map]
    refine (movingFix_joint_tail S c U _ _ u hFix).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hEtail hSquareTail) (by norm_num)).trans ?_)
    have hW : 0 ≤ L^(-(h:ℝ))*B := by positivity
    nlinarith [le_mul_of_one_le_left hW hA]
  obtain ⟨t₀, ht₀, ht₀N⟩ := hLabTop
  obtain ⟨t₁, ht₁, ht₁N⟩ := powerMono hE hpk ht₀
  have hULab : E.graphBound n (U u) (C*A*B) := by
    obtain ⟨s,hs,hsN⟩ := hRun ⟨u, ht₁.1⟩
    have he : E.power p ⟨u, ht₁.1⟩ = t₁ := graphUnique ⟨ht₁.1,rfl⟩ ht₁
    rw [he] at hsN
    exact ⟨s, hs, hsN.trans ((mul_le_mul_of_nonneg_left (ht₁N.trans ht₀N) hC.le).trans_eq
      (by ring))⟩
  let Dlab := S.displacement (dilate L (L • toAmp c y))
  have hDlab (v : x.H.E) : D v = Dlab (S.scaling L v) :=
    S.scaling_displacement hL₀ (line_valid hy.amplitude L) v
  have hDlabInv (v : x.H.E) : D.symm v = (S.scaling L).symm (Dlab.symm v) := by
    apply D.injective
    rw [LinearIsometryEquiv.apply_symm_apply, hDlab, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hUC : ‖U u‖ ≤ C*A*B := by
    obtain ⟨s, hs, hsN⟩ := hULab
    exact (powerExpansive hE (Nat.cast_nonneg n) hs).trans hsN
  obtain ⟨s,hs,hsN⟩ := (hMove hL hy hUC hULab).2
  have hZhi : E.graphBound n z (C₁*(C*A)*B*L^n) := by
    obtain ⟨b,hb,hbN⟩ := sharpReturn_inverseScaling_power c S hL₀ (Nat.cast_nonneg n) hs
    rw [max_eq_right hL, Real.rpow_natCast] at hbN
    rw [show z = (S.scaling L).symm (Dlab.symm (U u)) from hDlabInv _]
    exact ⟨b,hb,hbN.trans ((mul_le_mul_of_nonneg_left hsN (by positivity)).trans_eq (by ring))⟩
  have hVhi := softBall_intermediate E hE hR hv hTop (p := n) (Nat.cast_nonneg n)
    (by exact_mod_cast hnk)
  have hHigh : E.graphBound n w (K*B*L^n) := by
    obtain ⟨b,hb,hbN⟩ := hZhi
    obtain ⟨s,hs,hsN⟩ := hVhi
    rw [Real.rpow_natCast] at hsN
    exact ⟨b-s, graphSub hb hs, (norm_sub_le _ _).trans
      ((add_le_add hbN (hsN.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hR₀ hR₁ _) (by positivity)))).trans_eq (by dsimp only [K]; ring))⟩
  let T := L^(a:ℝ)-1
  have hT : 0 ≤ T := sub_nonneg.mpr (Real.one_le_rpow hL (Nat.cast_nonneg a))
  have hProj : ∀ᵐ e ∂E.law (E.P (Icc 0 T) w), e ≤ T := by
    rw [projLaw E measurableSet_Icc]
    exact (ae_restrict_mem measurableSet_Icc).mono fun _ he => he.2
  obtain ⟨s,hs,hsN⟩ := positivePower_of_upper_support E hE (Nat.cast_nonneg m) hT hProj
  have hLo : E.graphBound m (E.P (Icc 0 T) w) ((1+T)^(m:ℝ)*((4*A)*(L^(-(h:ℝ))*B))) :=
    ⟨s,hs,hsN.trans (mul_le_mul_of_nonneg_left
      ((reached_projection_contract E measurableSet_Icc w).trans hNorm) (by positivity))⟩
  obtain ⟨b', hb', hb'N⟩ := rareReturn_power_of_low_and_high E hE hT
    (by exact_mod_cast (show m ≤ n by dsimp only [n]; omega)) hLo hHigh
  have hRate : (1+T)^(m:ℝ)*((4*A)*(L^(-(h:ℝ))*B)) + (1+T)^((m:ℝ)-n)*(K*B*L^n) ≤
      L^(-(j:ℝ))*B := by
    rw [show 1+T = L^(a:ℝ) by dsimp only [T]; ring, ← Real.rpow_mul hL₀.le,
      ← Real.rpow_mul hL₀.le, ← Real.rpow_natCast L n]
    have hf : (a:ℝ)*(m:ℝ) + -(h:ℝ) = -((j:ℝ)+1) := by dsimp only [h]; push_cast; ring
    have hg : (a:ℝ)*((m:ℝ)-n)+(n:ℝ) = -((j:ℝ)+1) := by
      dsimp only [a,n]
      push_cast
      ring
    calc
      _ = (4*A+K) * (L^(-((j:ℝ)+1))*B) := by
        rw [show L^((a:ℝ)*(m:ℝ)) * ((4*A)*(L^(-(h:ℝ))*B)) =
            (4*A)*B*(L^((a:ℝ)*(m:ℝ))*L^(-(h:ℝ))) by ring,
          show L^((a:ℝ)*((m:ℝ)-n)) * (K*B*L^(n:ℝ)) =
            K*B*(L^((a:ℝ)*((m:ℝ)-n))*L^(n:ℝ)) by ring,
          ← Real.rpow_add hL₀, ← Real.rpow_add hL₀, hf,hg]
        ring
      _ ≤ L * (L^(-((j:ℝ)+1))*B) := mul_le_mul_of_nonneg_right hLarge (by positivity)
      _ = _ := by
        nth_rw 1 [← Real.rpow_one L]
        rw [← mul_assoc, ← Real.rpow_add hL₀, show 1 + -((j:ℝ)+1) = -(j:ℝ) by ring]
  refine ⟨⟨b',hb',hb'N.trans hRate⟩,?_⟩
  obtain ⟨s',hs',hs'N⟩ := softBall_intermediate E hE hR hv hTop
    (Nat.cast_nonneg m) (by exact_mod_cast hmk : (m:ℝ) ≤ k)
  rw [Real.rpow_natCast] at hs'N
  have hSum : w+v = z := by dsimp only [w]; abel
  have hOut := graphMem.mpr ((E.power (m:ℝ)).graph.add_mem (graphMem.mp hb') (graphMem.mp hs'))
  change E.graphBound (m : ℝ) z (3*B*R^m)
  rw [← hSum]
  refine ⟨b'+s',hOut,(norm_add_le _ _).trans ((add_le_add (hb'N.trans hRate) hs'N).trans ?_)⟩
  have hLast : L^(-(j:ℝ))*B ≤ B*R^m :=
    (mul_le_of_le_one_left hB (Real.rpow_le_one_of_one_le_of_nonpos hL
      (neg_nonpos.mpr (Nat.cast_nonneg j)))).trans
      (le_mul_of_one_le_right hB (one_le_pow₀ hR))
  linarith

end QG.Scalar.Dynamics.Radiation
