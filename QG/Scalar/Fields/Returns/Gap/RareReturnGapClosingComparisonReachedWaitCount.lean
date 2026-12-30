import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialComoving
import QG.Scalar.Fields.Transfers.MovingEnergyDilation
import QG.Scalar.Scattering.PairComparison.PairCompression
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail

/-! Energy and occupation restrictions on the literal post-kick registration column. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Scattering QG.Canonical

open private reached_wait_tail_power from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration

open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail

variable {c : Constants} {x : Realized c}

/-- The original comoving energy projection is the physical lab projection
at the rescaled ceiling. -/
theorem rareReturn_reached_comoving_cap (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) (R : ℝ) (w : x.H.E) :
    x.F.scaling L (x.F.energy.P (Iic R) ((x.F.scaling L).symm w)) =
      x.F.energy.P (Iic (R / L)) w := by
  rw [hF]
  let E := (S.fock c.hbar).energy
  let V := S.scaling L
  have h := moving_free_energy_gate_dilation c S hL
    (indBB (measurableSet_Iic (a := R / L))) (V.symm w)
  have hSymbol : (fun t : ℝ => ind (Iic (R / L)) (t / L)) = ind (Iic R) := by
    funext t
    simp only [ind, indicator, mem_Iic, div_le_div_iff_of_pos_right hL, Pi.one_apply]
  change E.bounded (ind (Iic (R / L))) (V (V.symm w)) =
    V (E.bounded (fun t => ind (Iic (R / L)) (t / L)) (V.symm w)) at h
  rw [hSymbol, V.apply_symm_apply, boundedInd E measurableSet_Iic,
    boundedInd E measurableSet_Iic] at h
  exact h.symm

/-- If every occupied momentum is above a physical floor, the energy cap
induces an exact count cap. The floor is a sector support premise on the
column itself. -/
theorem rareReturn_reached_count_of_energy_cap {r D : ℝ} {N : ℕ} {w : x.H.E}
    (hr : 0 < r) (hN : D ≤ c.hbar * r * (N : ℝ))
    (hFloor : ∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, ‖k j‖ < r) → x.F.wave n w k = 0) :
    finiteCount x N (x.F.energy.P (Iic D) w) := by
  classical
  apply (finiteCount_iff N _).mpr
  intro n hn
  rw [x.F.totalEnergy _ measurableSet_Iic]
  filter_upwards [x.F.particles _ (measurable_fst (measurableSet_Iic (a := D))) n w,
    hFloor n] with k hk hFloorK
  by_cases h : ∃ j : Fin n, ‖k j‖ < r
  · simp [hk, hFloorK h]
  · have hEnergy : c.hbar * r * (n : ℝ) ≤ (freeTotal c.hbar k).1 := by
      rw [freeTotal_time]
      calc
        c.hbar * r * (n : ℝ) = ∑ _j : Fin n, c.hbar * r := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (le_of_not_gt fun hj => h ⟨j, hj⟩) c.quantum.le
    have hAbove : D < (freeTotal c.hbar k).1 := hN.trans_lt
      ((mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hn) (mul_pos c.quantum hr)).trans_le hEnergy)
    simp [hk, hAbove.not_ge]

/-- The radial contribution on the energy-capped column has the existing
homogeneous fixed-count price when the whole incoming column has a
one-particle momentum floor. The count may depend on the chosen cap. -/
theorem rareReturn_reached_radial_cap {p : Packets x} {A : CollisionData} {f : Factors x}
    (radial : RadialProduct.Data p A f) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {N b : ℕ} {a h₀ C L R r : ℝ} (ha : 0 ≤ a) (hL : 0 < L) (hR : 0 < R) (hr : 0 < r)
    (h₀B : h₀ < c.mass * radial.M.B) (hCut : R / L ≤ h₀)
    (hCount : R / L ≤ c.hbar * r * (N : ℝ))
    (hRate : RareReturnLowerFixedCount radial N a h₀ C b) {w : x.H.E}
    (hFloor : ∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, ‖k j‖ < r) → x.F.wave n w k = 0)
    (inv : Bool) :
    let w₀ := x.F.scaling L (x.F.energy.P (Iic R) ((x.F.scaling L).symm w))
    let U := if inv then f.radial.symm else f.radial
    x.F.energy.graphBound a ((x.F.scaling L).symm (U w₀ - w₀))
      ((2^a * (1 + R^a) * C * R * (1 + |Real.log (R/L)|)^b * ‖w₀‖) / L) := by
  intro w₀ U
  have hCap : w₀ = x.F.energy.P (Iic (R/L)) w := rareReturn_reached_comoving_cap S hF hL R w
  have hEnergy : boundedEnergy x (R / L) w₀ := by
    rw [hCap]
    change (x.F.energy.P (Iic (R/L)) * x.F.energy.P (Iic (R/L))) w = _
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hN : finiteCount x N w₀ :=
    hCap.symm ▸ rareReturn_reached_count_of_energy_cap hr hCount hFloor
  exact rareReturn_radial_fixedCount_comoving radial S hF ha hL hR h₀B hCut hRate hEnergy hN inv

/-- The radial estimate takes the exact jointly capped column, with the
same projection pair used in the registration split. -/
theorem rareReturn_reached_radial_count_cap {p : Packets x} {A : CollisionData} {f : Factors x}
    (radial : RadialProduct.Data p A f) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {N b : ℕ} {a h₀ C L R : ℝ} (ha : 0 ≤ a) (hL : 0 < L) (hR : 0 < R)
    (h₀B : h₀ < c.mass * radial.M.B) (hCut : R / L ≤ h₀)
    (hRate : RareReturnLowerFixedCount radial N a h₀ C b) (w : x.H.E) (inv : Bool) :
    let w₀N := x.F.number.P (Iic (N : ℝ)) (x.F.energy.P (Iic (R/L)) w)
    let U := if inv then f.radial.symm else f.radial
    x.F.energy.graphBound a ((x.F.scaling L).symm (U w₀N - w₀N))
      ((2^a * (1 + R^a) * C * R * (1 + |Real.log (R/L)|)^b * ‖w₀N‖) / L) := by
  intro w₀N U
  have hw : w₀N = compressionInput x (R/L) N w :=
    DFunLike.congr_fun (number_energy_commute x N (R/L)).eq w
  rw [hw]
  exact rareReturn_radial_fixedCount_comoving radial S hF ha hL hR h₀B hCut hRate
    (compressionInput_energy (R/L) N w) (compressionInput_count (R/L) N w) inv

private theorem reached_wait_capped_power {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    {R q : ℝ} (hR : 0 ≤ R) (hq : 0 ≤ q) {v : H.E} (hv : E.P (Iic R) v = v) :
    E.graphBound q v ((1 + R)^q * ‖v‖) := by
  have hSupport : ∀ᵐ e ∂E.law v, e ∈ Iic R := by
    rw [← hv, projLaw E measurableSet_Iic]
    exact ae_restrict_mem measurableSet_Iic
  exact graphOfDomination (powerMeas q) bbOne.1 (graphOne E v)
    (Real.rpow_nonneg (by positivity) _) (by
      filter_upwards [hSupport, positiveAE hE v] with e he he₀
      simp only [powerSymbol, Complex.norm_real, Pi.one_apply, norm_one, mul_one,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + e) _)]
      exact Real.rpow_le_rpow (by positivity) (add_le_add_right (show e ≤ R from he) 1) hq)

/-- After the energy cut, an occupation graph pays for discarding the
high-count part. Both the retained column and the number moment use the
same physical free Fock space as the uncut registration. -/
theorem rareReturn_closing_reached_count_split {f : Factors x}
    (hAssigned : Assigned x f) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧
      ∀ {L R : ℝ}, 1 ≤ L → 0 ≤ R → ∀ (N p : ℕ) {w : x.H.E} {G J : ℝ},
        let w₀ := x.F.energy.P (Iic (R / L)) w
        let w₀N := x.F.number.P (Iic (N : ℝ)) w₀
        x.F.number.graphBound p w₀ G →
        x.F.energy.graphBound (1/2) (rareReturn_mapDefect x L w₀N) J →
        x.F.energy.graphBound (1/2) (rareReturn_mapDefect x L w₀)
          (J + (Real.sqrt L * C * (1+R)^(m : ℝ) + (1+R)^(1/2 : ℝ)) *
            (1+(N : ℝ))^(-(p : ℝ)) * G) := by
  obtain ⟨m, C, hC, hMap⟩ := rareReturn_closing_registered_scaled_map hAssigned S hF
    (p := (1/2)) (by norm_num)
  refine ⟨m, C, hC, ?_⟩
  intro L R hL hR N p w G J w₀ w₀N hNumber hLow
  let E := x.F.energy
  let D := (x.F.scaling L).symm
  let U := x.J.trans x.energyMap
  let P := E.P (Iic (R/L))
  let Q := x.F.number.P (Iic (N : ℝ))
  let v := w₀ - w₀N
  have hnorm : ‖D v‖ ≤ (1+(N : ℝ))^(-(p : ℝ)) * G := by
    rw [D.norm_map]
    have hQ : v = x.F.number.P (Ioi (N : ℝ)) w₀ := by
      exact sub_eq_iff_eq_add.mpr ((add_comm _ _).trans
        (rareReturn_spectral_compl x.F.number (N : ℝ) w₀)).symm
    have hPos : x.F.number.nonnegative := by
      apply ContinuousLinearMap.ext
      intro u
      apply wave_extensionality x.F
      intro n
      have hZero : x.F.wave n 0 =ᵐ[volume] 0 := by
        rw [hF]
        exact wave_zero S n
      filter_upwards [x.F.count (Iio 0) measurableSet_Iio n u, hZero] with k hk hz
      have hn : (n : ℝ) ∉ Iio (0 : ℝ) := by
        change ¬ (n : ℝ) < 0
        exact not_lt.mpr (Nat.cast_nonneg n)
      simpa only [zero_apply, hz, Pi.zero_apply, ite_eq_right hn] using hk
    obtain ⟨y, hy, hny⟩ := hNumber
    have hy' : Graph (x.F.number.power (0+(p : ℝ))) w₀ y := by simpa only [zero_add] using hy
    obtain ⟨z, hz, hnz⟩ := reached_wait_tail_power x.F.number hPos (Nat.cast_nonneg N)
      (Nat.cast_nonneg p) hy'
    rw [powerZero, ← hQ] at hz
    rw [hz]
    exact hnz.trans (mul_le_mul_of_nonneg_left hny (by positivity))
  have hP : P w₀ = w₀ := by
    change (P * P) w = P w
    dsimp only [P]
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hPQ : P w₀N = w₀N := by
    change (P * Q) w₀ = Q w₀
    rw [(number_energy_commute x N (R/L)).symm.eq]
    exact congrArg Q hP
  have hPv : P v = v := by dsimp only [v]; rw [map_sub, hP, hPQ]
  have hv : E.P (Iic R) (D v) = D v := by
    apply (x.F.scaling L).injective
    rw [rareReturn_reached_comoving_cap S hF (zero_lt_one.trans_le hL), hPv,
      (x.F.scaling L).apply_symm_apply]
  have hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨ym, hym, hymN⟩ := reached_wait_capped_power E hE hR (Nat.cast_nonneg m) hv
  obtain ⟨yp, hyp, hypN⟩ := reached_wait_capped_power E hE hR (by norm_num : (0:ℝ) ≤ 1/2) hv
  obtain ⟨yu, hyu, hyuN⟩ := hMap hL hym
  change Graph (E.power (1/2)) (D (U v)) yu at hyu
  have hDef : rareReturn_mapDefect x L w₀ =
      rareReturn_mapDefect x L w₀N + (D (U v) - D v) := by
    simp only [rareReturn_mapDefect, v, D, U, LinearIsometryEquiv.trans_apply, map_sub]
    abel
  obtain ⟨y₀, hy₀, hy₀N⟩ := hLow
  refine ⟨y₀ + (yu-yp), ?_, ?_⟩
  · rw [hDef]
    exact graphMem.mpr ((E.power (1/2)).graph.add_mem (graphMem.mp hy₀)
      ((E.power (1/2)).graph.sub_mem (graphMem.mp hyu) (graphMem.mp hyp)))
  · rw [max_eq_right hL, ← Real.sqrt_eq_rpow, ← mul_assoc] at hyuN
    have hu := hyuN.trans (mul_le_mul_of_nonneg_left hymN (mul_nonneg (Real.sqrt_nonneg L) hC.le))
    have hPos : 0 ≤ Real.sqrt L * C * (1+R)^(m : ℝ) + (1+R)^(1/2 : ℝ) := by positivity
    calc
      _ ≤ ‖y₀‖ + (‖yu‖ + ‖yp‖) := (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
      _ ≤ J + (Real.sqrt L * C * ((1+R)^(m : ℝ) * ‖D v‖) + (1+R)^(1/2 : ℝ) * ‖D v‖) :=
        add_le_add hy₀N (add_le_add hu hypN)
      _ = J + (Real.sqrt L * C * (1+R)^(m : ℝ) + (1+R)^(1/2 : ℝ)) * ‖D v‖ := by ring
      _ ≤ _ := by
        have hn := add_le_add_right (mul_le_mul_of_nonneg_left hnorm hPos) J
        simpa only [add_comm J, mul_assoc] using hn

/-- Remove both cutoffs on the literal registration column. The two tail
costs depend on the energy graph of the original column and the number
graph of its exact energy projection, respectively. -/
theorem rareReturn_closing_reached_registration_capped {f : Factors x}
    (hAssigned : Assigned x f) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    ∃ (mEnergy mCount : ℕ) (CEnergy CCount : ℝ), 0 < CEnergy ∧ 0 < CCount ∧
      ∀ {L R d : ℝ}, 1 ≤ L → 0 ≤ R → 0 ≤ d → ∀ (N p : ℕ) {w z : x.H.E} {G J : ℝ},
        let D := (x.F.scaling L).symm
        let w₀ := x.F.energy.P (Iic (R/L)) w
        let w₀N := x.F.number.P (Iic (N : ℝ)) w₀
        Graph (x.F.energy.power ((mEnergy : ℝ)+1+d)) (D w) z →
        x.F.number.graphBound p w₀ G →
        x.F.energy.graphBound (1/2) (rareReturn_mapDefect x L w₀N) J →
        x.F.energy.graphBound (1/2) (rareReturn_mapDefect x L w)
          (J + (Real.sqrt L * CCount * (1+R)^(mCount : ℝ) + (1+R)^(1/2 : ℝ)) *
            (1+(N : ℝ))^(-(p : ℝ)) * G + (Real.sqrt L * CEnergy + 1) * (1+R)^(-d) * ‖z‖) := by
  obtain ⟨mEnergy, CEnergy, hCE, hEnergy⟩ :=
    rareReturn_closing_reached_registration_split hAssigned S hF
  obtain ⟨mCount, CCount, hCC, hCount⟩ := rareReturn_closing_reached_count_split hAssigned S hF
  refine ⟨mEnergy, mCount, CEnergy, CCount, hCE, hCC, ?_⟩
  intro L R d hL hR hd N p w z G J D w₀ w₀N hz hNumber hLow
  have h₀ := hCount hL hR N p (w := w) hNumber hLow
  have hCap := rareReturn_reached_comoving_cap S hF (zero_lt_one.trans_le hL) R w
  exact hEnergy hL hR hd hz (hCap.symm ▸ h₀)

end QG.Scalar.Fields
