import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftRadial

/-! Signed physical free flight on the one-leg cap and the radial commutator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private energy_bounded_wave from QG.Boson.JointFlight

variable {c : Constants} {x : Realized c}

/-- Signed free flight preserves the laboratory one-leg support. -/
theorem RareReturnLegCap.free {h : ℝ} {v : x.H.E} (hv : RareReturnLegCap x h v)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (t : ℝ) :
    RareReturnLegCap x h (x.F.free t v) := by
  unfold RareReturnLegCap at hv ⊢
  rw [hF] at hv ⊢
  intro n
  change ∀ᵐ k ∂volume, (∃ i : Fin n, h < c.hbar * ‖k i‖) →
    S.wave n ((S.fock c.hbar).energy.bounded (forward c.hbar t) v) k = 0
  filter_upwards [energy_bounded_wave S (forwardBB c.hbar t) n v, hv n] with k hk hs hHard
  rw [hk, show S.wave n v k = 0 from hs hHard, smul_zero]

end QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Witness Boson Recognition Canonical Scattering QG.Spectral Fields
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

private theorem softFlight_high_tail {H : Hilbert} (E : Spectrum H) {p d : ℝ}
    (hp : 0 ≤ p) (hd : 0 ≤ d) {v z : H.E} (hz : Graph (E.power p) v z) :
    ‖E.P (Ioi d) v‖ ≤ (1+d)^(-p) * ‖z‖ := by
  let hI := indBB (measurableSet_Ioi (a := d))
  have hSymbol (e : ℝ) : ‖ind (Ioi d) e‖ ≤ (1+d)^(-p) * ‖powerSymbol p e‖ := by
    by_cases he : e ∈ Ioi d
    · have he' : d < e := he
      have hBase : 0 < 1 + e := by linarith
      simp only [ind, indicator_of_mem he, Pi.one_apply, norm_one, powerSymbol, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hBase.le p)]
      calc
        1 = (1+e)^(-p) * (1+e)^p := by rw [← Real.rpow_add hBase, neg_add_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hp))
          (Real.rpow_nonneg hBase.le p)
    · simp only [ind, indicator_of_notMem he, norm_zero]
      positivity
  obtain ⟨u, hu, hn⟩ := graphOfDomination hI.1 (powerMeas p) hz (by positivity)
    (ae_of_all _ hSymbol)
  rwa [graphUnique hu (graphBounded E hI v), boundedInd _ measurableSet_Ioi] at hn

private theorem softFlight_low (J : Unitary x.H x.H) {u y : x.H.E}
    (hy : Graph x.F.energy.operator u y) (t : ℝ) {M : ℝ}
    (hGap : ∀ s ∈ Icc (0 : ℝ) 1, ∃ e : x.H.E,
      Graph x.F.energy.operator (J (x.F.free (t*s) u)) (J (x.F.free (t*s) y) + e) ∧
      ‖e‖ ≤ M) :
    ‖x.F.free t (J u) - J (x.F.free t u)‖ ≤ |t| / c.hbar * M := by
  let τ := -t / c.hbar
  let W (a : ℝ) := unitaryPhase x.F.energy (waveBB a)
    (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hW : Stone x.F.energy W := stoneOfGroup _ fun _ _ => rfl
  have hFlight (a : ℝ) (w : x.H.E) : W a w = x.F.free (-c.hbar * a) w := by
    change x.F.energy.bounded (wave a) w = x.F.energy.bounded (forward c.hbar (-c.hbar * a)) w
    rw [waveForward c.quantum]
    congr 2
    field_simp [c.quantum.ne']
  have hTime (s : ℝ) : -c.hbar * (τ*s) = t*s := by
    dsimp only [τ]
    field_simp [c.quantum.ne']
  have hEnd : -c.hbar * τ = t := by simpa only [mul_one] using hTime 1
  have hCompare := response_stone_wait_comparison hW hW J hy τ (M := M) (by
    intro s hs
    obtain ⟨e, he, hn⟩ := hGap s hs
    simp only [hFlight, hTime]
    exact ⟨_, he, by simpa only [sub_add_cancel_left, norm_neg] using hn⟩)
  simpa only [hFlight, hEnd, τ, abs_div, abs_neg, abs_of_pos c.quantum,
    norm_sub_rev (J (x.F.free t u))] using hCompare

/-- The signed radial free-flight commutator on the full physical one-leg
cap. A fixed higher free-energy graph pays the discarded tail at any
prescribed inverse dilation order. -/
theorem softRadial_free (R : RadialProduct.Data pack collision f) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (hRadial : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R S) (j : ℕ) {loss : ℝ}
    (hloss : 0 < loss) (hloss' : loss < 1) :
    ∃ p ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ h : ℝ, 0 ≤ h → h ≤ L^(-(1/16 : ℝ)) → ∀ {v z : x.H.E},
        RareReturnLegCap x h v → Graph (x.F.energy.power p) v z → ∀ t : ℝ,
        ‖x.F.free t (f.radial v) - f.radial (x.F.free t v)‖ ≤
          K * (1 + |t| / c.hbar) * (h^(3-loss) + L^(-(j : ℝ))) * ‖z‖ := by
  obtain ⟨δ, hδ, _, A, hA, hGen⟩ := softRadial_energy R S hF hRadial hLower hUpper j hloss hloss'
  let p : ℝ := (j : ℝ)/δ
  have hp : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hδ.le
  have hMass := planck_pos c
  let B := c.mass^(-p)
  have hB : 0 ≤ B := Real.rpow_nonneg hMass.le _
  refine ⟨p, hp, A + 2*B, by positivity, ?_⟩
  filter_upwards [hGen, eventually_ge_atTop (1 : ℝ)] with L hGen hL
  intro h hh hScale v z hSoft hz t
  let E := x.F.energy
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let d := c.mass * L^δ
  have hd : 0 < d := mul_pos hMass (Real.rpow_pos_of_pos hL₀ _)
  let u := E.P (Iic d) v
  let w := E.P (Ioi d) v
  have hSplit : u + w = v := by
    simpa only [u, w, E, compl_Iic] using response_projection_complement (Iic d) measurableSet_Iic v
  have hCap : boundedEnergy x d u := by
    change (E.P (Iic d) * E.P (Iic d)) v = u
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hU : RareReturnLegCap x h u := hSoft.projection measurableSet_Iic
  have hUNorm : ‖u‖ ≤ ‖z‖ := (response_projection_contract E measurableSet_Iic v).trans
    (powerExpansive (Boson.freeOrbit x.F c.quantum).positive hp hz)
  let y := coarseFreeEnergy x (d/32) u
  have hy : Graph E.operator u y := by
    have hCut : 32*(d/32) = d := by ring
    simpa only [hCut] using coarseFreeEnergy_graph x (b := d/32) (by positivity) v
  let ε := h^(3-loss) + L^(-(j : ℝ))
  have hε : 0 ≤ ε := add_nonneg (Real.rpow_nonneg hh _) (Real.rpow_nonneg hL₀.le _)
  let a := |t|/c.hbar
  have ha : 0 ≤ a := div_nonneg (abs_nonneg _) c.quantum.le
  let D (r : x.H.E) := x.F.free t (f.radial r) - f.radial (x.F.free t r)
  have hLow : ‖D u‖ ≤ a * (A * ε * ‖z‖) := by
    apply softFlight_low f.radial hy t
    intro s _
    have hy' : Graph E.operator (x.F.free (t*s) u) (x.F.free (t*s) y) :=
      boundedPreserves freqMeas (forwardBB c.hbar (t*s)) hy
    obtain ⟨e, he, hn⟩ := hGen h hh hScale (hU.free S hF (t*s))
      (response_free_boundedEnergy (t*s) hCap) hy'
    refine ⟨e, he, hn.trans ?_⟩
    change A * ε * ‖lowerClock_freeUnitary x (t*s) u‖ ≤ A * ε * ‖z‖
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_left hUNorm (mul_nonneg hA hε)
  have hPrice : (1+d)^(-p) ≤ B * L^(-(j : ℝ)) := by
    calc
      _ ≤ d^(-p) := Real.rpow_le_rpow_of_nonpos hd (by linarith) (neg_nonpos.mpr hp)
      _ = _ := by
        have hExp : δ * (-p) = -(j : ℝ) := by dsimp only [p]; field_simp [hδ.ne']
        dsimp only [d, B]
        rw [Real.mul_rpow hMass.le (Real.rpow_nonneg hL₀.le _), ← Real.rpow_mul hL₀.le, hExp]
  have hTail : ‖D w‖ ≤ 2 * (B * L^(-(j : ℝ)) * ‖z‖) := by
    calc
      _ ≤ 2 * ‖w‖ := by
        change ‖lowerClock_freeUnitary x t (f.radial w) - f.radial (lowerClock_freeUnitary x t w)‖ ≤ _
        simpa only [LinearIsometryEquiv.norm_map, two_mul] using
          norm_sub_le (lowerClock_freeUnitary x t (f.radial w)) (f.radial (lowerClock_freeUnitary x t w))
      _ ≤ _ := mul_le_mul_of_nonneg_left ((softFlight_high_tail E hp hd.le hz).trans
        (mul_le_mul_of_nonneg_right hPrice (norm_nonneg _))) (by norm_num)
  have hSum : D v = D u + D w := by
    rw [← hSplit]
    change lowerClock_freeUnitary x t (f.radial (u+w)) -
      f.radial (lowerClock_freeUnitary x t (u+w)) = _
    simp only [D, show ∀ r, x.F.free t r = lowerClock_freeUnitary x t r from fun _ => rfl, map_add]
    abel
  have hA₁ : a * (A * ε * ‖z‖) ≤ (1+a) * (A * ε * ‖z‖) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hB₁ : 2 * (B * L^(-(j : ℝ)) * ‖z‖) ≤ (1+a) * (2*B * ε * ‖z‖) := by
    have hRate : L^(-(j : ℝ)) ≤ ε := le_add_of_nonneg_left (Real.rpow_nonneg hh _)
    calc
      _ ≤ 2 * (B * ε * ‖z‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRate hB) (norm_nonneg _)) (by norm_num)
      _ = 1 * (2*B * ε * ‖z‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  change ‖D v‖ ≤ (A+2*B) * (1+a) * ε * ‖z‖
  rw [hSum]
  calc
    _ ≤ ‖D u‖ + ‖D w‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add (hLow.trans hA₁) (hTail.trans hB₁)).trans_eq (by ring)

end QG.Scalar.Dynamics.Radiation
