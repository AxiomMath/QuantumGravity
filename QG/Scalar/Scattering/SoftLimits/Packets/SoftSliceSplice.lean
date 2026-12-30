import QG.Scalar.Scattering.Shifts.SoftShiftLinear

/-! On two sharp count-three states, the raised insertion splits into
the one-spectator band series and the cubic ordinary contribution. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private softShift_countTwo_raise from QG.Scalar.Scattering.Shifts.SoftShiftLinear
open private lowerClock_free_boundedEnergy from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds
open private lowerAngular_band_sharp from QG.Scalar.Scattering.LowerClock.LowerAngularJump
open private fastSix_positive_block_zero from QG.Scalar.Scattering.Clustering.FastSixBands
open private lowerClock_zeroLift from QG.Scalar.Scattering.LowerClock.LowerClockGatedSum

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}

private theorem softSlice_splice_ordinary (X Y : x.H.E) :
    HasSum (fun j => RadialForms.lifted x
      (RadialForms.active p ϑ (some (ActiveBands.width d j)) (ActiveBands.block d A c j 3 3))
      0 X Y)
      (RadialForms.lifted x
        (RadialForms.active p ϑ (some 1) (ordinaryBlock (r := 3) (s := 3) A c)) 0 X Y) := by
  refine (hasSum_ite_eq 0 _).congr_fun fun j => ?_
  cases j with
  | zero =>
    have hK : ActiveBands.ordinary A c 3 3 = ordinaryBlock A c := by
      funext k l i j
      exact ite_eq_left (by decide : 5 ≤ (3 : ℕ) + 3)
    simp only [ite_true, ActiveBands.width, ActiveBands.block, hK]
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero j),
      lowerClock_zeroLift p ϑ _ (fastSix_positive_block_zero A d (Or.inr ⟨rfl, rfl⟩) j) 0 X Y]

private theorem softSlice_splice_cut {D : ℝ} (hDB : D < B)
    (hcap : D ≤ c.mass * Real.exp (-(((4 : ℕ) : ℝ)^2))) {W : x.H.E}
    (hE : boundedEnergy x D W) (hW : x.F.number.P {3} W = W) :
    finiteCount x 4 W ∧ LowerClock.cut x B 4 W = W := by
  have hN := finiteCount_mono (by decide : 3 ≤ 4)
    (fastSharp_finite (i := 3) (by simpa using hW))
  exact ⟨hN, (Fields.rareReturn_lowerGate_eq_of_fixedCount hDB hcap hE hN
    (fun n hn => fastSharp_other (i := 3) (by simpa using hW) (by omega))).1⟩

set_option maxHeartbeats 1100000 in
/-- The free raised state and sharp three-particle test admit the one-spectator
entries. Their sum reads the insertion derivative up to a uniform error
that vanishes after division by the cube of the original energy ceiling. -/
theorem softSlice_splice (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ {u v : x.H.E},
      boundedEnergy x E u → boundedEnergy x E v → ‖u‖ ≤ M → ‖v‖ ≤ M →
      x.F.number.P {2} u = u → x.F.number.P {3} v = v → ∀ t s : ℝ,
      let X := x.F.free s (delayFreeConjugate x (hardShiftGatedRaising L.shifts.small.1 hp.half) t u)
      let Y := x.F.free s v
      let K (j : ℕ) := ActiveBands.block d A c j 2 2
      let w (j : ℕ) := some (ActiveBands.width d j)
      (∀ j, RadialForms.Sections x (RadialForms.active p ϑ (w j) (K j))
        (RadialForms.activeDomain p ϑ (w j) (K j)) 1 X Y) ∧
      ∃ z, HasSum (fun j => RadialForms.lifted x (RadialForms.active p ϑ (w j) (K j)) 1 X Y) z ∧
        ‖⟪Y,deriv (fun r => L.insert.run r X) 0⟫_ℂ - z‖ < ε * E^3 := by
  obtain ⟨G⟩ := hp.gated
  have hB := L.shifts.small.1
  obtain ⟨S, hS, hShift⟩ := fastShift_taylor x hB hp.half (ρ := 1/5) (by norm_num) (by norm_num)
  obtain ⟨C, hC, hOrd⟩ := fastSix_lift_bound p ϑ 1 1 (by decide)
  let cap := c.mass * Real.exp (-(((4 : ℕ) : ℝ)^2))
  let δ := min (c.mass / 4) (min (B / 2) (cap / 2))
  have hδ : 0 < δ := by
    dsimp only [δ, cap]
    positivity [planck_pos c]
  have hpow : Tendsto (fun E : ℝ => E ^ (1 - 1/5 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hcont := (Real.continuousAt_rpow_const 0 (1 - 1/5 : ℝ)
      (.inr (by norm_num))).continuousWithinAt (s := Ioi (0 : ℝ))
    simpa only [ContinuousWithinAt, Real.zero_rpow (by norm_num : (1 - 1/5 : ℝ) ≠ 0)] using hcont
  let Q := 8 * C * S * M * M
  have hQ : Tendsto (fun E : ℝ => Q * E ^ (1 - 1/5 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul Q
  filter_upwards [Ioo_mem_nhdsGT hδ, hQ.eventually_lt_const hε] with E hE hSmall
  have hE₀ : 0 < E := hE.1
  have hMass : 4 * E ≤ c.mass := by linarith [hE.2.trans_le (min_le_left _ _)]
  have hBelow := hE.2.trans_le (min_le_right (c.mass / 4) _)
  have hEB : 2 * E < B := by linarith [hBelow.trans_le (min_le_left (B / 2) (cap / 2))]
  have hCap : 2 * E ≤ cap := by linarith [hBelow.trans_le (min_le_right (B / 2) (cap / 2))]
  have hVertex : c.vertex * (2 * E) ≤ 1 := by
    have hV := hEB.trans (G.energy.2.trans_le (min_le_right _ _))
    rw [← one_div] at hV
    exact (mul_comm _ _).trans_le ((lt_div_iff₀ (vertex_pos c)).mp hV).le
  intro u v hu hv hmu hmv hnu hnv t s X Y K w
  obtain ⟨hEq, hOcc⟩ := softShift_countTwo_raise hB hp.half hnu t
  obtain ⟨hRaisedE, hRaisedNorm, _⟩ := hShift hE₀ hMass hu t
  rw [hEq] at hRaisedE hRaisedNorm hOcc
  have hXE : boundedEnergy x (2 * E) X := lowerClock_free_boundedEnergy s hRaisedE
  have hYE : boundedEnergy x (2 * E) Y :=
    boundedEnergy_mono (by linarith) (lowerClock_free_boundedEnergy s hv)
  have hX₃ : x.F.number.P {3} X = X := fastSharp_free hOcc s
  have hY₃ : x.F.number.P {3} Y = Y := fastSharp_free hnv s
  have hXN : ‖X‖ ≤ S * E ^ (1 - 1/5 : ℝ) * M := by
    dsimp only [X]
    rw [free_norm]
    exact hRaisedNorm.trans (mul_le_mul_of_nonneg_left hmu
      (mul_nonneg hS.le (Real.rpow_nonneg hE₀.le _)))
  have hYN : ‖Y‖ ≤ M := (free_norm s v).trans_le hmv
  obtain ⟨hX₄, hXcut⟩ := softSlice_splice_cut hEB hCap hXE hX₃
  obtain ⟨hY₄, hYcut⟩ := softSlice_splice_cut hEB hCap hYE hY₃
  obtain ⟨g, hg⟩ := L.insert.core X ⟨4, 2 * E, hXE, hX₄⟩
  obtain ⟨hdom, hsum⟩ := fastSplice_cut hXcut hYcut
    (L.lifted 4 (2 * E) X Y g hXE hYE hX₄ hY₄ hg)
  refine ⟨fun j => hdom j 3 (by decide) 3 (by decide) 1 (by decide), ?_⟩
  let F (j : ℕ) := RadialForms.lifted x (RadialForms.active p ϑ (w j)
    (ActiveBands.block d A c j 3 3)) 0 X Y
  let z₀ := RadialForms.lifted x
    (RadialForms.active p ϑ (some 1) (ordinaryBlock (r := 3) (s := 3) A c)) 0 X Y
  have hF : HasSum F z₀ := softSlice_splice_ordinary (p := p) (A := A) (ϑ := ϑ) (d := d) X Y
  refine ⟨⟪Y,g⟫_ℂ - z₀, (hsum.sub hF).congr_fun fun j => ?_, ?_⟩
  · have he := lowerAngular_band_sharp p A ϑ d G.energy h.ratio_eq h.mark_radius hp.rows
      j 4 3 3 X Y (by simpa using hX₃) (by simpa using hY₃)
    rw [hXcut, hYcut, ite_eq_left (show (3 : ℕ) ∈ Finset.Icc 2 4 ∧
      (3 : ℕ) ∈ Finset.Icc 2 4 by decide), show min (3 : ℕ) 3 - 1 = 2 by decide,
      Finset.sum_range_succ, Finset.sum_range_one] at he
    change _ = LowerClock.band p A ϑ d j 4 X Y - F j
    rw [he]
    change _ = F j + RadialForms.lifted x (RadialForms.active p ϑ (w j) (K j)) 1 X Y - F j
    abel
  · rw [hg.deriv, sub_sub_cancel]
    calc
      ‖z₀‖ ≤ C * (2 * E)^3 * ‖X‖ * ‖Y‖ := hOrd A (by positivity) hVertex X Y hXE hYE
      _ ≤ C * (2 * E)^3 * (S * E ^ (1 - 1/5 : ℝ) * M) * M := by gcongr
      _ = (Q * E ^ (1 - 1/5 : ℝ)) * E^3 := by dsimp only [Q]; ring
      _ < ε * E^3 := mul_lt_mul_of_pos_right hSmall (pow_pos hE₀ _)

end QG.Scalar.Scattering
