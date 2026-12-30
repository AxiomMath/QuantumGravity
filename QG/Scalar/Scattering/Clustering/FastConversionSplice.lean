import QG.Scalar.Scattering.Clustering.FastSixInsertion

/-! The odd conversion bands in the lower-clock insertion at fixed low count. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private lowerAngular_band_sharp from QG.Scalar.Scattering.LowerClock.LowerAngularJump
open private lowerClock_zeroLift from QG.Scalar.Scattering.LowerClock.LowerClockGatedSum
open private fastSix_positive_block_zero from QG.Scalar.Scattering.Clustering.FastSixBands
open private hasSum_interleave from QG.Canonical.ActiveBands

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ}

private theorem conversion_sharp_cut {E : ℝ} (hEB : E < B)
    (hcap : E ≤ c.mass * Real.exp (-(((4 : ℕ) : ℝ)^2))) {n : ℕ} (hn : n ≤ 1)
    {u : x.H.E} (hu : boundedEnergy x E u) (hnu : x.F.number.P {((2+n : ℕ) : ℝ)} u = u) :
    finiteCount x 4 u ∧ LowerClock.cut x B 4 u = u := by
  have hc := finiteCount_mono (show 2+n ≤ 4 by omega) (fastSharp_finite hnu)
  exact ⟨hc, (Fields.rareReturn_lowerGate_eq_of_fixedCount hEB hcap hu hc
    (fun _ hi => fastSharp_other hnu (by omega))).1⟩

private def conversion_ordinary (p : Packets x) (A : CollisionData) (ϑ : Cutoff)
    (u v : x.H.E) : ℂ :=
  RadialForms.lifted x (RadialForms.active p ϑ (some 1) (ordinaryBlock (r := 3) (s := 3) A c))
    0 u v

private theorem conversion_three_band (p : Packets x) (A : CollisionData) (ϑ : Cutoff)
    (d : ActiveBands.Data) (j : ℕ) (u v : x.H.E) :
    RadialForms.lifted x (RadialForms.active p ϑ (some (ActiveBands.width d j))
      (ActiveBands.block d A c j 3 3)) 0 u v =
    if j = 0 then conversion_ordinary p A ϑ u v else 0 := by
  cases j with
  | zero =>
    have hK : ActiveBands.ordinary A c 3 3 = ordinaryBlock A c := by
      funext q l i j
      exact ite_eq_left (by decide : 5 ≤ 3 + 3)
    simp only [ite_true, ActiveBands.width, ActiveBands.block, hK, conversion_ordinary]
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero j)]
    exact lowerClock_zeroLift p ϑ _ (fastSix_positive_block_zero A d (Or.inr ⟨rfl, rfl⟩) j) 0 u v

private theorem conversion_band_sharp (p : Packets x) (A : CollisionData)
    (ϑ : Cutoff) (d : ActiveBands.Data)
    (hB : B ∈ Ioo 0 (min (c.mass/2) c.vertex⁻¹)) (hr : A.ratio = ratio) (hs : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) (j n : ℕ) (hn : n ≤ 1) (u v : x.H.E)
    (hcu : LowerClock.cut x B 4 u = u) (hcv : LowerClock.cut x B 4 v = v)
    (hnu : x.F.number.P {((2+n : ℕ) : ℝ)} u = u) (hnv : x.F.number.P {((2+n : ℕ) : ℝ)} v = v) :
    LowerClock.band p A ϑ d j 4 u v =
      RadialForms.lifted x (RadialForms.active p ϑ (some (ActiveBands.width d j))
        (ActiveBands.block d A c j 2 2)) n u v +
      (if n = 1 ∧ j = 0 then conversion_ordinary p A ϑ u v else 0) := by
  have hband := lowerAngular_band_sharp p A ϑ d hB hr hs hrows j 4 (2+n) (2+n) u v hnu hnv
  rw [hcu, hcv] at hband
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · rw [ite_eq_left (by decide :
      (2 : ℕ) ∈ Finset.Icc 2 4 ∧ (2 : ℕ) ∈ Finset.Icc 2 4),
      show min (2 : ℕ) 2 - 1 = 1 by decide, Finset.sum_range_one] at hband
    simpa only [Nat.sub_zero, zero_ne_one, false_and, ite_false, add_zero] using hband
  · rw [ite_eq_left (by decide :
      (3 : ℕ) ∈ Finset.Icc 2 4 ∧ (3 : ℕ) ∈ Finset.Icc 2 4),
      show min (3 : ℕ) 3 - 1 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one] at hband
    simp only [Nat.sub_zero] at hband
    rw [hband, conversion_three_band, add_comm]
    simp only [true_and]

private theorem conversion_even_block_zero (A : CollisionData) (d : ActiveBands.Data)
    (c : Constants) (k : ℕ) : ActiveBands.block d A c (2*k) 2 2 = 0 := by
  cases k with
  | zero =>
    funext q l i j
    simp [ActiveBands.block, ActiveBands.ordinary]
  | succ k =>
    rw [show 2 * (k+1) = (2*k+1)+1 by omega, ActiveBands.block_other]
    rfl

private theorem conversion_band_sub_odd (p : Packets x) (A : CollisionData) (ϑ : Cutoff)
    (d : ActiveBands.Data) (n : ℕ) (u v : x.H.E) {s z : ℂ}
    (hband : ∀ j, LowerClock.band p A ϑ d j 4 u v =
      RadialForms.lifted x (RadialForms.active p ϑ (some (ActiveBands.width d j))
        (ActiveBands.block d A c j 2 2)) n u v +
      (if n = 1 ∧ j = 0 then conversion_ordinary p A ϑ u v else 0))
    (hs : HasSum (fun j => LowerClock.band p A ϑ d j 4 u v) s)
    (hz : HasSum (fun k => RadialForms.lifted x
      (RadialForms.active p ϑ (some (ActiveBands.width d (2*k+1)))
        (ActiveBands.block d A c (2*k+1) 2 2)) n u v) z) :
    s - z = if n = 1 then conversion_ordinary p A ϑ u v else 0 := by
  let f (j : ℕ) := LowerClock.band p A ϑ d j 4 u v
  have hEven (k : ℕ) : RadialForms.lifted x (RadialForms.active p ϑ
      (some (ActiveBands.width d (2*k))) (ActiveBands.block d A c (2*k) 2 2)) n u v = 0 :=
    lowerClock_zeroLift p ϑ _ (conversion_even_block_zero A d c k) n u v
  have hodd : HasSum (fun k => f (2*k+1)) z := hz.congr_fun fun k => by
    simp only [f, hband, show ¬ (n = 1 ∧ 2*k+1 = 0) by omega, ite_false, add_zero]
  have heven : HasSum (fun k => f ((2*k+1)+1)) 0 := hasSum_zero.congr_fun fun k => by
    symm
    rw [show (2*k+1)+1 = 2*(k+1) by omega]
    simp only [f, hband, hEven, show ¬ (n = 1 ∧ 2*(k+1) = 0) by omega, ite_false, add_zero]
  have hzero : f 0 = if n = 1 then conversion_ordinary p A ϑ u v else 0 := by
    have he := hEven 0
    rw [Nat.mul_zero] at he
    simp only [f, hband, he, zero_add, and_true]
  rw [hs.unique (hasSum_interleave (f := f) hodd heven), add_zero, hzero, add_sub_cancel_left]

/-- The odd conversion sum gives the diagonal insertion at count two.
At count three the remaining ordinary entry has a cubic lab-energy bound. -/
theorem fastConversion_splice (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {E : ℝ}, 0 < E → E ≤ η → ∀ (n : ℕ), n ≤ 1 →
      ∀ {u v : x.H.E}, boundedEnergy x E u → boundedEnergy x E v →
      x.F.number.P {((2+n : ℕ) : ℝ)} u = u → x.F.number.P {((2+n : ℕ) : ℝ)} v = v →
      ∀ y, HasDerivAt (fun r => L.insert.run r u) y 0 →
      ∀ z, HasSum (fun k => RadialForms.lifted x
        (RadialForms.active p ϑ (some (ActiveBands.width d (2*k+1)))
          (ActiveBands.block d A c (2*k+1) 2 2)) n u v) z →
      ‖⟪v,y⟫_ℂ - z‖ ≤ C * E^3 * ‖u‖ * ‖v‖ := by
  obtain ⟨G⟩ := hp.gated
  obtain ⟨C, hC, hprice⟩ := fastSix_lift_bound p ϑ 1 1 (by decide)
  refine ⟨min (B/2) (c.mass * Real.exp (-(((4 : ℕ) : ℝ)^2))),
    lt_min (half_pos G.energy.1) (mul_pos (planck_pos c) (Real.exp_pos _)), C, hC, ?_⟩
  intro E hE hsmall n hn u v hu hv hnu hnv y hy z hz
  have hEB := (hsmall.trans (min_le_left _ _)).trans_lt (half_lt_self G.energy.1)
  have hcap := hsmall.trans (min_le_right _ _)
  have hvertex : c.vertex * E ≤ 1 := by
    have hev := hEB.trans (G.energy.2.trans_le (min_le_right _ _))
    rw [← one_div] at hev
    exact (mul_comm _ _).trans_le ((lt_div_iff₀ (vertex_pos c)).mp hev).le
  obtain ⟨hfu, hcu⟩ := conversion_sharp_cut hEB hcap hn hu hnu
  obtain ⟨hfv, hcv⟩ := conversion_sharp_cut hEB hcap hn hv hnv
  obtain ⟨_, hsum⟩ := fastSplice_cut hcu hcv (L.lifted 4 E u v y hu hv hfu hfv hy)
  have hband (j : ℕ) := conversion_band_sharp p A ϑ d G.energy h.ratio_eq h.mark_radius hp.rows
    j n hn u v hcu hcv hnu hnv
  rw [conversion_band_sub_odd p A ϑ d n u v hband hsum hz]
  by_cases he : n = 1
  · rw [ite_eq_left he]
    exact hprice A hE hvertex u v hu hv
  · rw [ite_eq_right he, norm_zero]
    positivity

end QG.Scalar.Scattering
