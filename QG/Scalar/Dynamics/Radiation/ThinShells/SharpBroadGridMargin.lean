import QG.Scalar.Dynamics.Radiation.Shares.BroadIntervalTest

/-! A common interval grid with room for perturbations of the interval
energies and the total energy on the incident column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (legEnergy energy Windows windowSet)
open Canonical.CellRegion (carrier)
open private broad_energy_mono from QG.Scalar.Dynamics.Radiation.Shares.BroadIntervalTest
open private broad_radius_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private theorem broad_grid_radial_margin (c : Constants) (W : Windows) :
    ∀ᶠ l : ℝ in atTop,
      let N := 1 + (W.stage l : ℝ)
      ∀ {x : ℝ}, 1/N^3 ≤ x →
        l^(199/200 : ℝ) ≤ 9*(l*(x^2/c.mass))/10 ∧
        ∀ {z : ℝ}, 0 ≤ z → z ≤ 1/N^4 →
          z^2/c.mass + l^(-1/100 : ℝ) ≤ (x^2/c.mass)/8 := by
  have hc := mass_pos c
  have hStage : Tendsto (fun l => (W.stage l : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp W.unbounded
  filter_upwards [eventually_ge_atTop (1 : ℝ), W.slow, hStage.eventually_ge_atTop 3,
    broad_radius_log_power 6 (by norm_num : (0 : ℝ) < 1/200)
      (show 0 < 1/(2*c.mass) by positivity),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/200)).eventually_ge_atTop 16]
    with l hl hSlow hStage hLog hLarge
  intro N x hx
  have hl₀ := zero_lt_one.trans_le hl
  have hN₄ : 4 ≤ N := by dsimp only [N]; linarith
  have hN : 0 < N := by linarith
  have hN₆ : N^6 ≤ (1/(2*c.mass))*l^(1/200 : ℝ) :=
    (pow_le_pow_left₀ hN.le (by dsimp only [N]; linarith only [hSlow]) 6).trans hLog
  have hX : 2*l^(-1/200 : ℝ) ≤ x^2/c.mass := by
    apply (le_div_iff₀ hc).mpr
    calc
      _ = ((1/(2*c.mass))*l^(1/200 : ℝ))⁻¹ := by
        rw [mul_inv, one_div, inv_inv, show (-1/200 : ℝ) = -(1/200) by norm_num,
          Real.rpow_neg hl₀.le]
        ring
      _ ≤ (N^6)⁻¹ := inv_anti₀ (by positivity) hN₆
      _ = (1/N^3)^2 := by simp only [one_div, inv_pow, ← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hx 2
  constructor
  · have hPower : l^(199/200 : ℝ) = l*l^(-1/200 : ℝ) := by
      rw [show (199/200 : ℝ) = 1 + (-1/200) by norm_num, Real.rpow_add hl₀, Real.rpow_one]
    rw [hPower]
    have h : l^(-1/200 : ℝ) ≤ 9*(x^2/c.mass)/10 := by
      linarith only [hX, Real.rpow_nonneg hl₀.le (-1/200 : ℝ)]
    calc
      _ ≤ l*(9*(x^2/c.mass)/10) := mul_le_mul_of_nonneg_left h hl₀.le
      _ = _ := by ring
  · intro z hz hzN
    have hB : 16*l^(-1/100 : ℝ) ≤ l^(-1/200 : ℝ) := calc
      _ ≤ l^(1/200 : ℝ)*l^(-1/100 : ℝ) := mul_le_mul_of_nonneg_right hLarge (by positivity)
      _ = _ := by rw [← Real.rpow_add hl₀]; norm_num
    have hRatio : 4*(1/N^4) ≤ 1/N^3 := calc
      _ = 4/N^4 := by ring
      _ ≤ N/N^4 := div_le_div_of_nonneg_right hN₄ (by positivity)
      _ = _ := by field_simp [hN.ne']
    have hzX : 4*z ≤ x :=
      (mul_le_mul_of_nonneg_left hzN (by norm_num)).trans (hRatio.trans hx)
    have hZ : 16*(z^2/c.mass) ≤ x^2/c.mass := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hc.le
      calc
        _ = (4*z)^2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by norm_num) hz) hzX 2
    linarith only [hX, hB, hZ, Real.rpow_nonneg hl₀.le (-1/100 : ℝ)]

private def gridTests (L : ℝ) (I : Finset (Set ℝ)) : Prop :=
  (I.card : ℝ) ≤ L ∧
  (∀ s ∈ I, ∃ lo hi : ℝ, s = Icc lo hi ∧ 0 ≤ lo ∧ lo ≤ hi ∧
    hi ≤ L^(1/100 : ℝ) ∧ hi-lo ≤ L^(-1/3 : ℝ)) ∧
  ∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi ≤ L^(9/1000 : ℝ) →
    hi-lo ≤ L^(-2/5 : ℝ) → ∃ s ∈ I, Icc lo hi ⊆ s

/-- This choice depends only on length, before the entrance or any moving date. -/
def broadGridWindows (l : ℝ) : Finset (Set ℝ) := by
  classical
  exact if h : ∃ I, gridTests l I then h.choose else ∅

private theorem fixed_grid : ∀ᶠ l : ℝ in atTop, gridTests l (broadGridWindows l) := by
  classical
  filter_upwards [broad_interval_grid] with l h
  change ∃ I, gridTests l I at h
  rw [broadGridWindows, dite_eq_left h]
  exact h.choose_spec

variable {c : Constants} {W : Windows} {L R D : ℕ → ℝ} {y : ℕ → Amp}
  {v : ℕ → completedHilbert.E}

/-- One grid simultaneously bounds all occupied interval energies on the
approximating column. The enlarged interval bound still excludes both
windows across the entire stated energy range. -/
theorem BroadInputs.fixed_margin (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hI : BroadIntervals c W L y) (h : BroadInputs (base c) L R D v)
    (start : ℝ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, 1/(1+(W.stage (L n):ℝ))^3 ≤ normAmp (y n) →
      let l := L n
      let d := l*(normAmp (y n)^2/c.mass)
      let t := l*d/8
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors l (l • toAmp c (y n)) (v n)
      let I := broadGridWindows l
      ∃ z : completedHilbert.E,
        (∀ s ∈ I, MeasurableSet s) ∧ ‖u-z‖ ≤ l^(-p)*D n ∧
        (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          ∀ s ∈ I, (∑ i, s.indicator id (legEnergy c (l • k i))) ≤ t) ∧
        ∀ {m : ℕ} (k : Shell m), 9*d/10 ≤ energy c k → energy c k ≤ l^(101/100 : ℝ) →
          (∀ s ∈ I, (∑ i, s.indicator id (legEnergy c (l • k i))) ≤ 71*t/40) →
          ¬(k ∈ windowSet c W m ∨ carrier c W start k) := by
  obtain ⟨m,hm⟩ := exists_nat_ge (2*(p+4))
  have hκ : 0 ≤ c.mass⁻¹ := inv_nonneg.mpr (mass_pos c).le
  obtain ⟨K,hK,bands⟩ := broad_physical_bands c m
  filter_upwards [hL.eventually_gt_atTop 0, h.1, h.2 m, hy.smooth, hI, hy.positive hL (m+1),
    hL.eventually fixed_grid, hL.eventually (broad_grid_radial_margin c W),
    hL.eventually (broad_grid_price c.mass⁻¹ K p hκ hK hp m hm),
    hL.eventually (broad_window_interval c W start), hL.eventually_ge_atTop 1]
    with n hl hR hG hS hRad hWeight grid margin price win hOne
  intro hBig l d t u I
  obtain ⟨hCard,hCell,hCover⟩ := grid
  have hMeas (s : Set ℝ) (hs : s ∈ I) : MeasurableSet s := by
    obtain ⟨_,_,rfl,_⟩ := hCell s hs
    exact measurableSet_Icc
  let b := l^(-1/100 : ℝ)
  have hb : 0 < b := Real.rpow_pos_of_pos hl _
  obtain ⟨z,hz,hTest⟩ := bands I hMeas hOne hb hS.1 hS.2 hG
  have hD := (norm_nonneg _).trans hR.2.2
  have hClose : ‖u-z‖ ≤ l^(-p)*D n := by
    apply hz.trans
    have hPrice := price hR.1 hR.2.1 hD (Real.sqrt_nonneg _) hWeight
    exact (mul_le_mul_of_nonneg_right (add_le_add hCard le_rfl)
      (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hz) (by positivity))).trans hPrice
  obtain ⟨hLower,hLocal⟩ := margin hBig
  refine ⟨z,hMeas,hClose,?_,?_⟩
  · intro m
    filter_upwards [hTest m] with k hk hn s hs
    have hBand := (hk hn).2 s hs
    obtain ⟨lo,hi,rfl,hlo,hOrder,hhi,hSpan⟩ := hCell s hs
    have hGap := hLocal (Real.sqrt_nonneg _) (hRad lo hi hlo hOrder hhi hSpan)
    exact hBand.trans (calc
      _ ≤ l^2*((normAmp (y n)^2/c.mass)/8) :=
        mul_le_mul_of_nonneg_left hGap (sq_nonneg l)
      _ = t := by dsimp only [t,d]; ring)
  · intro m k hEnergy hCap hBound hHit
    obtain ⟨lo,hi,hlo,hOrder,hhi,hSpan,hMass⟩ := win (hLower.trans hEnergy) hCap hHit
    obtain ⟨s,hs,hSub⟩ := hCover lo hi hlo hOrder hhi hSpan
    have hSum := (hMass.trans (broad_energy_mono hSub c l k)).trans (hBound s hs)
    have hd : 0 < d := by
      have hPow : 0 < l^(199/200 : ℝ) := Real.rpow_pos_of_pos hl _
      linarith only [hPow,hLower]
    have hScaled := mul_le_mul_of_nonneg_left hEnergy hl.le
    have hld : 0 < l*d := mul_pos hl hd
    change l*energy c k/4 ≤ 71*t/40 at hSum
    dsimp only [t] at hSum
    linarith only [hSum,hScaled,hld]

theorem BroadInputs.grid_margin (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hI : BroadIntervals c W L y) (h : BroadInputs (base c) L R D v)
    (start : ℝ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, 1/(1+(W.stage (L n):ℝ))^3 ≤ normAmp (y n) →
      let l := L n
      let d := l*(normAmp (y n)^2/c.mass)
      let t := l*d/8
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors l (l • toAmp c (y n)) (v n)
      ∃ (I : Finset (Set ℝ)) (z : completedHilbert.E),
        (∀ s ∈ I, MeasurableSet s) ∧ ‖u-z‖ ≤ l^(-p)*D n ∧
        (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          ∀ s ∈ I, (∑ i, s.indicator id (legEnergy c (l • k i))) ≤ t) ∧
        ∀ {m : ℕ} (k : Shell m), 9*d/10 ≤ energy c k → energy c k ≤ l^(101/100 : ℝ) →
          (∀ s ∈ I, (∑ i, s.indicator id (legEnergy c (l • k i))) ≤ 3*t/2) →
          ¬(k ∈ windowSet c W m ∨ carrier c W start k) := by
  filter_upwards [h.fixed_margin hL hy hI start hp, hL.eventually_ge_atTop 0] with n hm hn
  intro hBig l d t u
  obtain ⟨z,hMeas,hClose,hTest,hExclude⟩ := hm hBig
  refine ⟨broadGridWindows l,z,hMeas,hClose,hTest,?_⟩
  intro m k hlo hhi h
  refine hExclude k hlo hhi (fun s hs => (h s hs).trans ?_)
  have hNonneg : 0 ≤ t := by dsimp only [t,d,l]; positivity [mass_pos c]
  change 3*t/2 ≤ 71*t/40
  linarith only [hNonneg]

end QG.Scalar.Dynamics.Radiation
