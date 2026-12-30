import QG.Scalar.Fields.Newton.Cubic.NewtonCellTransport
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadFrequencyFloor
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadGridMargin

/-! A simultaneous spectral projection preserves an existing wave support
while imposing the incident interval grid. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering Einstein QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (legEnergy energy Windows)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open private newton_projection_compl from QG.Scalar.Fields.Newton.Cubic.NewtonCellTransport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- Project onto the intersection of the interval events in their common
shell spectral representation. The same projection fixes the grid
approximant and only removes support from the vector being projected. -/
theorem broad_grid_join (c : Constants) (l t : ℝ) (I : Finset (Set ℝ))
    (hI : ∀ V ∈ I, MeasurableSet V) (u w z : completedHilbert.E)
    (hz : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
      ∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ t) :
    ∃ q : completedHilbert.E, ‖q‖ ≤ ‖w‖ ∧ ‖u-q‖ ≤ ‖u-z‖ + ‖u-w‖ ∧
      ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m q k ≠ 0 →
        (∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ t) ∧
        completedSectors.wave m w k ≠ 0 := by
  let f (V : ↥I) (k : Space3) := V.val.indicator id (legEnergy c (l • k))
  have hLeg : Measurable (legEnergy c) := (measurable_const.mul measurable_norm).div_const _
  have hf (V : ↥I) : Measurable (f V) :=
    (measurable_id.indicator (hI V.val V.property)).comp (hLeg.comp (by fun_prop))
  let A : ShellObservable (↥I → ℝ) := {
    value := fun m k V => (sharpAdditiveObservable (f V) (hf V)).value m k
    measurable := fun m => Measurable.of_eval fun V =>
      (sharpAdditiveObservable (f V) (hf V)).measurable m
    perm := fun m e k => funext fun V => (sharpAdditiveObservable (f V) (hf V)).perm m e k }
  let G : Set (↥I → ℝ) := ⋂ V : ↥I, (fun a : ↥I → ℝ => a V) ⁻¹' Iic t
  have hG : MeasurableSet G :=
    MeasurableSet.iInter fun V => measurableSet_Iic.preimage (measurable_pi_apply V)
  have hEvent {m : ℕ} (k : Shell m) : A.value m k ∈ G ↔
      ∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ t := by
    simp only [G, mem_iInter, mem_preimage, mem_Iic]
    exact ⟨fun h V hV => h ⟨V,hV⟩, fun h V => h V.val V.property⟩
  let E := A.spectral completedSectors
  let P := E.P G
  let Q := E.P Gᶜ
  let ts : Events completedHilbert (↥I → ℝ) := ⟨E.P, E.unit, E.symm, E.inter⟩
  have hFix : P z = z := by
    apply completedSectors.ext
    intro m
    filter_upwards [A.spectral_event completedSectors G hG m z, hz m] with k hk hGrid
    by_cases hNonzero : completedSectors.wave m z k ≠ 0
    · rw [hk, ite_eq_left ((hEvent k).mpr (hGrid hNonzero))]
    · rw [hk, not_ne_iff.mp hNonzero, ite_self]
  have hQz : Q z = 0 := by
    have hSplit := newton_projection_compl E hG z
    change P z + Q z = z at hSplit
    rw [hFix] at hSplit
    exact add_left_cancel (hSplit.trans (add_zero z).symm)
  have hDiff : u - P w = Q (u-z) + P (u-w) := by
    have hSplit := newton_projection_compl E hG u
    change P u + Q u = u at hSplit
    rw [map_sub, map_sub, hQz, sub_zero, ← add_sub_assoc, add_comm (Q u), hSplit]
  refine ⟨P w, ts.contract hG w, ?_, ?_⟩
  · rw [hDiff]
    exact (norm_add_le _ _).trans (add_le_add (ts.contract hG.compl (u-z)) (ts.contract hG (u-w)))
  · intro m
    filter_upwards [A.spectral_event completedSectors G hG m w] with k hk hNonzero
    change completedSectors.wave m (P w) k = _ at hk
    by_cases hIn : A.value m k ∈ G
    · rw [hk, ite_eq_left hIn] at hNonzero
      exact ⟨(hEvent k).mp hIn, hNonzero⟩
    · exact (hNonzero (hk.trans (ite_eq_right hIn))).elim

private theorem broad_grid_big {c : Constants} {W : Windows} {L b : ℕ → ℝ}
    {x : ℕ → Amp} (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hx : BroadEntry c L b x) (hW : TrialOnsets W) (hLarge : BroadFrequencyLarge W L x) :
    ∀ᶠ n in atTop, 1/(1+(W.stage (L n):ℝ))^3 ≤ normAmp (toEnergy c (x n)) := by
  have hs : SmallSignal L b := ⟨hL, tendsto_nhdsWithin_iff.mpr ⟨hb, by
    filter_upwards [hLarge.strength hx 1 zero_lt_one] with n hn
    have hb₂ : 0 < (b n)^2 := (by positivity : 0 ≤ 1*(W.stage (L n^5):ℝ)^(-(23/32):ℝ)).trans_lt hn
    exact fun he => (ne_of_gt hb₂) (by rw [show b n = 0 from he]; norm_num)⟩⟩
  filter_upwards [hLarge.floor hs hW hx, hL.eventually_ge_atTop 1,
    ((broad_share_stage_top W).comp hL).eventually_ge_atTop 1] with n hFloor hl hS
  let N := 1 + (W.stage (L n) : ℝ)
  let S := broadShareStage W (L n)
  have hN : 1 ≤ N := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hN₀ := zero_lt_one.trans_le hN
  have hSN : S ≤ N := by
    have hLStage : (L n)^(98/100 : ℝ) ≤ L n := Real.rpow_le_self_of_one_le hl (by norm_num)
    have hOrd : (W.stage ((L n)^(98/100 : ℝ)) : ℝ) ≤ (W.stage (L n) : ℝ) :=
      Nat.cast_le.mpr (W.increasing hLStage)
    exact hOrd.trans (le_add_of_nonneg_left zero_le_one)
  have hPow : (1/N^3)^2 ≤ xNorm 0 (toEnergy c (x n))^2 := calc
    _ = N^(-6 : ℝ) := by rw [Real.rpow_neg hN₀.le, show (6 : ℝ) = (6 : ℕ) by norm_num,
      Real.rpow_natCast, div_pow, one_pow, ← pow_mul, one_div]
    _ ≤ N^(-(3/2) : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    _ ≤ S^(-(3/2) : ℝ) := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hS) hSN (by norm_num)
    _ ≤ _ := hFloor.1.le
  rw [xNorm_zero_eq_normAmp] at hPow
  exact le_of_sq_le_sq hPow (Real.sqrt_nonneg _)

/-- The large-frequency entry label produces a grid approximant of
incident norm at most the original bound. The pointwise carrier
exclusion holds after enlarging the interval thresholds. -/
theorem BroadInputs.fixed_grid {c : Constants} {W : Windows} {L b R D : ℕ → ℝ}
    {x : ℕ → Amp} {v : ℕ → completedHilbert.E}
    (h : BroadInputs (base c) L R D v) (hL : Tendsto L atTop atTop)
    (hb : Tendsto b atTop (𝓝 0)) (hx : BroadEntry c L b x)
    (hW : TrialOnsets W) (hLarge : BroadFrequencyLarge W L x)
    (Ec : ℝ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let l := L n
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors l (broadFrameLabel c L x n) (v n)
      let d := l*xNorm 0 (toEnergy c (x n))^2
      let t := l*(d/c.mass)/8
      let I := broadGridWindows l
      ∃ z : completedHilbert.E,
        (∀ V ∈ I, MeasurableSet V) ∧ ‖u-z‖ ≤ l^(-p)*D n ∧ ‖z‖ ≤ D n ∧
        (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          ∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ t) ∧
        ∀ (m : ℕ) (k : Shell m), 9*(d/c.mass)/10 ≤ energy c k → energy c k ≤ l^(101/100 : ℝ) →
          (∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ 71*t/40) →
          ¬ Canonical.CellRegion.carrier c W Ec k := by
  obtain ⟨hy,hI⟩ := hx.labels hL hb W
  filter_upwards [h.fixed_margin hL hy hI Ec hp, broad_grid_big hL hb hx hW hLarge, h.1]
    with n hMargin hBig hD
  intro l u d t I
  have hCentre : d/c.mass = l*(normAmp (toEnergy c (x n))^2/c.mass) := by
    dsimp only [d]
    rw [xNorm_zero_eq_normAmp, mul_div_assoc]
  have ht : t = l*(l*(normAmp (toEnergy c (x n))^2/c.mass))/8 := by
    dsimp only [t]
    rw [hCentre]
  obtain ⟨z,hMeas,hClose,hTest,hExclude⟩ := hMargin hBig
  have hGrid : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
      ∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ t := by
    rw [ht]
    exact hTest
  obtain ⟨q,hqNorm,hqClose,hqGrid⟩ := broad_grid_join c l t I hMeas u u z hGrid
  have hu : ‖u‖ = ‖v n‖ :=
    (pulseLabFrame (base c) completedSectors l (broadFrameLabel c L x n)).norm_map _
  have hTail : ‖u-q‖ ≤ l^(-p)*D n + ‖u-u‖ := hqClose.trans (add_le_add hClose le_rfl)
  refine ⟨q,hMeas,(by simpa only [sub_self, norm_zero, add_zero] using hTail),
    hqNorm.trans (hu.trans_le hD.2.2), ?_,?_⟩
  · intro m
    exact (hqGrid m).mono fun _ hk hne => (hk hne).1
  · intro m k hLow hHigh hTest hCarrier
    exact hExclude k (by simpa only [hCentre] using hLow) hHigh
      (by simpa only [ht] using hTest) (Or.inr hCarrier)

theorem BroadInputs.grid_input {c : Constants} {W : Windows} {L b R D : ℕ → ℝ}
    {x : ℕ → Amp} {v : ℕ → completedHilbert.E}
    (h : BroadInputs (base c) L R D v) (hL : Tendsto L atTop atTop)
    (hb : Tendsto b atTop (𝓝 0)) (hx : BroadEntry c L b x)
    (hW : TrialOnsets W) (hLarge : BroadFrequencyLarge W L x)
    (Ec : ℝ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let l := L n
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors l (broadFrameLabel c L x n) (v n)
      let d := l*xNorm 0 (toEnergy c (x n))^2
      let t := l*(d/c.mass)/8
      ∃ (I : Finset (Set ℝ)) (z : completedHilbert.E),
        (∀ V ∈ I, MeasurableSet V) ∧ ‖u-z‖ ≤ l^(-p)*D n ∧ ‖z‖ ≤ D n ∧
        (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          ∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ t) ∧
        ∀ (m : ℕ) (k : Shell m), 9*(d/c.mass)/10 ≤ energy c k → energy c k ≤ l^(101/100 : ℝ) →
          (∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ 3*t/2) →
          ¬ Canonical.CellRegion.carrier c W Ec k := by
  filter_upwards [h.fixed_grid hL hb hx hW hLarge Ec hp, hL.eventually_ge_atTop 0] with n hm hn
  intro l u d t
  obtain ⟨z,hMeas,hClose,hNorm,hTest,hExclude⟩ := hm
  refine ⟨broadGridWindows l,z,hMeas,hClose,hNorm,hTest,?_⟩
  intro m k hlo hhi h
  refine hExclude m k hlo hhi (fun s hs => (h s hs).trans ?_)
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hNonneg : 0 ≤ t := by dsimp only [t,d,l]; positivity
  change 3*t/2 ≤ 71*t/40
  linarith only [hNonneg]

end QG.Scalar.Dynamics.Radiation
