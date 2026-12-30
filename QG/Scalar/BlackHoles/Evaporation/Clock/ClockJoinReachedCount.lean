import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinPlacedCountWindow
import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitReachedBands
import QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-! A rounded price and positive occupied-band edge bound the original
new-wave count, before any product, and the exact low output test bounds
its separate packed count. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Recognition QG.Witness
open QG.Scalar.Microscopic
open QG.Scalar.Scattering (finiteCount_iff finiteCount_mono fock_energy_bounded_wave)
open scoped Classical Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Evaporation.ClockJoinReachedCount

open private gridSumObservable from QG.Scalar.BlackHoles.Microscopic.Partners.VisitGridEnergy
open ClockJoinPlacedCountWindow

variable {c : Constants} {x : Realized c} {s : IdleLaw.Setting}

private theorem finiteCount_of_roundedWave {p β : ℝ} (hβ : 0 < β) {v : x.H.E}
    (hprice : ∀ n, ∀ᵐ k ∂volume, x.F.wave n v k ≠ 0 →
      ∑ j, IdleLaw.center s (frequency c (k j)) ≤ p)
    (hband : ∀ n, ∀ᵐ k ∂volume, x.F.wave n v k ≠ 0 →
      ∀ j, β ≤ IdleLaw.center s (frequency c (k j))) :
    finiteCount x ⌊p / β⌋₊ v := by
  apply (finiteCount_iff _ _).mpr
  intro n hn
  filter_upwards [hprice n, hband n] with k hp hb
  by_contra hne
  have hcount : (n : ℝ) * β ≤ ∑ j, IdleLaw.center s (frequency c (k j)) := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun j _ => hb hne j)
  exact (not_le_of_gt hn) (Nat.le_floor ((le_div_iff₀ hβ).mpr (hcount.trans (hp hne))))

/-- A finite price ceiling on the physical rounded sum and a positive
edge for each occupied leg give a finite native count ceiling. -/
theorem finiteCount_of_roundedCeiling {p β : ℝ} (hβ : 0 < β) {v : x.H.E}
    (hp : (gridFieldEnergy x s).P (Iic p) v = v)
    (hband : ∀ n, ∀ᵐ k ∂volume, x.F.wave n v k ≠ 0 →
      ∀ j, β ≤ IdleLaw.center s (frequency c (k j))) :
    finiteCount x ⌊p / β⌋₊ v := by
  apply finiteCount_of_roundedWave hβ _ hband
  intro n
  have hcut := (gridSumObservable c s 0).spectral_event (visitSectors x) (Iic p)
    measurableSet_Iic n v
  change ∀ᵐ k ∂volume, x.F.wave n ((gridFieldEnergy x s).P (Iic p) v) k =
    (if (gridSumObservable c s 0).value n k ∈ Iic p then x.F.wave n v k else 0) at hcut
  rw [hp] at hcut
  filter_upwards [hcut] with k hk hne
  have hk' : (gridSumObservable c s 0).value n k ∈ Iic p := by
    by_contra h
    exact hne (hk.trans (ite_eq_right h))
  simpa only [mem_Iic, gridSumObservable, zero_add] using hk'

/-- An exact rounded atom is enough even when the wave is a coherent
superposition of all occupation patterns allowed at that price. -/
theorem finiteCount_of_roundedAtom {p β : ℝ} (hβ : 0 < β) {v : x.H.E}
    (hp : (gridFieldEnergy x s).P {p} v = v)
    (hband : ∀ n, ∀ᵐ k ∂volume, x.F.wave n v k ≠ 0 →
      ∀ j, β ≤ IdleLaw.center s (frequency c (k j))) :
    finiteCount x ⌊p / β⌋₊ v := by
  apply finiteCount_of_roundedWave hβ _ hband
  intro n
  filter_upwards [gridFieldAtom_wave x hp n] with k hprice hne
  exact le_of_eq (by
    by_contra ha
    exact hne (hprice ha))

/-- Free propagation preserves the native count even on unnormalized
rows and true generator images. -/
theorem finiteCount_free {N : ℕ} {v : x.H.E} (h : finiteCount x N v) (t : ℝ) :
    finiteCount x N (x.F.free t v) := by
  apply (finiteCount_iff N _).mpr
  intro n hn
  filter_upwards [(finiteCount_iff N _).mp h n hn, fock_energy_bounded_wave x.F
    (forwardBB c.hbar t) n v] with k hk hphase
  change x.F.wave n v k = (0 : Spins n → ℂ) at hk
  change x.F.wave n (x.F.energy.bounded (forward c.hbar t) v) k = 0
  rw [hphase, hk, smul_zero]

/-- The true physical energy-generator image stays in the same count
window as the input. -/
theorem finiteCount_energyGraph {N : ℕ} {v z : x.H.E} (h : finiteCount x N v)
    (hz : Graph x.F.energy.operator v z) : finiteCount x N z := by
  apply (finiteCount_iff N _).mpr
  intro n hn
  filter_upwards [(finiteCount_iff N _).mp h n hn,
    (PhysicalPostCut.realizedEnergy_graph x v z).mp hz n] with k hk he
  change x.F.wave n v k = (0 : Spins n → ℂ) at hk
  change x.F.wave n z k = (0 : Spins n → ℂ)
  rw [he, hk, smul_zero]

/-- The before-packing multiplier never creates higher native counts,
including on the live-low and departed branches. -/
theorem finiteCount_before {C : ℝ} {m N : ℕ} {v w : x.H.E}
    (hv : finiteCount x N v) (hw : PostCut.Before x s C m v w) : finiteCount x N w := by
  apply (finiteCount_iff N _).mpr
  intro n hn
  filter_upwards [(finiteCount_iff N _).mp hv n hn, hw n] with k hk hcut
  change x.F.wave n v k = (0 : Spins n → ℂ) at hk
  change x.F.wave n w k = (0 : Spins n → ℂ)
  rw [hcut, hk, ite_self]

/-- The exact small-body output test gives its cap on the packed output. -/
theorem finiteCount_lowRest {v : x.H.E} (hv : BodyPlacement.LowRest x s v) :
    finiteCount x (highTravelCap s) v := by
  apply (finiteCount_iff _ _).mpr
  intro n hn
  filter_upwards [hv n] with k hk
  funext σ
  by_contra h
  exact (not_le_of_gt hn) (Nat.le_floor (hk σ h).1)

/-- For the canonical low after-packing cut the count conclusion holds
without any count hypothesis on its input. -/
theorem finiteCount_after_low {m : ℕ} (hm : ¬ threshold s < mass s m) {v w : x.H.E}
    (hw : PostCut.After x s m v w) : finiteCount x (highTravelCap s) w := by
  apply (finiteCount_iff _ _).mpr
  rw [PostCut.After, ite_eq_right hm] at hw
  intro n hn
  filter_upwards [hw n] with k hk
  exact hk.trans (ite_eq_right (fun h => (not_le_of_gt hn) (Nat.le_floor h.1)))

/-- The native count window for a literal old section after the old free phase. -/
theorem oldPrecut_fly_finiteCount_ae {H : Harmonics} {radial : ℝ → ℝ} {price : ℝ}
    {L : Finset Multiplet} (D : Precut.Data x H s radial price L) (v : Precut.Space x.H)
    (date : Four → ℝ) :
    ∀ᵐ q ∂volume, finiteCount x (oldPrecutCap s) (QG.Canonical.BH.OldSource.fly x (date q) (D.apply v q)) :=
  (oldPrecut_finiteCount_ae D v).mono fun q hq => finiteCount_free hq (c.length * date q)

/-- A radius-independent lower coefficient for the minimum occupied rounded band of the
stationary output. -/
def reachedCountEdge (a x₀ V C : ℝ) : ℝ :=
  min (min (x₀ * a) (1 / 20) / 6) (min ((9 / 50) / V) (1 / C))

theorem reachedCountEdge_pos {a x₀ V C : ℝ}
    (ha : 0 < a) (hx : 0 < x₀) (hV : 0 < V) (hC : 0 < C) :
    0 < reachedCountEdge a x₀ V C := by
  unfold reachedCountEdge
  positivity

/-- The exact selected band floor is bounded below by a fixed inverse
radius on the full upper dyadic setting window. -/
theorem reachedCountEdge_div_radius_le {a x₀ V C : ℝ}
    (ha : 0 < a) (hx : 0 < x₀) (hV : 0 < V) (hC : 0 < C)
    (hM : 0 < s.2.1) (hUpper : s.2.1 ≤ 3 * r s.1) :
    reachedCountEdge a x₀ V C / r s.1 ≤ StationaryExterior.reachedBandFloor s a x₀ V C := by
  let R := r s.1
  let κ := reachedCountEdge a x₀ V C
  have hR : 1 ≤ R := by dsimp [R, r]; exact one_le_pow₀ (by norm_num)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hκ := reachedCountEdge_pos ha hx hV hC
  have hκ₁ : κ ≤ min (x₀ * a) (1 / 20) / 6 := min_le_left _ _
  have hκ₂ : κ ≤ (9 / 50) / V := (min_le_right _ _).trans (min_le_left _ _)
  have hκ₃ : κ ≤ 1 / C := (min_le_right _ _).trans (min_le_right _ _)
  change κ / R ≤ min (min (x₀ * a) (1 / 20) / (2 * s.2.1))
    (min ((9 / 50) / V) (PartnerPorts.bandScale s / C))
  refine le_min ?_ (le_min ?_ ?_)
  · have hm : 2 * s.2.1 ≤ 6 * R := by linarith only [hUpper]
    have hp : 0 < min (x₀ * a) (1 / 20) := lt_min (mul_pos hx ha) (by norm_num)
    calc
      κ / R ≤ (min (x₀ * a) (1 / 20) / 6) / R := div_le_div_of_nonneg_right hκ₁ hR₀.le
      _ = min (x₀ * a) (1 / 20) / (6 * R) := div_div _ _ _
      _ ≤ min (x₀ * a) (1 / 20) / (2 * s.2.1) :=
        div_le_div_of_nonneg_left hp.le (by positivity) hm
  · exact (div_le_self hκ.le hR).trans hκ₂
  · exact ((div_le_self hκ.le hR).trans hκ₃).trans
      (div_le_div_of_nonneg_right (Real.one_le_rpow hR (by norm_num : (0 : ℝ) ≤ 2 / 5)) hC.le)

/-- The two installed strong exits obey the same quadratic native count
ceiling on every coherent input at the occupied level. -/
theorem stationaryExits_finiteCount {H : Harmonics} {F : Barrier} {d : Mesh s}
    {μ : Measure Mat3} {D : PartnerFrame.Data s μ} {P : PartnerPorts.Data x H F d D}
    (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
    (E : ExteriorFallbackMargins d)
    (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
    (decay : ∀ m > 0, Tendsto (fun n : ℕ => ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖)
      atTop (𝓝 0))
    {a x₀ V : ℝ} (hM : 0 < s.2.1) (hUpper : s.2.1 ≤ 3 * r s.1)
    (hL : 10 * Real.pi ≤ length₂ s) (ht : 1 ≤ Real.log s.2.1)
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (ha₀ : 0 < a) (ha : a ≤ d.low) (hx : 0 < x₀) (hx' : x₀ ≤ d.x₀)
    (hV : 1 + d.A * d.C ^ 2 / 2 ≤ V)
    {m : ℕ} (hm : m ∈ stationaryUsed d) (hprice : PartnerWalk.levelPrice d m ≤ 6 * r s.1)
    {v : (partnerBodyHilbert x d D).E}
    (hv : v ∈ PartnerComparison.initial (StationaryExterior.data G A K E hmargin decay) m) :
    let W := StationaryExterior.data G A K E hmargin decay
    let N := ⌊(6 / reachedCountEdge a x₀ V P.C) * r s.1 ^ 2⌋₊
    finiteCount x N (W.out v) ∧ finiteCount x N (W.outPhys v) := by
  let W := StationaryExterior.data G A K E hmargin decay
  let κ := reachedCountEdge a x₀ V P.C
  let R := r s.1
  have hR : 0 < R := by dsimp [R, r]; positivity
  have hA : 0 ≤ d.A := by linarith [d.allowed.2.2.2.2.2.2.2.1, Real.pi_pos]
  have hV' : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hC : 0 < P.C := by linarith [P.large]
  have hκ : 0 < κ := reachedCountEdge_pos ha₀ hx hV' hC
  have hEdge : κ / R ≤ StationaryExterior.reachedBandFloor s a x₀ V P.C :=
    reachedCountEdge_div_radius_le ha₀ hx hV' hC hM hUpper
  have hcap : PartnerWalk.levelPrice d m / (κ / R) ≤ (6 / κ) * R ^ 2 := by
    calc
      _ ≤ (6 * R) / (κ / R) := div_le_div_of_nonneg_right hprice (by positivity)
      _ = _ := by field_simp
  have hAtom := StationaryExterior.exits_gridAtom G A K E hmargin decay m hv
  have hBand := StationaryExterior.exits_reachedBandFloor G A K E hmargin decay hM hL ht
    hsep ha hx hx' hV hm hv
  have hCount (w : x.H.E) (hw : w ∈ ({W.out v, W.outPhys v} : Set x.H.E))
      (hAtom : (gridFieldEnergy x s).P {PartnerWalk.levelPrice d m} w = w) :
      finiteCount x ⌊(6 / κ) * R ^ 2⌋₊ w :=
    finiteCount_mono (Nat.floor_mono hcap) (finiteCount_of_roundedAtom (div_pos hκ hR) hAtom
      (fun n => (hBand w hw n).mono fun _ hk hn j => hEdge.trans (hk hn j)))
  exact ⟨hCount (W.out v) (by simp) hAtom.1, hCount (W.outPhys v) (by simp) hAtom.2⟩

/-- A quadratic count fits the prescribed travelling ceiling once the
radius pays the fixed selected-band constant. -/
theorem quadraticCount_le_travel {κ : ℝ} (hR : 6 / κ ≤ r s.1 ^ 2) :
    ⌊(6 / κ) * r s.1 ^ 2⌋₊ ≤ highTravelCap s := by
  apply Nat.floor_mono
  calc
    (6 / κ) * r s.1 ^ 2 ≤ r s.1 ^ 2 * r s.1 ^ 2 :=
      mul_le_mul_of_nonneg_right hR (sq_nonneg _)
    _ = r s.1 ^ 4 := by ring

/-- At the common cap, the exact old flown wave and a count-bounded
new wave can be joined before packing. The bound covers coherent sums
through `nativeWindowPairs`. -/
theorem oldPrecut_fly_pair_cutoff_ae {H : Harmonics} {radial : ℝ → ℝ} {price : ℝ}
    {L : Finset Multiplet} (D : Precut.Data x H s radial price L) (v : Precut.Space x.H)
    (date : Four → ℝ) {N cap : ℕ} (hcap : oldPrecutCap s + N ≤ cap)
    (newRow : Four → x.H.E) (hNew : ∀ᵐ q ∂volume, finiteCount x N (newRow q)) :
    ∀ᵐ q ∂volume, let J := openingWaveCombine x H s
      let u := J.joint.pair (QG.Canonical.BH.OldSource.fly x (date q) (D.apply v q)) (newRow q)
      ClockJoinCountWindow.nativeJointCutoff x H s cap u = u := by
  filter_upwards [oldPrecut_fly_finiteCount_ae D v date, hNew] with q hOld hNew
  exact nativeJointCutoff_pair_of_finiteCount x H s hcap hOld hNew

end QG.Scalar.Evaporation.ClockJoinReachedCount
