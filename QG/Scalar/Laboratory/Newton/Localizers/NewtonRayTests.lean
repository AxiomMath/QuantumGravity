import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayCountPair
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayErrors
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayGuarded
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayInitialCount
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayLegCut
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayPlacement
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayRaw
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayRawError

/-! Removing the middle and subtraction guards on both actual partial rotations and reading
the local row on the same vacuum. The two position tests use the original columns.
`sp:II:dy:local-test`. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open private weightAmp_budget labelWeight_nonneg labelWeight_mono
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- On this finite-count part of the actual orbit both position
tests concern unguarded vectors. The second uses the difference,
so the common tail can be cancelled before estimating it. -/
def NewtonRayPosition (c : Constants) (s : Schedule) (visible first : ℕ) (stage : ℕ → ℕ)
    (K : Bool → ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (D : Bool → NewtonLocalGroup c) (L : ℝ) (f : Amp) (v : completedHilbert.E) : Prop :=
  let d := L * normAmp (toEnergy c f)^2
  let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
  let E : Spectrum completedHilbert := (base c).F.energy
  let P := E.P (newtonColourBand d 10)
  let n := ⌈L^4⌉₊
  ∀ i : Bool,
    let F := (D i).row n
    let T := newtonColourVisible c visible stage (K i) d n
    let a := if i then (D false).flow (-1/c.hbar) u else u
    ∀ t ∈ Icc (0:ℝ) 1,
      let w := newtonLocalCut c d L ((D i).flow (-1/c.hbar*t) a)
      ∀ j ≥ first, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
        let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
        (∃ x, N (P x) ≠ 0) → ∀ x, x = w ∨ x = N w →
          let y := (F - T) x
          ‖near j x - x‖ ≤ (L^7)⁻¹ ∧ ‖near j y - y‖ ≤ L⁻¹/2

private theorem ray_count_budget {b K : ℝ} (hb : 0 < b) (hK : 0 < K) :
    ∀ᶠ L : ℝ in atTop, ∀ {d : ℝ}, b*L ≤ d →
      ⌈K*L^2⌉₊ ≤ ⌈L^4⌉₊ ∧ (⌈K*L^2⌉₊:ℝ) + 1 ≤ ((K+2)/b^2)*d^2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop K] with L hL hLarge
  intro d hd
  have hL₀ := zero_lt_one.trans_le hL
  have hL₂ : 1 ≤ L^2 := one_le_pow₀ hL
  constructor
  · apply Nat.ceil_mono
    calc
      _ ≤ L^2 * L^2 := mul_le_mul_of_nonneg_right
        (hLarge.trans (le_self_pow₀ hL (by decide))) (sq_nonneg _)
      _ = _ := by ring
  · calc
      _ ≤ (K+2)*L^2 := by linarith only [hL₂, Nat.ceil_lt_add_one (show 0 ≤ K*L^2 by positivity)]
      _ = ((K+2)/b^2)*(b*L)^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) (by positivity)

/-- The leg bound also pays the two lower label orders. -/
private theorem ray_weight_le {f : Amp} (hf : Amplitude f)
    (hw : ∀ j, Amplitude (weightAmp (labelWeight j) f)) {R : ℝ}
    (h65 : normAmp (weightAmp (labelWeight 65) f) ≤ R)
    {m : ℕ} (hm : m ≤ 65) : normAmp (weightAmp (labelWeight m) f) ≤ R := by
  have h := (weightAmp_budget hf (LabelBounds.measurable_labelWeight m) (hw 65)
    zero_le_one fun k => by
      rw [abs_of_nonneg (labelWeight_nonneg _ _),abs_of_nonneg (labelWeight_nonneg _ _),one_mul]
      exact labelWeight_mono hm k).2
  exact h.trans ((one_mul _).trans_le h65)

theorem newton_ray_weight {f : Amp} (hf : Amplitude f)
    (hw : ∀ j, Amplitude (weightAmp (labelWeight j) f)) {L : ℝ}
    (h65 : normAmp (weightAmp (labelWeight 65) f) ≤ L^(1/4:ℝ))
    {m : ℕ} (hm : m ≤ 65) : normAmp (weightAmp (labelWeight m) f) ≤ L^(1/4:ℝ) :=
  ray_weight_le hf hw h65 hm

section

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : Bool → ℕ → ℕ → Op completedHilbert}
    {H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {C : ℝ} {N q j₀ : ℕ} {ε : ℝ} {W : Canonical.RadialDelay.Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c}

/-- There is a single threshold for all the incident columns, both
arcs, all partial times and all the meeting window placements. -/
theorem newton_ray_tests_rows {R : ℝ} (hR : 1 ≤ R)
    (rotation : NewtonLocalRotation Z D)
    (spectators : ∀ i, NewtonRaySpectators c visible (K i))
    (pos : Position c first near) (hC : 0 ≤ C)
    (hidden : ∀ i, Hidden c visible (K i) C)
    (raw : ∀ i, Raw c visible first stage (K i) (H i) C)
    (rows : NewtonRaySum Z H) (growth : Tendsto stage atTop atTop)
    {A b B : ℝ} (hA : 0 < A) (hb : 0 < b) (hB : 0 < B) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 65) f) ≤ R * L^(1/4:ℝ) →
      (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + 1 ≤ A →
      b ≤ normAmp (toEnergy c f)^2 → normAmp (toEnergy c f)^2 ≤ B →
      ∀ {v : completedHilbert.E}, (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v →
      ‖v‖ ≤ 1 → (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4:ℝ)) →
      NewtonRayPosition c s visible first stage K near D L f v →
      let d := L * normAmp (toEnergy c f)^2
      let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
      ∀ i, NewtonLocalTests c s visible first stage (K i) (H i) near (D i) d L
        (if i then (D false).flow (-1/c.hbar) u else u) := by
  obtain ⟨J,hJ,flight⟩ := newton_ray_count_pair D hA
  have cap : 0 < (J+2)/b^2 := by positivity
  obtain ⟨d₀,guarded⟩ := eventually_atTop.mp (newton_ray_guarded_rows rotation spectators hC hidden growth cap)
  have errors := eventually_all.mpr fun i => newton_ray_errors (stage := stage) hC (hidden i) pos (D i)
  have rawError := eventually_all.mpr fun i => newton_ray_raw_error hC (raw i) (D i)
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (d₀/b), errors, flight,
    newton_ray_initial_count_scaled (c := c) completedSectors hR, newton_ray_leg_cut_scaled c R,
    newton_ray_vacuum_pair rotation hB, ray_count_budget hb hJ, rawError,
    newton_ray_raw rotation rows hb hB]
    with L hL hLarge applyError move start cut preserve price bound read
  intro f hf hw h65 ha he hUpper v hv hvN hvG tests d u i t ht
  have hd : b*L ≤ d := (mul_comm b L).trans_le (mul_le_mul_of_nonneg_left he hL.le)
  have hd₀ := (mul_pos hb hL).trans_le hd
  have hd₁ : d ≤ B*L := (mul_le_mul_of_nonneg_left hUpper hL.le).trans_eq (mul_comm L B)
  have hStart := start hf hw (ray_weight_le hf hw h65 (by decide)) ha hvG
  have hu : ‖u‖ ≤ 1 := by simpa only [u,LinearIsometryEquiv.norm_map] using hvN
  have hTime : |-1/c.hbar*t| ≤ c.hbar⁻¹ := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans_eq
      (by rw [abs_div,abs_neg,abs_one,abs_of_pos c.quantum,one_div])
  have hCount := move u hu hStart i hTime
  obtain ⟨z,hz,hSoft⟩ := cut hf hw h65 v hv hvN
  obtain ⟨k,hk,hCeil,hFloor,y,hy,hVac⟩ := preserve hd₀ hd₁ hz hSoft i (-1/c.hbar*t)
  obtain ⟨hn,hBudget⟩ := price hd
  have hGuard := guarded d (((div_le_iff₀ hb).mp hLarge).trans ((mul_comm L b).trans_le hd))
  dsimp only [NewtonColourTests]
  intro j hj hMeet hActive x hx
  obtain ⟨hNear,hDiff⟩ := tests i t ht j hj hMeet hActive x hx
  obtain ⟨hX,w,hErr,hW,hBand,hFixed⟩ :=
    newton_ray_placement c s j k (d := d) hn hCount hy hVac x hx
  obtain ⟨hP,hM,hPF,hMF,hPT,hMT,_⟩ := hGuard i j hMeet hk hCeil hn hBudget hW hBand hFixed
  obtain ⟨right,left⟩ := applyError i d j hj x w hX (finiteCount_mono hn hW)
    hErr hP hM hPF hMF hPT hMT hNear hDiff
  have hw := finiteCount_mono hn hW
  have hRaw := read hd hd₁ i j hMeet hk hFloor hw hBand hFixed
  exact ⟨right,bound i j hj x w hX hw hErr hRaw,left⟩

end

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : Bool → ℕ → ∀ i : ℕ, Op (bandSpace c {p | frequency c p < (r i ^ 4)⁻¹})}
    {H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {C : ℝ} {N q j₀ : ℕ} {ε : ℝ} {W : Canonical.RadialDelay.Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c}

/-- There is a single threshold for all the incident columns, both
arcs, all partial times and all the meeting window placements. -/
theorem newton_ray_tests_scaled {R : ℝ} (hR : 1 ≤ R)
    (rotation : NewtonLocalRotation Z D)
    (pos : Position c first near) (hC : 0 ≤ C)
    (hidden : ∀ i, Hidden c visible (hiddenLift c (K i)) C)
    (raw : ∀ i, Raw c visible first stage (hiddenLift c (K i)) (H i) C)
    (rows : NewtonRaySum Z H) (growth : Tendsto stage atTop atTop)
    {A b B : ℝ} (hA : 0 < A) (hb : 0 < b) (hB : 0 < B) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 65) f) ≤ R * L^(1/4:ℝ) →
      (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + 1 ≤ A →
      b ≤ normAmp (toEnergy c f)^2 → normAmp (toEnergy c f)^2 ≤ B →
      ∀ {v : completedHilbert.E}, (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v →
      ‖v‖ ≤ 1 → (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4:ℝ)) →
      NewtonRayPosition c s visible first stage (fun i => hiddenLift c (K i)) near D L f v →
      let d := L * normAmp (toEnergy c f)^2
      let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
      ∀ i, NewtonLocalTests c s visible first stage (hiddenLift c (K i)) (H i) near (D i) d L
        (if i then (D false).flow (-1/c.hbar) u else u) :=
  newton_ray_tests_rows (s := s) hR rotation
    (fun i => newton_ray_spectators_lift c visible (K i)) pos hC hidden raw rows growth hA hb hB

/-- There is a single threshold for all the incident columns, both
arcs, all partial times and all the meeting window placements. -/
theorem newton_ray_tests (rotation : NewtonLocalRotation Z D)
    (pos : Position c first near) (hC : 0 ≤ C)
    (hidden : ∀ i, Hidden c visible (hiddenLift c (K i)) C)
    (raw : ∀ i, Raw c visible first stage (hiddenLift c (K i)) (H i) C)
    (rows : NewtonRaySum Z H) (growth : Tendsto stage atTop atTop)
    {A b B : ℝ} (hA : 0 < A) (hb : 0 < b) (hB : 0 < B) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 65) f) ≤ L^(1/4:ℝ) →
      (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + 1 ≤ A →
      b ≤ normAmp (toEnergy c f)^2 → normAmp (toEnergy c f)^2 ≤ B →
      ∀ {v : completedHilbert.E}, (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v →
      ‖v‖ ≤ 1 → (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4:ℝ)) →
      NewtonRayPosition c s visible first stage (fun i => hiddenLift c (K i)) near D L f v →
      let d := L * normAmp (toEnergy c f)^2
      let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
      ∀ i, NewtonLocalTests c s visible first stage (hiddenLift c (K i)) (H i) near (D i) d L
        (if i then (D false).flow (-1/c.hbar) u else u) := by
  simpa only [one_mul] using newton_ray_tests_scaled (s := s) (R := 1) le_rfl
    rotation pos hC hidden raw rows growth hA hb hB

end QG.Scalar.Laboratory
