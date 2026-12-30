import QG.Scalar.Dynamics.Einstein.MarkedWords.CutStoneLocal
import QG.Scalar.Dynamics.Einstein.MarkedWords.StoneActive
import QG.Scalar.Dynamics.Einstein.MarkedWords.StoneChain
import QG.Scalar.Dynamics.Einstein.MarkedWords.CutProbeActive
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareStonePrices

/-! Taylor propagation for a measurable piece of the actual probe.
Use the total energy to ensure domain membership throughout the chain.
Only the active energy enters the norm price. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants}

open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private closingList_cutStone_weighted
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareStonePrices
open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

private theorem probePiece_generator (c : Constants) (z : Label) :
    ∃ C ≥ (1:ℝ), ∀ (a : ProbePoint) {H : Set Space3}, MeasurableSet H →
      let f := H.indicator (probeLeg c z a)
      ∀ A ≥ (0:ℝ), ∀ v, ShiftCap c A v →
        ∃ y, Graph (generators (lateShear c) completedSectors whiteBasis f).1.operator v y ∧
          ‖y‖ ≤ C*(1+A)*‖v‖ := by
  obtain ⟨C,hC,D,hD,price⟩ :=
    closingList_cutStone_weighted (x := base c) (lateShear c) completedSectors whiteBasis
  let M (m : ℕ) := normAmp (weightAmp (labelWeight m) (amplitude c.hbar z))
  let B := max 1 (C*M 1 + D*M 0)
  have hB : 1 ≤ B := le_max_left ..
  refine ⟨B,hB,?_⟩
  intro a H hH f A hA v hv
  obtain ⟨h₁,p₁⟩ := probePiece_weight (c := c) z 1 a hH
  obtain ⟨h₀,p₀⟩ := probePiece_weight (c := c) z 0 a hH
  obtain ⟨u,hu,pu⟩ := reached_wait_capped_power (base c).F.energy
    (freeOrbit (base c).F c.quantum).positive hA zero_le_one hv
  rw [Real.rpow_one] at pu
  obtain ⟨y,hy,py⟩ := price (g := f) (amplitude_indicator (probeLeg_valid z a) hH) h₁ h₀ hu
  refine ⟨y,hy,py.trans ?_⟩
  rw [mul_assoc B]
  exact mul_le_mul ((add_le_add (mul_le_mul_of_nonneg_left p₁ hC)
    (mul_le_mul_of_nonneg_left p₀ hD)).trans (le_max_right ..)) pu (norm_nonneg _) (zero_le_one.trans hB)

open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private leakage_project from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftLeakage

theorem probeEnergy_additive (c : Constants) {I : Set ℝ} (hI : MeasurableSet I) :
    let O := sharpAdditiveObservable (fun k => c.hbar * ‖k‖)
      (measurable_const.mul measurable_norm)
    (O.spectral completedSectors).P I = (base c).F.energy.P I := by
  intro O
  ext v
  apply completedSectors.ext
  intro n
  filter_upwards [O.spectral_event completedSectors I hI n v,energy_wave (base c) hI n v]
    with k ho he
  rw [freeTotal_time] at he
  exact ho.trans he.symm

private def probeCapSpace (E : Spectrum completedHilbert) (D : ℝ) :
    Submodule ℂ completedHilbert.E where
  carrier := {v | E.P (Iic D) v = v}
  add_mem' hu hv := (map_add ..).trans (congrArg₂ (· + ·) hu hv)
  zero_mem' := map_zero _
  smul_mem' t _ hu := (map_smul ..).trans (congrArg (t • ·) hu)

theorem probeCap_mono {E : Spectrum completedHilbert} {A B : ℝ} (h : A ≤ B)
    {v : completedHilbert.E} (hv : E.P (Iic A) v = v) : E.P (Iic B) v = v := by
  have he := leakage_project E measurableSet_Iic measurableSet_Iic (Iic_subset_Iic.mpr h) v
  rwa [hv] at he

/-- Two additive caps, the first the positive energy. The second can
be signed, in particular minus the energy for a two-sided window. -/
theorem probePiece_chain (c : Constants) (z : Label) :
    ∃ C ≥ (1:ℝ), ∀ (a : ProbePoint) {H : Set Space3}, MeasurableSet H →
      let f := H.indicator (probeLeg c z a)
      ∀ {V : Set Space3} (hV : MeasurableSet V), ProbeLocal c f V →
      ∀ {g : Space3 → ℝ} (hg : Measurable g) {b b' : ℝ}, 0 < b → 0 < b' →
      (∀ k ∈ V, c.hbar * ‖k‖ ≤ b) → (∀ k ∈ V, |g k| ≤ b') →
      let E := (sharpAdditiveObservable g hg).spectral completedSectors
      ∀ {n : ℕ}, 0 < n → ∀ {X Y A t : ℝ}, 0 ≤ X → 0 ≤ A →
      (∀ v, ShiftCap c (X+n*(3*b)) v → E.P (Iic (Y+n*(3*b'))) v = v →
        (impulseActiveEnergy completedSectors c.hbar hV).P (Iic A) v = v) →
      8*|t| * (C*(1+A)) ≤ (n:ℝ) →
      ∀ v, ShiftCap c X v → E.P (Iic Y) v = v →
        ∃ y, ShiftCap c (X+n*(3*b)) y ∧ E.P (Iic (Y+n*(3*b'))) y = y ∧
          ‖y‖ ≤ ‖v‖ ∧ ‖(lateShear c).W completedSectors whiteBasis (t • f) v-y‖ ≤
            2*Real.exp (-(n:ℝ))*‖v‖ := by
  obtain ⟨C,hC,price⟩ := probePiece_generator c z
  refine ⟨C,hC,?_⟩
  intro a H hH f V hV hloc g hg b b' hb hb' h₁ h₂ E n hn X Y A t hX hA hActive hSize v hv he
  let P (k : ℕ) := probeCapSpace (base c).F.energy (X+k*(3*b)) ⊓
    probeCapSpace E (Y+k*(3*b'))
  have hP : Monotone P := by
    intro i j hij u hu
    have ht : (i:ℝ) ≤ j := Nat.cast_le.mpr hij
    exact ⟨probeCap_mono (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht
      (by positivity : 0 ≤ 3*b))) hu.1,probeCap_mono
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 3*b'))) hu.2⟩
  have hf : Amplitude f := amplitude_indicator (probeLeg_valid z a) hH
  have hw := (probePiece_weight (c := c) z 1 a hH).1
  have hw₀ := (probePiece_weight (c := c) z 0 a hH).1
  have hs := (generators_spec (lateShear c) completedSectors whiteBasis hf).1
  have hB : 0 ≤ C*(1+A) := mul_nonneg (zero_le_one.trans hC) (by positivity)
  have hStart : v ∈ P 0 := by
    simp only [P, Nat.cast_zero,zero_mul,add_zero]
    exact ⟨hv,he⟩
  suffices h : ∃ y ∈ P n, ‖y‖ ≤ ‖v‖ ∧
      ‖(lateShear c).W completedSectors whiteBasis (t • f) v-y‖ ≤ 2*Real.exp (-(n:ℝ))*‖v‖ by
    obtain ⟨y,⟨h₁',h₂'⟩,h⟩ := h
    exact ⟨y,h₁',h₂',h⟩
  refine stone_chain_cap hs P hP hn hB hSize ?_ hStart
  intro k hk u hu
  have hEnd := hP hk.le hu
  have hK : 0 ≤ X+(k:ℝ)*(3*b) := by positivity
  obtain ⟨p,hp,_⟩ := reached_wait_capped_power (base c).F.energy
    (freeOrbit (base c).F c.quantum).positive hK zero_le_one hu.1
  obtain ⟨y,hy,_⟩ := price a hH _ hK u hu.1
  refine ⟨y,hy,?_,stone_active_norm completedSectors hs hV hloc hB
    (price a hH A hA) (hActive u hEnd.1 hEnd.2) hy⟩
  have hk₁ : (base c).F.energy.P (Iic (X+k*(3*b))) u = u := hu.1
  have hg₁ : Measurable (fun k : Space3 => c.hbar*‖k‖) := measurable_const.mul measurable_norm
  rw [← probeEnergy_additive c measurableSet_Iic] at hk₁
  have hFree := cutStone_local_transfer hf hw hw₀ hg₁ hV hloc hb
    (fun s hs => (abs_of_nonneg (mul_nonneg c.quantum.le (norm_nonneg s))).le.trans (h₁ s hs))
    hp hy hk₁
  rw [probeEnergy_additive c measurableSet_Iic] at hFree
  have hG := cutStone_local_transfer hf hw hw₀ hg hV hloc hb' h₂ hp hy (D := Y+k*(3*b')) hu.2
  simp only [P,Nat.cast_succ,add_mul,one_mul,← add_assoc]
  exact ⟨hFree,hG⟩

end QG.Scalar.Dynamics.Radiation
