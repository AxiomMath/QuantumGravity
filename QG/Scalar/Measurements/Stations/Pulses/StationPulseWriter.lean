import QG.Scalar.Measurements.Stations.Pulses.StationMomentChart
import QG.Scalar.Measurements.Stations.Pulses.StationPulseBare
import QG.Scalar.Measurements.Stations.Pulses.StationPulseStock
import QG.Scalar.Measurements.Stations.Readout.StationRowWriterGap

/-! The isolated calibrated writer on the actual registers with an arbitrary idle. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical QG.Canonical.StationFlags
open QG.Boson QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096

/-- Taylor tests on the returned amplitude synthesis, before any choice of
finite coordinates or number cutoff. The quadratic coefficient includes 1/2. -/
def StationPulseTaylor {ι : Type} [Fintype ι] (g : ℝ → AxisIndex ι → Amp)
    (σ ω m : ℝ) : Prop :=
  (∀ t, Shift (fun i => g t (i,false)) (fun i => g t (i,true))) ∧
  ∃ u v : AxisIndex ι → Amp,
    (∀ j, L2Limit (𝓝[≠] (0:ℝ)) (fun s => s⁻¹ • (g s j - g 0 j)) (u j)) ∧
    (∀ j, L2Limit (𝓝[≠] (0:ℝ)) (fun s => (s^2)⁻¹ • (g s j - g 0 j - s • u j)) (v j)) ∧
    stationSynthesisBound (g 0) m ∧ stationSynthesisBound u (m*ω) ∧
    stationSynthesisBound v (m*ω^2) ∧ ∀ s ∈ Icc (-σ) σ, let ρ := ω * |s|
      stationSynthesisBound (g s) m ∧ stationSynthesisBound (g s-g 0) (m*ρ) ∧
      stationSynthesisBound (g s-g 0-s • u) (m*ρ^2) ∧
      stationSynthesisBound (g s-g 0-(s • u+s^2 • v)) (m*ρ^3)

variable {c : Constants} {x : Realized c} {w : Field x}

private theorem stationPulseDrop {ι Key Group Slot : Type}
    [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
    (D : StationBatteryData Group Slot) (key : Group → Key) {L : ℝ} (hL : 0 < L)
    (hinj : Function.Injective key) (out : Group → Slot)
    {T : OscFrame w ι} {I : Finset ι} {g : ℝ → AxisIndex ↥I → Amp} (i : Group) (cap : ℕ) :
    let lab := stationBatteryApparatus (ι := ι) x D key hL
    let R := stationBatteryColumns (ι := ι) x D key hL
    let bank := stationBatteryBank (ι := ι) x D key hL hinj out
    ∀ {H Y : Hilbert} (J : Split lab.H H Y) (U : Return lab T I g)
      (F : Unitary lab.H lab.H) (O : Op lab.H) (a t : ℝ) (E : Submodule ℂ Y.E),
    bank.Exchange T I i cap (unitaryOp F) O →
    (∀ v ∈ E, J.left.pull (lab.split.right.pull
      (stationFlagSlice R (fun _ => true) (ket (stationSlotPattern D key out (fun _ => true))))) v = v) →
    let B := fun s => J.left.pull (unitaryOp (stationCopyBattery lab L 0 s))
    let W := stationWaitedExchange J U F L a t
    ∃ e₀ e₁ : ℝ, e₀ - e₁ = D.level i true (D.nominal i) - D.level i false (out i) ∧
      ∀ v ∈ E, (∀ s, B s v = cis (-s*e₀) • v) ∧
        (∀ s, B s (W v) = cis (-s*e₁) • W v) ∧ ∀ u ∈ E, ⟪W v,u⟫_ℂ = 0 := by
  intro lab R bank H Y J U F O a t E hExchange hStart B W
  let V (n : ℕ) : Unitary Y Y := if n = 0 then LinearIsometryEquiv.refl ℂ _ else W
  have h := stationFlagPrefix (ι := ι) x w D key hL hinj out (fun _ : Fin 1 => i)
    (fun _ _ _ => Subsingleton.elim _ _) J E V hStart (by
      intro j
      fin_cases j
      exact ⟨T,I,g,U,F,O,cap,a,t,hExchange,rfl⟩)
  exact ⟨_,_,h.2 0⟩

/-- Uniform simultaneous moving-cut tests for a physically calibrated
writer. Both incoming and exchanged bare spaces annihilate the first
variation. The same constant works on every number of modes. -/
theorem stationPulseWriter {n : ℕ} (hn : 14 ≤ n) {m : ℝ} (hm : 0 ≤ m)
    (hM : 1 ≤ Real.sqrt 2*m) :
    let M := Real.sqrt 2*m
    ∃ L ≥ M, ∃ K ≥ (1:ℝ), ∀ {c : Constants} {x : Realized c} {w : Field x}
      {N : ℕ} {k : Scale N}, k.level = n →
    ∀ {τ Key' Group' Slot' : Type} [Fintype τ] [Fintype Key'] [Fintype Group'] [Fintype Slot']
      {Z I V H Y : Hilbert} {l : ℝ} (hL : 0 < l) (sh : Shear c) (sectors : Sectors x.H)
      (basis : WhiteBasis), x.θ.boundary = sh.boundary sectors basis →
    ∀ (D : StationBatteryData (Fin k.s) Unit) (D' : StationBatteryData Group' Slot'),
    let key := stationWriterFlagKey k
    let lab := stationBatteryApparatus (ι := k.Ports) x D key hL
    ∀ (X : Split lab.equipment (StationEquipment τ Key' Group' Slot') Z)
      (U : Split Z I V) (R : Split x.H V Y) (J : Split lab.H H Y),
    (∀ A, R.left.pull A = J.left.pull (lab.split.left.pull A)) →
    (∀ A, R.right.pull (U.left.pull (X.left.pull A)) = J.left.pull (lab.split.right.pull A)) →
    ∀ {T : OscFrame w k.Ports} {p : Finset k.Ports} {g : ℝ → AxisIndex ↥p → Amp}
      {i : Fin k.s} {cap : ℕ} (A : StationBatteryExchange x D key hL T p i cap)
      (a t : ℝ) (S : Return lab T p g) (S' : ∀ s, Return lab T p (fun _ => g s))
      {ref : Apparatus x} (Q : Central (w := w) ref g),
    D.level i true (D.nominal i) - D.level i false (D.nominal i) =
      stationBeforeMean Q - stationAfterMean Q →
    ∀ {d σ ω ε : ℝ}, 1 ≤ d → 0 < σ → 0 ≤ ω → 0 ≤ ε → ε ≤ 1 → 1 ≤ d*ε^2 →
      σ*ω*d ≤ M → L*(ω*σ) ≤ 1 → 8*L^3*(L*(ω*σ)) ≤ 1/2 →
      (p.card:ℝ) ≤ M*d → L*d ≤ (cap:ℝ) → StationPulseTaylor g σ ω m →
    let F := stationWaitedExchange J S A.sharp l a t
    let B := fun s => stationWaitedCut J (S' s) A.cut l a (t+s)
    let inputs := stationBareInput x X U R D.nominal D'.nominal n
    (∀ y, F (F y) = y) ∧
    ∀ dates : Finset ℝ, (↑dates : Set ℝ) ⊆ Icc (-σ) σ →
      ∃ r : ℝ, σ^2 * |r| ≤ K*ε^2 ∧ ∀ v ∈ inputs, ∃ x y z : Y.E,
        σ*‖x‖ ≤ K*ε ∧ σ^2*‖y‖ ≤ K*ε^2 ∧ σ^2*‖z‖ ≤ K*ε^2 ∧
        σ^2*‖y - (r:ℂ) • v‖ ≤ K*ε^3 ∧ (∀ u ∈ inputs ∪ F '' inputs, ⟪u,x⟫_ℂ = 0) ∧
        ∀ s ∈ dates, StationPulseVariation F (B s) v x y z σ s (K*ε^3) := by
  intro M
  obtain ⟨L,hL₀,K,hK,hBare⟩ := stationPulseBare hn hM
  refine ⟨L,hL₀,K,hK,?_⟩
  intro c x w N k hLevel τ Key' Group' Slot' _ _ _ _ Z I V H Y l hL sh sectors basis hx
    D D' key lab X U R J hR hX T p g i cap A a t S S' ref Q hGap
    d σ ω ε hd hσ hω hε hSmall hSize hScale hρ hClose hp hcap hTaylor F B inputs
  let e := stationEquipmentBasis k.Ports (Key k) (Fin k.s) Unit ((0,fun _ => true),D.nominal)
  have he : ‖e‖ = 1 := (stationEquipmentBasis _ _ _ _).orthonormal.1 _
  have row := stationPulseRow A.sharpSpec A.cutSpec e he
  have wait := stationPulseWait (ι := k.Ports) x D key hL
  refine ⟨(row.cut S J wait a t).1,?_⟩
  intro dates hdates
  let dates' := insert (0:ℝ) dates
  have ht : ∀ s ∈ dates', s ∈ Icc (-σ) σ := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨neg_nonpos.mpr hσ.le,hσ.le⟩
    · exact hdates hs
  obtain ⟨hg,u,v,hu,hv,h₀,h₁,h₂,hTest⟩ := hTaylor
  obtain ⟨C,E,_,hI,_,_,_,_,hA,hD,hA₀,hD₀,hE₀,hDates⟩ :=
    stationMomentChart w lab (g 0) (stationAxis_valid (hg 0)) g u v hg hu hv dates'
      hm hω h₀ h₁ h₂ (fun s hs => hTest s (ht s hs))
  obtain ⟨hb,T₀,_,_,P,_,hP,_,ho,hFlag,_,hAxes,hInput⟩ :=
    stationPulseStock w sh sectors basis hx X U R D D' C.ambient C.symplectic hI
  have hP' (A) : P.left.pull A = J.left.pull (lab.split.right.pull A) := (hP A).trans (hX A)
  let core := stationMomentCore (fun m => T₀ m)
  have hkey := stationWriterFlagKey_injective k
  obtain ⟨e₀,e₁,he₀,hLevels⟩ := stationPulseDrop D key hL hkey D.nominal i cap
    J S A.sharp A.cut a t core (stationBatteryBank_nominalExchange A hkey) (by
      intro v hv
      rw [← hP']
      exact hFlag key D.nominal v hv)
  let α := k.Ports ⊕ (Fin C.modes ⊕ τ)
  let b := fun z : k.Codewords => (Sum.elim (fun j => some (z j)) (fun _ => none) : α → Option Bit)
  let f := fun j : Fin C.modes => (Sum.inr (.inl j) : α)
  let z := fun j : ↥p => (Sum.inl j.val : α)
  have hf : Function.Injective f := fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
  have hz : Function.Injective z := fun _ _ h => Subtype.ext (Sum.inl.inj h)
  have hq : ∀ j i, (b 0 i).isSome = (b j i).isSome := by
    intro j i
    cases i <;> rfl
  obtain ⟨hBefore,hAfter⟩ := stationRowWriterGap (k := k) Q C (hg 0) hI (b 0) f z hf hz
    (fun _ _ h => by cases h) (fun _ => rfl) (fun _ => rfl)
  rw [hLevel] at hBefore hAfter
  have hEq := (congrArg₂ (· - ·) hBefore hAfter).trans (he₀.trans hGap).symm
  let : DecidableEq k.Ports := Classical.decEq _
  obtain ⟨r,hr,hVar⟩ := hBare sh sectors basis hx row wait J R P hR hP' a t S S'
    dates' (Finset.mem_insert_self ..) hd hσ hω hε hSmall hSize hScale hρ hClose hp hcap C E
    hI hg hA hD hA₀ hD₀ hE₀ (fun s hs => ⟨abs_le.mpr (ht s hs),hDates s hs⟩)
    T₀ (b 0) b ho hb hq (LinearIsometryEquiv.refl ℂ _) (stationStockAxes f)
    (stationStockAxes z) e₀ e₁ inputs (inputs ∪ F '' inputs)
    ((stationStockAxes_norm f hf).trans hM) ((stationStockAxes_norm z hz).trans hM)
    (fun r hr => ⟨(hAxes r hr).1,(hAxes r hr).2.1 p⟩) hLevels
    (by rw [hEq,sub_self,abs_zero]; have := zero_le_one.trans hd; positivity)
    (fun v hv => (hInput n v).mp hv) (fun _ hu => ⟨hEq,hu⟩)
  refine ⟨r,hr,?_⟩
  intro j hj
  obtain ⟨x,y,z,hx,hy,hz,hm,hOrth,hv⟩ := hVar j hj
  exact ⟨x,y,z,hx,hy,hz,hm,hOrth,fun s hs => hv s (Finset.mem_insert_of_mem hs)⟩

end QG.Scalar.Measurements.Stations
