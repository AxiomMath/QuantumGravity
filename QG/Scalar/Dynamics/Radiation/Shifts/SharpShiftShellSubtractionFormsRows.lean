import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsPrefix
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionActiveRows

/-! The fixed-count physical rows inherit the outside form on the original
energy windows. The scalar global mask has exactly the needed commutations. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

open private impulseActiveObservable from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
open private shellSubtractionWeight_borel from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionTail
open private active_total_cut_commute from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsAdditive

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem shell_multiplier_commutes_of_wave {Y : Type} [MeasurableSpace Y]
    (O : ShellObservable Y) {f : Y → ℂ} (hf : IsBoundedBorel f)
    (P : Op completedHilbert) (M : (n : ℕ) → Shell n → ℂ)
    (hP : ∀ n v, ∀ᵐ k ∂volume, completedSectors.wave n (P v) k =
      M n k • completedSectors.wave n v k) :
    Commute P ((O.spectral completedSectors).bounded f) := by
  let G := (O.spectral completedSectors).bounded f
  change P * G = G * P
  apply ContinuousLinearMap.ext
  intro v
  apply completedSectors.ext
  intro n
  filter_upwards [hP n (G v), hP n v, O.spectral_bounded completedSectors hf n (P v),
    O.spectral_bounded completedSectors hf n v] with k hPG hP' hGP hG
  change completedSectors.wave n (P (G v)) k = completedSectors.wave n (G (P v)) k
  change completedSectors.wave n (G (P v)) k = _ at hGP
  change completedSectors.wave n (G v) k = _ at hG
  rw [hPG, hGP, hP', hG, smul_comm]

set_option maxHeartbeats 1200000 in
/-- The literal fixed-count Newton row inherits the finite-shell bound on
every pair of columns in the same total-energy window. -/
theorem shell_subtraction_power_window_row
    {c : Constants} {N : ℕ} {w : SplittingWindows N c} {U : ℝ → ℕ → Op completedHilbert}
    {P : ℕ → Op completedHilbert} {keep : ℕ → Prop} [DecidablePred keep]
    {A : ℕ → Op completedHilbert} (hA : NewtonColourAt w U P keep A)
    {V : Set Space3} (hV : MeasurableSet V) (b : ℝ) (m : ℕ) {D L : ℝ}
    (hD : 0 ≤ D) (_hL : 0 ≤ L) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let W := (impulseActiveEnergy completedSectors c.hbar hV).bounded (shellSubtractionWeight b m)
    (∀ s : Finset ℕ, (∀ i ∈ s, keep i) → ∀ x y : completedHilbert.E,
      let T := ∑ i ∈ s, P i * w.datedShell completedSectors (U D) i * P i
      ‖⟪x, W (T y) - T (W y)⟫_ℂ‖ ≤ L * (‖x‖ * ‖W y‖)) →
    ∀ n (x y : completedHilbert.E), E.P (Iic D) x = x → E.P (Iic D) y = y →
      finiteCount (base c) n y →
      ‖⟪x, W (A n y) - A n (W y)⟫_ℂ‖ ≤ L * (‖x‖ * ‖W y‖) := by
  intro E W hFin n x y hx hy hyN
  let F := impulseActiveEnergy completedSectors c.hbar hV
  let Q := E.P (Iic D)
  let J : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  let T := Q * A n * Q
  let H (i : ℕ) := P i * w.datedShell completedSectors (U D) i * P i
  let R (i : ℕ) := if keep i then H i * J else 0
  let s (k : ℕ) := (Finset.range k).filter keep
  have hW : IsBoundedBorel (shellSubtractionWeight b m) := shellSubtractionWeight_borel b m
  have hAdjG : W.adjoint = W := (boundedAdj F hW).trans
    (congrArg F.bounded (by ext; exact Complex.conj_ofReal _))
  have hQW : Commute Q W := bounded_commutes_of_events F Q
    (fun _ hs => (active_total_cut_commute completedSectors c.hbar hV hs measurableSet_Iic).symm) hW
  have hQfix (v : completedHilbert.E) (hv : Q v = v) : Q (W v) = W v :=
    (DFunLike.congr_fun hQW.eq v).trans (congrArg W hv)
  have hJ : Commute J W := bounded_commutes_of_events F J (fun _ hs =>
    shell_commute completedSectors ShellObservable.number (impulseActiveObservable c.hbar hV)
      measurableSet_Iic hs) hW
  have hyWN : J (W y) = W y := (DFunLike.congr_fun hJ.eq y).trans (congrArg W hyN)
  have hAdjQ : Q.adjoint = Q := (E.symm _ measurableSet_Iic).adjoint_eq
  have hPair (u v : completedHilbert.E) (hu : Q u = u) (hv : Q v = v) :
      ⟪u,T v⟫_ℂ = ⟪u,A n v⟫_ℂ := by
    change ⟪u,Q (A n (Q v))⟫_ℂ = _
    rw [hv, ← Q.adjoint_inner_left, hAdjQ, hu]
  have hMove (v : completedHilbert.E) : ⟪x,W v⟫_ℂ = ⟪W x,v⟫_ℂ := by
    simpa only [hAdjG] using (W.adjoint_inner_left v x).symm
  have hComm : ⟪x,W (T y) - T (W y)⟫_ℂ = ⟪x,W (A n y) - A n (W y)⟫_ℂ := by
    rw [inner_sub_right, inner_sub_right, hMove, hMove,
      hPair (W x) y (hQfix x hx) hy, hPair x (W y) hx (hQfix y hy)]
  have hRows : HasSum R T := hA.window D hD n
  have hTendsto (v : completedHilbert.E) :
      Tendsto (fun k : ℕ => (∑ i ∈ Finset.range k, R i) v) atTop (𝓝 (T v)) :=
    ((ContinuousLinearMap.apply ℂ completedHilbert.E v).continuous.tendsto T).comp hRows.tendsto_sum_nat
  have hPartial (k : ℕ) : (∑ i ∈ Finset.range k, R i) = (∑ i ∈ s k, H i) * J := by
    change (∑ i ∈ Finset.range k, if keep i then H i * J else 0) = _
    rw [← Finset.sum_filter, ← Finset.sum_mul]
  rw [← hComm]
  have hConv := ((W.continuous.tendsto (T y)).comp (hTendsto y)).sub (hTendsto (W y))
  have hLimit := (tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) hConv
  refine le_of_tendsto' hLimit.norm fun k => ?_
  change ‖⟪x,W ((∑ i ∈ Finset.range k, R i) y) - (∑ i ∈ Finset.range k, R i) (W y)⟫_ℂ‖ ≤ _
  rw [hPartial, mul_apply_eq_comp, mul_apply_eq_comp, show J y = y from hyN, hyWN]
  exact hFin (s k) (fun i hi => (Finset.mem_filter.mp hi).2) x y

set_option maxHeartbeats 1150000 in
/-- Instantiate the window bound at the actual common, local and globally
masked rows. The same constant precedes the outside cap and energy window. -/
theorem shell_subtraction_newton_window_rows
    {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a) (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {V : Set Space3} (hV : MeasurableSet V),
      (∀ k l : Space3, ‖k‖ = ‖l‖ → (k ∈ V ↔ l ∈ V)) →
    ∀ {D B₀ : ℝ} (b : ℝ), 0 ≤ D → 0 ≤ B₀ →
    let E : Spectrum completedHilbert := (base c).F.energy
    let W := (impulseActiveEnergy completedSectors c.hbar hV).bounded (shellSubtractionWeight b m)
    let w := Z.window
    let rₛ (i : ℕ) := r (w.d+i)
    let ℓ (i : ℕ) := wickVertexDyadicStageLength (w.J i)
    ∀ (hidden t sign : Bool) (j : ℕ),
      let keep := if hidden then newtonHiddenKeep w.d sign j else newtonRawKeep w.d sign j
      let A := if hidden then Y.K sign else Y.A t sign
      (∀ i, keep i → wickVertexDyadic_annulus (rₛ i) (ℓ i) ⊆ V) →
      (∀ i, keep i → ℓ i^122 * Real.sqrt ((w.cap i : ℝ)+1)/rₛ i ≤ B₀) →
      (∀ i, keep i → 8*(w.C₁/rₛ i) ≤ 1) →
      ∀ n (x y : completedHilbert.E), E.P (Iic D) x = x → E.P (Iic D) y = y →
        finiteCount (base c) n y →
        ‖⟪x,W (A n j y) - A n j (W y)⟫_ℂ‖ ≤ K*B₀ * (‖x‖ * ‖W y‖) := by
  let w := Z.window
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hC₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le w.square
  obtain ⟨K,hK,hPrefix⟩ := shell_subtraction_power_prefix cube c (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 hC₁ hC₂ m
  refine ⟨K,hK,?_⟩
  intro V hV hRadial D B₀ b hD hB₀ E W _ rₛ ℓ hidden t sign j keep A hAnn hPrice hSmall n x y hx hy hyN
  let L := impulseActiveObservable c.hbar hV
  let X (i : ℕ) := colourActiveWeight completedSectors c.hbar (rₛ i) (ℓ i) hV
  have hℓ (i : ℕ) : 1 ≤ ℓ i :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage i).1 (w.stage i).2).1
  have hApply {P : ℕ → Op completedHilbert}
      (hP : ∀ i, IsSelfAdjoint (P i) ∧ (∀ v, ‖P i v‖ ≤ ‖v‖) ∧
        Commute (P i) W ∧ Commute (P i) (X i))
      (hA : NewtonColourAt w Y.U P keep (fun n => A n j)) :
      ‖⟪x,W (A n j y) - A n j (W y)⟫_ℂ‖ ≤ K*B₀ * (‖x‖ * ‖W y‖) := by
    refine shell_subtraction_power_window_row hA hV b m hD (mul_nonneg hK hB₀) (fun s hs => ?_)
      n x y hx hy hyN
    exact hPrefix completedSectors w.d ℓ s w.I w.cap w.F hV hRadial b hD hB₀ hℓ
      (fun i hi => hAnn i (hs i hi)) (fun i _ => w.meets i) w.bounded
      (fun i hi => hPrice i (hs i hi)) (fun i hi => hSmall i (hs i hi))
      (Y.U D) P (Y.windows D hD) (fun i _ => hP i)
  have hId : ∀ i, IsSelfAdjoint (1 : Op completedHilbert) ∧
      (∀ v, ‖(1 : Op completedHilbert) v‖ ≤ ‖v‖) ∧
      Commute 1 W ∧ Commute 1 (X i) := fun i =>
    ⟨(NewtonColourMask.one c).self, (NewtonColourMask.one c).contract,
      Commute.one_left _, Commute.one_left _⟩
  have hMask (i : ℕ) : IsSelfAdjoint (Y.mask j i) ∧ (∀ v, ‖Y.mask j i v‖ ≤ ‖v‖) ∧
      Commute (Y.mask j i) W ∧ Commute (Y.mask j i) (X i) := by
    let M (n : ℕ) (k : Shell n) :=
      ((newtonColourGlobal c W₀ Ec δ a (r j) (rₛ i) (w.J i)).value n k : ℂ)
    refine ⟨(Y.masks j i).self, (Y.masks j i).contract, ?_, ?_⟩
    · exact shell_multiplier_commutes_of_wave L (shellSubtractionWeight_borel b m) (Y.mask j i)
        M (fun n v => Y.profiles j i n v)
    · exact shell_multiplier_commutes_of_wave (wickVertexDyadic_countAndCharge (rₛ i) (ℓ i) L)
        (wickVertexDyadic_overlapSymbol_borel _) (Y.mask j i) M (fun n v => Y.profiles j i n v)
  cases hidden
  · cases t
    · exact hApply hId (Y.unmasked sign j)
    · exact hApply hMask (Y.masked sign j)
  · exact hApply hId (Y.common sign j)

end QG.Scalar.Dynamics.Radiation
