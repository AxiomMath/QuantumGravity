import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourHardLimits

/-! Hard-group and maximum TT events on the projected signed colour column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral Scattering QG.Canonical.BodyPlacement Removal
open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private impulseHardGroup_equiv hardPattern from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHard
open private hardEnergy from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells
open private impulseMaxTT_ignoresActive from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTT
open private impulseOutside_event_commutes impulseOutside_cut_error from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHardProjection
open private colour_window_inter from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColour
open private splitting_timeOne_inverse from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs

variable {c : Constants} {x : Realized c}

private theorem colour_hardGroup_radial (c : Constants) (T : ℝ) :
    colourRadialSpecies (impulseHardGroupObservable c T) := by
  intro n k l σ τ hnorm hspin
  have hfreq (i : Fin n) : frequency c (k i) = frequency c (l i) := by rw [frequency, frequency, hnorm]
  apply propext
  change impulseHardGroup c T k σ ↔ impulseHardGroup c T l τ
  unfold impulseHardGroup hardPattern hardEnergy
  have he : impulseHardLegs c T k = impulseHardLegs c T l := by
    simp only [impulseHardLegs, hfreq]
  simp only [he, hfreq, hspin]

private theorem colour_tt_radial (c : Constants) {I : Set ℝ} (hI : MeasurableSet I) :
    colourRadialSpecies (impulseMaxTTObservable c I hI) := by
  intro n k l σ τ hnorm hspin
  have hfreq (i : Fin n) : frequency c (k i) = frequency c (l i) := by rw [frequency, frequency, hnorm]
  apply propext
  change ResponseMaxTTIn c I k σ ↔ ResponseMaxTTIn c I l τ
  have hnot (i : Fin n) : (σ i ≠ sc) = (τ i ≠ sc) := propext (not_congr (hspin i))
  simp only [ResponseMaxTTIn, hfreq, hnot]

private theorem colour_hardGroup_join (c : Constants) (T : ℝ) (n : ℕ) (a : Modes 1) (v : Modes n)
    (ha : frequency c (a.1 0) ≤ T) :
    (impulseHardGroupObservable c T).value (Removal.join a v).1 (Removal.join a v).2 =
      (impulseHardGroupObservable c T).value v.1 v.2 := by
  let e : Fin n ↪ Fin (1+n) := ⟨Fin.natAdd 1, Fin.natAdd_injective n 1⟩
  have hCover (i : Fin (1+n)) (hi : T < frequency c ((Removal.join a v).1 i)) : ∃ j, e j = i := by
    induction i using Fin.addCases with
    | left j =>
      have hj : j = 0 := Subsingleton.elim _ _
      exact ((not_lt_of_ge ha) (by simpa only [Removal.join, Fin.append_left, hj] using hi)).elim
    | right j => exact ⟨j,rfl⟩
  apply propext
  change impulseHardGroup c T (Removal.join a v).1 (Removal.join a v).2 ↔
    impulseHardGroup c T v.1 v.2
  have hK : (Removal.join a v).1 ∘ e = v.1 := by
    funext i
    change Fin.append a.1 v.1 (Fin.natAdd 1 i) = v.1 i
    rw [Fin.append_right]
  have hS : (Removal.join a v).2 ∘ e = v.2 := by
    funext i
    change Fin.append a.2 v.2 (Fin.natAdd 1 i) = v.2 i
    rw [Fin.append_right]
  have h := impulseHardGroup_equiv c T e (Removal.join a v).1 (Removal.join a v).2 hCover
  simpa only [hK,hS] using h

private theorem colour_tt_join (c : Constants) {T : ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) (hAbove : ∀ e ∈ I, T < e) (n : ℕ) (a : Modes 1) (v : Modes n)
    (ha : frequency c (a.1 0) ≤ T) :
    (impulseMaxTTObservable c I hI).value (Removal.join a v).1 (Removal.join a v).2 =
      (impulseMaxTTObservable c I hI).value v.1 v.2 := by
  apply propext
  change ResponseMaxTTIn c I (Removal.join a v).1 (Removal.join a v).2 ↔ ResponseMaxTTIn c I v.1 v.2
  constructor
  · rintro ⟨i,hi,hiI,hMax⟩
    induction i using Fin.addCases with
    | left j =>
      have hj : j = 0 := Subsingleton.elim _ _
      change frequency c (Fin.append a.1 v.1 (Fin.castAdd n j)) ∈ I at hiI
      rw [Fin.append_left, hj] at hiI
      exact ((not_lt_of_ge ha) (hAbove _ hiI)).elim
    | right j =>
      exact ⟨j, by simpa only [Removal.join, Fin.append_right] using hi,
        by simpa only [Removal.join, Fin.append_right] using hiI, fun k hk => by
          simpa only [Removal.join, Fin.append_right] using hMax (Fin.natAdd 1 k)
            (by simpa only [Removal.join, Fin.append_right] using hk)⟩
  · rintro ⟨i,hi,hiI,hMax⟩
    refine ⟨Fin.natAdd 1 i, by simpa only [Removal.join, Fin.append_right] using hi,
      by simpa only [Removal.join, Fin.append_right] using hiI, fun j hj => ?_⟩
    induction j using Fin.addCases with
    | left k =>
      have hk : k = 0 := Subsingleton.elim _ _
      simpa only [Removal.join, Fin.append_left, Fin.append_right, hk] using
        ha.trans (hAbove _ hiI).le
    | right k =>
      simpa only [Removal.join, Fin.append_right] using hMax k
        (by simpa only [Removal.join, Fin.append_right] using hj)

private theorem colour_hard_annulus {N : ℕ} (w : SplittingWindows N c)
    {T : ℝ} (hT : c.length*(6/(2 : ℝ)^w.d) ≤ T) (j : ℕ) :
    wickVertexDyadic_annulus ((2 : ℝ)^(w.d+j)) (wickVertexDyadicStageLength (w.J j)) ⊆
      {k | frequency c k ≤ T} := by
  intro k hk
  have hk' : ‖k‖ ≤ 6/(2 : ℝ)^(w.d+j) := hk.2
  have hpow : (2 : ℝ)^w.d ≤ (2 : ℝ)^(w.d+j) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  exact (mul_le_mul_of_nonneg_left (hk'.trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow))
      (show 0 ≤ c.length from Real.sqrt_nonneg _)).trans hT

private theorem colour_spin_support_iff (A : SpinShellObservable Prop)
    (v : x.H.E) :
    Supported x v (fun _ k σ => A.value k σ) ↔
      (A.spectral (housingSectors x)).P ({True} : Set Prop)ᶜ v = 0 := by
  rw [A.event_zero_iff _ (measurableSet_singleton True).compl]
  have hTruth (p : Prop) : p ∈ ({True} : Set Prop)ᶜ ↔ ¬p := by
    simp
  constructor
  · intro hv n
    exact (hv n).mono fun _ hk σ hOut => by
      by_contra hNZ
      exact (hTruth _).mp hOut (hk σ hNZ)
  · intro hv n
    exact (hv n).mono fun _ hk σ hNZ => by
      by_contra hOut
      exact hNZ (hk σ ((hTruth _).mpr hOut))

/-- The same chronologically ordered groups preserve both exterior events exactly.
Cutting the energy of legs at or below the threshold preserves those same events
and costs a rapid Hilbert-norm error on the incident low-energy ceiling. -/
theorem sharp_signed_inner_colour_hard_shell {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (hd : 25 ≤ w.d)
    (hcap : ∀ j, w.cap j ≤ 2*⌊((2 : ℝ)^(w.d+j))^2*(w.J j)^(-1/8 : ℝ)⌋₊)
    (Z : Unitary x.H x.H) (hZ : w.Rotation C R ρ (housingSectors x) Z) :
    ∃ V : Fin 2 → ℝ → Unitary x.H x.H, Z = (V 0 1).trans (V 1 1) ∧
      (∀ i, (V i 1).symm = V i (-1)) ∧
      ∀ {T : ℝ}, c.length*(6/(2 : ℝ)^w.d) ≤ T →
        ∀ (I : Set ℝ) (hI : MeasurableSet I), (∀ e ∈ I, T < e) →
        let S := housingSectors x
        let E := impulseHardOutsideEnergy S c T
        let A := impulseHardGroupObservable c T
        let B := impulseMaxTTObservable c I hI
        (∀ i t (D : Set Prop), MeasurableSet D → ∀ v,
          (A.spectral S).P D (V i t v) = V i t ((A.spectral S).P D v) ∧
          (B.spectral S).P D (V i t v) = V i t ((B.spectral S).P D v)) ∧
        ∀ {α β : ℝ}, 0 < α → α < β → ∀ m : ℕ, ∀ᶠ d : ℝ in atTop,
          ∀ i t, |t| ≤ 1 → ∀ v, E.P (Iic (d^α)) v = v →
          let z := V i t v
          let Q := E.P (Iic (d^β))
          let y := Q z
          Q y = y ∧ ‖z-y‖ ≤ 1/d^m * ‖v‖ ∧
          (∀ (D : Set Prop), MeasurableSet D →
            (A.spectral S).P D y = Q (V i t ((A.spectral S).P D v)) ∧
            (B.spectral S).P D y = Q (V i t ((B.spectral S).P D v))) ∧
          (Supported x v (fun _ k σ => impulseHardGroup c T k σ ∧ ResponseMaxTTIn c I k σ) →
            Supported x y (fun _ k σ => impulseHardGroup c T k σ ∧ ResponseMaxTTIn c I k σ)) := by
  obtain ⟨U,W,V,hU,hW,hV,rfl⟩ := hZ
  let S := housingSectors x
  have hInv (i : Fin 2) := splitting_timeOne_inverse C R hρ hρ₀ hρ₁ w hd S i
    (U i) (W i) (V i) (hU i) (hW i) (hV i)
  obtain ⟨θ,hθ,q,hq,hPrice⟩ := sharp_colour_whole_band_exp
    C R hρ hρ₀ hρ₁ w hd hcap S U W V hU hW hV
  refine ⟨V,rfl,hInv,?_⟩
  intro T hT I hI hAbove S E A B
  let G : Set Space3 := {k | frequency c k ≤ T}
  have hG : MeasurableSet G :=
    measurableSet_le (measurable_const.mul continuous_norm.measurable) measurable_const
  have hAnn := colour_hard_annulus w hT
  have hA (i : Fin 2) (t : ℝ) (D : Set Prop) (hD : MeasurableSet D) (v : x.H.E) :=
    sharp_inner_colour_exterior_event_of_limits C R ρ w U W V hG hAnn A
      (impulseHardGroup_ignoresLow c T) (colourRadialSpecies.orthogonal (colour_hardGroup_radial c T))
      (colour_hardGroup_join c T) hD hU hW hV i t v
  have hB (i : Fin 2) (t : ℝ) (D : Set Prop) (hD : MeasurableSet D) (v : x.H.E) :=
    sharp_inner_colour_exterior_event_of_limits C R ρ w U W V hG hAnn B
      (impulseMaxTT_ignoresActive hI (fun _ hk e he => (show frequency c _ ≤ T from hk).trans_lt (hAbove e he)))
      (colourRadialSpecies.orthogonal (colour_tt_radial c hI)) (colour_tt_join c hI hAbove) hD hU hW hV i t v
  refine ⟨fun i t D hD v => ⟨hA i t D hD v,hB i t D hD v⟩,?_⟩
  intro α β hα hαβ m
  let L : Set ℝ := {r | c.length*r ≤ T}
  have hL : MeasurableSet L := measurableSet_le (measurable_const.mul measurable_id) measurable_const
  have hLB (j : ℕ) : wickVertexDyadic_annulus ((2 : ℝ)^(w.d+j))
      (wickVertexDyadicStageLength (w.J j)) ⊆ {k | ‖k‖ ∈ L} := hAnn j
  filter_upwards [eventually_gt_atTop (0 : ℝ), colour_exp_ratio_rapid hθ hq hαβ (hα.trans hαβ) m]
    with d hd₀ hRapid
  intro i t ht v hv z Q y
  have hEnergy : E = impulseActiveEnergy S c.hbar (hL.preimage continuous_norm.measurable) := by
    unfold E impulseHardOutsideEnergy impulseOutsideEnergy
    congr 1
    ext k
    change (¬ T < frequency c k) ↔ c.length * ‖k‖ ≤ T
    exact not_lt
  have hTail : ‖E.P (Ioi (d^β)) z‖ ≤ 1/d^m * ‖v‖ := by
    rw [hEnergy] at hv ⊢
    exact (hPrice i t ht L hL (fun j _ => Or.inl (hLB j)) _ _
      (Real.rpow_nonneg hd₀.le _) v hv).trans
      (mul_le_mul_of_nonneg_right hRapid (norm_nonneg _))
  have hError : z-y = E.P (Ioi (d^β)) z :=
    impulseOutside_cut_error S c measurableSet_Ioi (d^β) z
  have hEvents (D : Set Prop) (hD : MeasurableSet D) :
      (A.spectral S).P D y = Q (V i t ((A.spectral S).P D v)) ∧
      (B.spectral S).P D y = Q (V i t ((B.spectral S).P D v)) := by
    exact ⟨(impulseOutside_event_commutes A S c measurableSet_Ioi measurableSet_Iic hD z).trans
      (congrArg Q (hA i t D hD v)),
      (impulseOutside_event_commutes B S c measurableSet_Ioi measurableSet_Iic hD z).trans
        (congrArg Q (hB i t D hD v))⟩
  refine ⟨colour_window_inter E measurableSet_Iic measurableSet_Iic Subset.rfl z,
    by rw [hError]; exact hTail, hEvents, ?_⟩
  intro hs
  have hsA : Supported x v (fun _ k σ => A.value k σ) :=
    fun n => (hs n).mono fun _ hk σ h => (hk σ h).1
  have hsB : Supported x v (fun _ k σ => B.value k σ) :=
    fun n => (hs n).mono fun _ hk σ h => (hk σ h).2
  have hDropA := (colour_spin_support_iff A _).mp hsA
  have hDropB := (colour_spin_support_iff B _).mp hsB
  obtain ⟨hProjA,hProjB⟩ := hEvents _ (measurableSet_singleton True).compl
  have hyA := (colour_spin_support_iff A y).mpr (hProjA.trans (by rw [hDropA,map_zero,map_zero]))
  have hyB := (colour_spin_support_iff B y).mpr (hProjB.trans (by rw [hDropB,map_zero,map_zero]))
  intro n
  filter_upwards [hyA n,hyB n] with k hkA hkB σ h
  exact ⟨hkA σ h,hkB σ h⟩

end QG.Scalar.Dynamics.Radiation
