import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellHardSupport

/-! The installed old colour on a threshold-dependent second-type shell. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral QG.Canonical.BodyPlacement
open QG.Scalar.Scattering

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private colour_hardGroup_radial colour_hardGroup_join colour_tt_radial colour_tt_join
  colour_hard_annulus from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourHard
open private impulseMaxTT_ignoresActive from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTT
open private impulseOutside_cut_error from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHardProjection
open private impulse_shell_projection_norm from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseShell
open private hardEnergy from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells

variable {c : Constants} {x : Realized c}

private theorem shell_hard_colour_radial (c : Constants) (T : ℝ) :
    colourRadialSpecies (shellHardEnergyObservable c T) := by
  intro n k l σ τ hnorm _
  have hfreq (i : Fin n) : frequency c (k i) = frequency c (l i) := by rw [frequency, frequency, hnorm]
  change hardEnergy c (impulseHardLegs c T k) k = hardEnergy c (impulseHardLegs c T l) l
  simp only [hardEnergy, impulseHardLegs, hfreq]

private theorem shell_hard_colour_join (c : Constants) (T : ℝ) (n : ℕ)
    (a : Removal.Modes 1) (v : Removal.Modes n) (ha : frequency c (a.1 0) ≤ T) :
    (shellHardEnergyObservable c T).value (Removal.join a v).1 (Removal.join a v).2 =
      (shellHardEnergyObservable c T).value v.1 v.2 := by
  let e : Fin n ↪ Fin (1+n) := ⟨Fin.natAdd 1, Fin.natAdd_injective n 1⟩
  have hCover (i : Fin (1+n)) (hi : T < frequency c ((Removal.join a v).1 i)) : ∃ j, e j = i := by
    induction i using Fin.addCases with
    | left j =>
      have hj : j = 0 := Subsingleton.elim _ _
      exact ((not_lt_of_ge ha) (by simpa only [Removal.join, Fin.append_left, hj] using hi)).elim
    | right j => exact ⟨j,rfl⟩
  have hK : (Removal.join a v).1 ∘ e = v.1 := by
    funext i
    change Fin.append a.1 v.1 (Fin.natAdd 1 i) = v.1 i
    rw [Fin.append_right]
  simpa only [shellHardEnergyObservable, hK] using
    shell_hard_energy_equiv c T e (Removal.join a v).1 hCover

/-- The same literal strong-limit witnesses as the first-type step
give the second-type step, with a uniform threshold-dependent projection. -/
theorem sharp_shift_shell_hard_colour_of_limits {n : ℕ} (C : WickVertexCubeFamily n)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows n c) (hd : 25 ≤ w.d)
    (hcap : ∀ j, w.cap j ≤ 2*⌊((2 : ℝ)^(w.d+j))^2*(w.J j)^(-1/8 : ℝ)⌋₊)
    (U : Fin 2 → ℕ → ℕ → Op x.H) (W : Fin 2 → ℕ → ℝ → Unitary x.H x.H)
    (V : Fin 2 → ℝ → Unitary x.H x.H) :
    let r (j : ℕ) := (2 : ℝ)^(w.d+j)
    let ℓ (j : ℕ) := wickVertexDyadicStageLength (w.J j)
    let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
    (∀ i j n u v, ⟪u, U i j n v⟫_ℂ =
      wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (w.I n) (housingSectors x) (w.cap n) (w.F n) (D j) u v) →
    (∀ i M (t : ℝ) (v : x.H.E),
      let T (j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
        wickVertexDyadic_projectedShell (housingSectors x) c.hbar (w.C₁/r n) (w.C₂/(r n)^2) (U i j n + (U i j n).adjoint)
      Tendsto (fun j => NormedSpace.exp (((t : ℂ)*Complex.I) • T j) v) atTop (𝓝 (W i M t v))) →
    (∀ i (v : x.H.E), TendstoUniformly (fun M t => W i M (-t/c.hbar) v) (fun t => V i t v) atTop) →
    ∀ {C' C₀ θ θ' N : ℝ}, 1 ≤ C₀ → 0 < θ → θ < θ' → θ' < 1/10000 → 0 ≤ N →
      ∃ K ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop,
        ∀ (i : Fin 2) (t : ℝ), t = 1 ∨ t = -1 →
        ∀ v : x.H.E, Supported x v (fun _ k σ => ShiftHardShell c C' C₀ d θ' k σ) →
        ∃ y : x.H.E, ‖y‖ ≤ ‖v‖ ∧ ‖V i t v - y‖ ≤ K*d^(-N)*‖v‖ ∧
          Supported x y (fun _ k σ => ShiftHardShell c C' C₀ d θ k σ) ∧
          ∀ {I : Set ℝ}, MeasurableSet I →
            (∀ e ∈ I, c.length*(6/(2 : ℝ)^w.d) < e) →
            ∀ p : Prop, Supported x v (fun _ k σ => ResponseMaxTTIn c I k σ ↔ p) →
              Supported x y (fun _ k σ => ResponseMaxTTIn c I k σ ↔ p) := by
  intro r ℓ D hU hW hV C' C₀ θ θ' N hC₀ hθ hθGap hθ' hN
  let S := housingSectors x
  let B := c.length*(6/(2 : ℝ)^w.d)
  let p := 1-(θ+θ')/2
  let q := (p+(1-θ))/2
  have hp : 0 < p := by dsimp only [p]; linarith
  have hIn : 1-θ' < p := by dsimp only [p]; linarith
  have hpq : p < q := by dsimp only [p, q]; linarith
  have hOut : q < 1-θ := by dsimp only [p, q]; linarith
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  obtain ⟨a,ha,b,hb,hPrice⟩ := sharp_colour_whole_band_exp C R hρ hρ₀ hρ₁ w hd hcap S U W V hU hW hV
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (40*C₀*B),
    shell_impulse_eventual_rpow_le (A := c.mass) (B := 1) hIn zero_lt_one,
    shell_impulse_eventual_rpow_le (A := 1) (B := c.mass) hOut hm,
    colour_exp_ratio_rapid ha hb hpq (hp.trans hpq) ⌈N⌉₊] with d hd₁ hdB hInput hOutput hRapid
  simp only [one_mul] at hInput hOutput
  intro i t ht v hv
  let T := impulseHardThreshold C₀ d
  let E := impulseHardOutsideEnergy S c T
  let Q := E.P (Iic (c.mass*d^(1-θ)))
  let Z := V i t
  have hT : B ≤ T := (le_div_iff₀ (by positivity [zero_lt_one.trans_le hC₀])).mpr (by
    calc B*(40*C₀) = 40*C₀*B := by ring
         _ ≤ d := hdB)
  have hAnn := colour_hard_annulus w hT
  let G := {k : Space3 | frequency c k ≤ T}
  have hG : MeasurableSet G :=
    measurableSet_le (measurable_const.mul continuous_norm.measurable) measurable_const
  have hComm {Y : Type} [MeasurableSpace Y] (A : SpinShellObservable Y)
      (hA : A.ignoresActive G) (hRad : colourRadialSpecies A)
      (hJoin : ∀ (n : ℕ) (a : Removal.Modes 1) (x : Removal.Modes n), a.1 0 ∈ G →
        A.value (Removal.join a x).1 (Removal.join a x).2 = A.value x.1 x.2)
      (F : Set Y) (hF : MeasurableSet F) : Function.Commute ((A.spectral S).P F) Z :=
    sharp_inner_colour_exterior_event_of_limits C R ρ w U W V hG hAnn A hA (colourRadialSpecies.orthogonal hRad) hJoin hF hU hW hV i t
  have hvX : E.P (Iic (d^p)) v = v := by
    apply (shell_colour_outside_fixed (x := x) measurableSet_Ioi measurableSet_Iic v).mpr
    exact fun n => (hv n).mono fun _ hk σ hNZ => (mul_le_mul_of_nonneg_left (hk σ hNZ).2.2 hm.le).trans hInput
  let J : Set ℝ := {r | c.length*r ≤ T}
  have hJ : MeasurableSet J := measurableSet_le (measurable_const.mul measurable_id) measurable_const
  have hEnergy : E = impulseActiveEnergy S c.hbar (hJ.preimage continuous_norm.measurable) := by
    unfold E impulseHardOutsideEnergy impulseOutsideEnergy
    congr 1
    ext k
    change (¬ T < frequency c k) ↔ c.length * ‖k‖ ≤ T
    exact not_lt
  have hTail : ‖E.P (Ioi (d^q)) (Z v)‖ ≤ 1/d^(⌈N⌉₊ : ℕ)*‖v‖ := by
    rw [hEnergy] at hvX ⊢
    have ht₁ : |t| ≤ 1 := by rcases ht with rfl | rfl <;> norm_num
    exact (hPrice i t ht₁ J hJ (fun j _ => Or.inl (hAnn j)) _ _ (by positivity) v hvX).trans
      (mul_le_mul_of_nonneg_right hRapid (norm_nonneg _))
  have hRate : 1/d^(⌈N⌉₊ : ℕ) ≤ d^(-N) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (zero_le_one.trans hd₁)]
    exact Real.rpow_le_rpow_of_exponent_le hd₁ (neg_le_neg (Nat.le_ceil N))
  have hError : ‖Z v-Q (Z v)‖ ≤ d^(-N)*‖v‖ := by
    rw [show Z v-Q (Z v) = E.P (Ioi (c.mass*d^(1-θ))) (Z v) from
      impulseOutside_cut_error S c measurableSet_Ioi _ _]
    exact ((shell_impulse_projection_mono E measurableSet_Ioi measurableSet_Ioi
      (fun (e : ℝ) (he : c.mass*d^(1-θ) < e) => hOutput.trans_lt he) (Z v)).trans hTail).trans
        (mul_le_mul_of_nonneg_right hRate (norm_nonneg _))
  refine ⟨Q (Z v), (impulse_shell_projection_norm _ measurableSet_Iic _).trans_eq (Z.norm_map v),
    by simpa only [one_mul] using hError,
    shell_hard_projected rfl Z v
      (hComm _ (impulseHardGroup_ignoresLow c T) (colour_hardGroup_radial c T) (colour_hardGroup_join c T))
      (hComm _ (shell_hard_energy_ignores c T) (shell_hard_colour_radial c T) (shell_hard_colour_join c T)) hv,
    ?_⟩
  intro I hI hAbove truth hvTT
  let A := impulseMaxTTObservable c I hI
  have hTT (F : Set Prop) (hF : MeasurableSet F) :
      Function.Commute ((A.spectral S).P F) Z :=
    sharp_inner_colour_exterior_event_of_limits C R ρ w U W V
      (B := {k | frequency c k ≤ B}) (measurableSet_le (measurable_const.mul continuous_norm.measurable) measurable_const)
      (colour_hard_annulus w (le_refl B)) A
      (impulseMaxTT_ignoresActive hI (fun _ hk e he => (show frequency c _ ≤ B from hk).trans_lt (hAbove e he)))
      (colourRadialSpecies.orthogonal (colour_tt_radial c hI)) (colour_tt_join c hI hAbove) hF hU hW hV i t
  have hSupp := shell_hard_projected_event (T := T) (b := c.mass*d^(1-θ))
    A Z (measurableSet_singleton truth) v hTT (fun n => (hvTT n).mono fun _ hk σ hNz => propext (hk σ hNz))
  exact fun n => (hSupp n).mono fun _ hk σ hNz => Iff.of_eq (hk σ hNz)

end QG.Scalar.Dynamics.Radiation
