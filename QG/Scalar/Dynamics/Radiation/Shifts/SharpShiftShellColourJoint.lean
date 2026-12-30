import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourOutside

/-! The joint active and exterior shell estimate with the original
strong-limit witnesses still in scope for the exterior spin events. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering
open private colour_joint_window from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourOutside
open private impulseActiveObservable from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {H : Hilbert} {c : Constants}

/-- The joint shell of `sharp_signed_inner_colour_joint_shell` on the
literal witnesses, so its output uses the same colour as the TT event. -/
theorem sharp_signed_inner_colour_joint_shell_of_limits {n : ℕ} (C : WickVertexCubeFamily n)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows n c) (hd : 25 ≤ w.d)
    (hcap : ∀ j, w.cap j ≤ 2*⌊((2 : ℝ)^(w.d+j))^2*(w.J j)^(-1/8 : ℝ)⌋₊)
    (S : Sectors H) {A : ℝ}
    (U : Fin 2 → ℕ → ℕ → Op H) (W : Fin 2 → ℕ → ℝ → Unitary H H)
    (V : Fin 2 → ℝ → Unitary H H) :
    let r (j : ℕ) := (2 : ℝ)^(w.d+j)
    let ℓ (j : ℕ) := wickVertexDyadicStageLength (w.J j)
    let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
    (∀ i j n u v, ⟪u, U i j n v⟫_ℂ =
      wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (w.I n) S (w.cap n) (w.F n) (D j) u v) →
    (∀ i M (t : ℝ) (v : H.E),
      let T (j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
        wickVertexDyadic_projectedShell S c.hbar (w.C₁/r n) (w.C₂/(r n)^2) (U i j n + (U i j n).adjoint)
      Tendsto (fun j => NormedSpace.exp (((t : ℂ)*Complex.I) • T j) v) atTop (𝓝 (W i M t v))) →
    (∀ i (v : H.E), TendstoUniformly (fun M t => W i M (-t/c.hbar) v) (fun t => V i t v) atTop) →
    (∀ i, (V i 1).symm = V i (-1)) ∧
    ∃ B ≥ (1 : ℝ), ∀ {α β : ℝ}, 0 < α → α < β →
      ∀ N : ℕ, ∃ K > (0 : ℝ), ∀ᶠ d : ℝ in atTop,
        ∀ (i : Fin 2) (t : ℝ), t = 1 ∨ t = -1 →
        ∀ (Bₐ : Set ℝ) (hBₐ : MeasurableSet Bₐ),
          (∀ j : ℕ, Nat.sqrt (w.d+j) % 2 = i.val →
            wickVertexDyadic_annulus ((2 : ℝ)^(w.d+j)) (wickVertexDyadicStageLength (w.J j)) ⊆
              {k | ‖k‖ ∈ Bₐ} ∨
            Disjoint (wickVertexDyadic_annulus ((2 : ℝ)^(w.d+j)) (wickVertexDyadicStageLength (w.J j)))
              {k | ‖k‖ ∈ Bₐ}) →
          ∀ {l u : ℝ}, d^(9/10 : ℝ) ≤ l → l ≤ u → ∀ v : H.E,
            (∀ m, ∀ᵐ k ∂volume, (∃ j : Fin m, ‖k j‖ ∈ Bₐ ∧ A*d^(-14/100 : ℝ) < ‖k j‖) →
              S.wave m v k = 0) →
            let E := impulseActiveEnergy S c.hbar (hBₐ.preimage continuous_norm.measurable)
            let O := impulseActiveEnergy S c.hbar (hBₐ.compl.preimage continuous_norm.measurable)
            E.P (Icc l u) v = v → O.P (Iic (d^α)) v = v →
            let z := V i t v
            let y := E.P (Icc (l/B) (B*u)) (O.P (Iic (d^β)) z)
            E.P (Icc (l/B) (B*u)) y = y ∧ O.P (Iic (d^β)) y = y ∧
            ‖z-y‖ ≤ K/d^N * ‖v‖ := by
  intro r ℓ D hU hW hV
  obtain ⟨hInv,B,hB,hActive⟩ := sharp_signed_inner_colour_active_shell_of_limits
    C R hρ hρ₀ hρ₁ w hd hcap S (A := A) U W V hU hW hV
  obtain ⟨θ,hθ,q,hq,hOutside⟩ := sharp_colour_whole_band_exp
    C R hρ hρ₀ hρ₁ w hd hcap S U W V hU hW hV
  refine ⟨hInv,B,hB,?_⟩
  intro α β hα hαβ N
  obtain ⟨K,hK,hN⟩ := hActive N
  refine ⟨2*K+1, by positivity, ?_⟩
  have hβ := hα.trans hαβ
  filter_upwards [eventually_gt_atTop (0 : ℝ), hN, colour_exp_ratio_rapid hθ hq hαβ hβ N]
    with d hd₀ hdAct hdOut
  intro i t ht Bₐ hBₐ hBand l u hl hlu v hvLeg E O hvE hvO z y
  have hComp (j : ℕ) (hj : Nat.sqrt (w.d+j) % 2 = i.val) :
      wickVertexDyadic_annulus ((2 : ℝ)^(w.d+j)) (wickVertexDyadicStageLength (w.J j)) ⊆
        {k | ‖k‖ ∈ Bₐᶜ} ∨
      Disjoint (wickVertexDyadic_annulus ((2 : ℝ)^(w.d+j)) (wickVertexDyadicStageLength (w.J j)))
        {k | ‖k‖ ∈ Bₐᶜ} := by
    rcases hBand j hj with hIn | hOff
    · exact Or.inr (disjoint_left.mpr fun _ hp hOut => hOut (hIn hp))
    · exact Or.inl fun _ hp hIn => disjoint_left.mp hOff hp hIn
  have ht₁ : |t| ≤ 1 := by rcases ht with rfl | rfl <;> norm_num
  have hTails := hdAct i t ht Bₐ hBₐ hBand hl hlu v hvLeg hvE
  have hOut : ‖O.P (Ioi (d^β)) z‖ ≤ 1/d^N * ‖v‖ :=
    (hOutside i t ht₁ Bₐᶜ hBₐ.compl hComp _ _ (Real.rpow_nonneg hd₀.le _) v hvO).trans
      (mul_le_mul_of_nonneg_right hdOut (norm_nonneg _))
  have hComm (v' : H.E) :
      E.P (Icc (l/B) (B*u)) (O.P (Iic (d^β)) v') =
        O.P (Iic (d^β)) (E.P (Icc (l/B) (B*u)) v') :=
    DFunLike.congr_fun (wickVertexDyadic_observable_event_comp S
      (impulseActiveObservable c.hbar (hBₐ.preimage continuous_norm.measurable))
      (impulseActiveObservable c.hbar (hBₐ.compl.preimage continuous_norm.measurable))
      measurableSet_Icc measurableSet_Iic) v'
  have hl₀ : 0 ≤ l := (Real.rpow_nonneg hd₀.le _).trans hl
  have hlu' : l/B ≤ B*u := ((div_le_self hl₀ hB).trans hlu).trans
    (le_mul_of_one_le_left (hl₀.trans hlu) hB)
  obtain ⟨hyE,hyO,hy⟩ := colour_joint_window E O hlu' hComm z
  refine ⟨hyE,hyO,hy.trans ?_⟩
  calc
    _ ≤ K/d^N * ‖v‖ + K/d^N * ‖v‖ + 1/d^N * ‖v‖ :=
      add_le_add (add_le_add hTails.1 hTails.2) hOut
    _ = _ := by ring


end QG.Scalar.Dynamics.Radiation
