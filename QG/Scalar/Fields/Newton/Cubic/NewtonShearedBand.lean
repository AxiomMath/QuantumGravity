import QG.Scalar.Fields.Newton.Cubic.NewtonShearedEntry
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayOpening
import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftAction
import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftFrame

/-! The fitted joint band at the sheared centre for the full regular word. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering Witness Canonical.RadialDelay QG.Spectral QG.Scalar.Laboratory
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X x_sub)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

set_option maxHeartbeats 1800000 in
/-- The sheared entry and the uniform local tests put the full regular word
near a displaced joint band. The output label retains the order-323 bound
and the prescribed order-two accuracy. -/
theorem newton_sheared_band {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : Bool → ℕ → ℕ → Op completedHilbert}
    {H₀ Hg : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T₀ Tg : Bool → ℕ → Op completedHilbert} {C B : ℝ}
    {U₀ Ug : FactorMap (elementaryBoundary c)}
    {N q j₀ : ℕ} {ε₀ : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε₀ j₀ W}
    {D : Bool → NewtonLocalGroup c}
    (rotation : NewtonLocalRotation Z D)
    (spectators : ∀ i, NewtonRaySpectators c visible (K i))
    (localRows : FromRows c s visible first stage K H₀ near T₀ C B U₀.map)
    (globalRows : FromRows c s visible first stage K Hg near Tg C B Ug.map)
    (pos : Position c first near) (hC : 0 ≤ C) (hB : 0 < B)
    (hidden : ∀ i, Hidden c visible (K i) C)
    (raw : ∀ i, Raw c visible first stage (K i) (H₀ i) C)
    (rows : NewtonRaySum Z H₀)
    (localForm : ∀ i, ∀ᶠ d : ℝ in atTop,
      NewtonColourRawForm c s visible first stage (K i) (H₀ i) near d)
    (globalForm : ∀ i, ∀ᶠ d : ℝ in atTop,
      NewtonColourRawForm c s visible first stage (K i) (Hg i) near d)
    (growth : Tendsto stage atTop atTop)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ} {A : Shear c}
    (supply : NewtonOrderProfiles c Hg W rate 320 323)
    (arcs : NewtonProfileArcs c s visible stage K Hg near)
    (windows : WindowTests E (newtonWindowCost cost rate) W first)
    (fitted : NewtonHitFitted s visible first stage K near D A)
    {V : Unitary completedHilbert completedHilbert} (soft : NewtonSoftAction c completedSectors V)
    {target : Amp} (ht : X 2 target) (hpos : 0 < normAmp target)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) {g : Amp}, Amplitude g →
      (∀ j, Amplitude (weightAmp (labelWeight j) g)) → X 2 (toEnergy c g) →
      xNorm 2 (toEnergy c g - target) ≤ ρ →
      let x := responseLargeKickCenterLabel A hL g
      normAmp (weightAmp (labelWeight 323) x) ≤ R →
      let θ : ℝ := 1/(64*320)
      let E := completedSectors.jointEnergy c.hbar 1
      let U (z : Amp) := (completedSectors.displacement (L • z)).trans (completedSectors.scaling L)
      let Wg : Unitary completedHilbert completedHilbert :=
        (Z.regular (U₀.inverse.trans Ug)).map
      ∀ {u v : completedHilbert.E}, E.P (Iic (L^θ)) v = v → ‖v‖ ≤ 1 →
        ‖u - V (Wg (U x v))‖ ≤ L⁻¹ →
        ∃ y : Amp, Amplitude y ∧ (∀ j, Amplitude (weightAmp (labelWeight j) y)) ∧
          normAmp (weightAmp (labelWeight 323) y) ≤ R+2 ∧ X 2 (toEnergy c y) ∧
          xNorm 2 (toEnergy c y - newtonStrongCentre c target) ≤ ε ∧
          ∃ w, E.P (Iic (L^(1/256:ℝ))) w = w ∧ ‖w‖ ≤ 1 ∧
            ‖u - U y w‖ ≤ 2*L^(-(7/8):ℝ) := by
  let z := newtonStrongCentre c target
  obtain ⟨hzX, hzPos⟩ := newton_shear_positive c ht hpos
  have hCentre : ∀ p ∈ ({z} : Set Amp), Amplitude p ∧ 0 < normAmp p := by
    rintro p (rfl : p = z)
    exact ⟨(amplitude_norm_of_X hzX).1, hzPos⟩
  obtain ⟨δ, hδ, hSoft⟩ := soft {z} hCentre
    (isCompact_singleton.image_of_continuousOn (continuousOn_singleton _ _))
  obtain ⟨b, hb, load, hLoad, ρ, hρ, entry⟩ :=
    newton_sheared_entry supply arcs windows fitted ht hpos hR (lt_min hε hδ)
  have hJoint := completedSectors.joint_nonnegative c.quantum zero_le_one
  have hp : (17:ℝ) ≤ 320 := by norm_num
  have large := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually_ge_atTop (R+2)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [entry, eventually_ge_atTop (1:ℝ), large, newton_turn_prices hp one_pos,
    newton_ray_tests_rows (R := 1) (H := H₀) (s := s) le_rfl rotation spectators
      pos hC hidden raw rows growth hLoad hb hLoad,
    newton_local_opening (U₀ := U₀) (Ug := Ug) rotation localRows globalRows pos hC hB
      hidden raw localForm globalForm hb,
    hSoft, newton_soft_frame_cut hJoint]
    with L enter hL₁ hLarge prices tests opening softAtL cut
  intro hL g hg hgW hgEnergy hNear x h323 θ En U Wg u v hv hvN initial
  obtain ⟨y, hy, hyW, hySize, hyNear, forwardPair, hUpper, hMean, position⟩ :=
    enter hL hg hgW hgEnergy hNear h323
  have hL₆₄ : 0 < L^(1/64:ℝ) := Real.rpow_pos_of_pos hL _
  have hPrice : (1+L^θ)^(320:ℝ) * L^(1/64:ℝ) ≤ L^(1/4:ℝ) :=
    (prices hL₆₄ hL₆₄ hL₆₄ le_rfl le_rfl le_rfl).1
  have pair : NewtonColourPair c s visible stage K Hg near false b L 320
      ((1+L^θ)^(320:ℝ)) (L^(1/4:ℝ)) x y := by
    obtain ⟨f,k,M,N,hf,join,hk,hM,hN,price,left,right⟩ := forwardPair
    exact ⟨f,k,M,N,hf,join,hk,hM,hN,price.trans hPrice,left,right⟩
  obtain ⟨hx, hxW, _, hLower, input⟩ := newton_ray_incident hL₁ hp le_rfl pair
  obtain ⟨hv', hvGraph⟩ := input hv hvN
  have hx₆₅ : normAmp (weightAmp (labelWeight 65) x) ≤ L^(1/4:ℝ) :=
    (newton_lower_label (by decide : 65 ≤ 323) hx (hxW 323)).2.trans
      (h323.trans ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans hLarge))
  have hTail := opening (le_rfl : (320:ℝ) ≤ 320) pair v hv hvN
    (tests hx hxW (by simpa only [one_mul] using hx₆₅) hMean hLower hUpper
      hv' hvN hvGraph (position v hv hvN))
  have hyX : X 2 (toEnergy c y) := (newton_energy_label c 2 hy (hyW 3)).1
  have hyDist : normAmp (toEnergy c y - z) ≤ δ :=
    (amplitude_norm_of_X (x_sub hyX hzX)).2.trans (hyNear.trans (min_le_right _ _))
  have hy₁₇ : normAmp (weightAmp (labelWeight 17) y) ≤ L^(1/4:ℝ) :=
    (newton_lower_label (by decide : 17 ≤ 323) hy (hyW 323)).2.trans (hySize.trans hLarge)
  let v₀ := (Wg.trans V).symm u
  have hInitial : ‖v₀ - U x v‖ ≤ L⁻¹ := by
    rw [← (Wg.trans V).norm_map, map_sub]
    change ‖(Wg.trans V) ((Wg.trans V).symm u) - V (Wg (U x v))‖ ≤ _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact initial
  have hv₀ : ‖U x v‖ ≤ 1 := ((U x).norm_map v).le.trans hvN
  obtain ⟨w, hw, hwN, hOut⟩ := cut (U y) Wg V (v := v₀) (u := U x v) hv₀ hInitial hTail
    (fun w hw => (softAtL z (mem_singleton z) (amplitude_norm_of_X hyX).1 hyDist hy hyW hy₁₇
      (NewtonWeight.free .joint (c := c) (S := completedSectors) (by norm_num) hw)).1)
  have hWord : V (Wg v₀) = u := (Wg.trans V).apply_symm_apply u
  rw [hWord] at hOut
  exact ⟨y, hy, hyW, hySize, hyX, hyNear.trans (min_le_left _ _), w, hw, hwN, hOut⟩

end QG.Scalar.Fields
