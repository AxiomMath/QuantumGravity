import QG.Scalar.Fields.Newton.Profiles.NewtonColourRate
import QG.Scalar.Fields.Newton.Profiles.NewtonSoftTransportRate
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnWait

/-! The temporal column between the two actual regular frames.
Keep the propagated graph vectors throughout the two colour products. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering Witness Canonical.RadialDelay QG.Spectral QG.Scalar.Laboratory
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- The fitted wait starts on the actual incident column. Its residual at
the reverse endpoint has a fourth free graph and the same terminal
label has the sixth weight needed for the physical square. -/
theorem newton_turn_temporal {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : Bool → ℕ → ℕ → Op completedHilbert}
    {H₀ Hg : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T₀ Tg : Bool → ℕ → Op completedHilbert} {C B : ℝ}
    {U₀ Ug : FactorMap (elementaryBoundary c)}
    {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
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
    {A : Shear c} {a t : ℝ} {O : ℕ → Op completedHilbert} {z : Label} {target : Amp}
    {flat : Spectral completedHilbert Four} {pulse V : Unitary completedHilbert completedHilbert}
    (cost : NewtonDyadResidual c completedSectors flat pulse a O .joint)
    (soft : NewtonSoftAction c completedSectors V)
    (flight : NewtonTurnPath s visible first stage K Hg near D A a O z target t) :
    ∀ η > (0:ℝ), ∃ θ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      let E := completedSectors.jointEnergy c.hbar 1
      let reg := (Z.regular (U₀.inverse.trans Ug)).map.trans V
      let F (f : Amp) := (completedSectors.displacement
        (L • responseLargeKickCenterLabel A hL f)).trans ((completedSectors.scaling L).trans reg)
      ∀ u v, ‖u‖ ≤ 1 → E.P (Iic (L^θ)) v = v → ‖v‖ ≤ 1 →
        ‖u - F (amplitude c.hbar z) v‖ ≤ L⁻¹ →
        ∃ (Y : Amp) (w : completedHilbert.E),
          X 6 Y ∧ Amplitude (toAmp c Y) ∧ xNorm 6 (Y-target) ≤ η ∧
          (completedSectors.fock c.hbar).energy.graphBound 4 w (L^(1/4:ℝ)) ∧
          (let f := responseLargeKickCenterLabel A hL (toAmp c Y)
           Amplitude (weightAmp (labelWeight 6) f) ∧
             normAmp (weightAmp (labelWeight 6) f) ≤ L^(1/4:ℝ)) ∧
          ‖flat.bounded (fun p => forward c.hbar (L*t) p.1) (pulse u) -
            pulse (F (toAmp c Y) w)‖ ≤ 7 * L^(-59/64:ℝ) := by
  obtain ⟨P,hP,hCompact,paths⟩ := flight
  obtain ⟨ρ,hρ,transport⟩ := newton_soft_transport_rate cost soft hP hCompact t
  intro η hη
  obtain ⟨p,hp,b,hb,R₁,hR₁,path⟩ := paths ρ hρ η hη
  obtain ⟨Q,_,bound⟩ := newton_turn_amplitude A hR₁
  obtain ⟨R₂,hR₂,polynomial⟩ := newton_turn_polynomial c hR₁
  obtain ⟨N₀,hN₀,high⟩ := newton_turn_high hR₂
  have hp₀ : 0 < p := by linarith only [hp]
  let θ := 1/(64*p)
  let z₀ := amplitude c.hbar z
  let R₀ := normAmp (weightAmp (labelWeight 3) z₀)
  obtain ⟨M₀,hM₀,shear⟩ := newton_turn_shear A (show 0 ≤ R₀ from Real.sqrt_nonneg _)
  obtain ⟨U,hU,load⟩ := newton_turn_load c hM₀
  obtain ⟨T,hT⟩ := hCompact.isBounded.exists_norm_le
  let W₀ := (ρ + T)^2
  let price := max U (4*W₀ + Q^2 + 1)
  have hPrice : 0 < price := hU.trans_le (le_max_left _ _)
  refine ⟨θ,by unfold θ; positivity,?_⟩
  filter_upwards [path, transport, eventually_ge_atTop (1:ℝ), newton_turn_entry_label (c := c) z,
    shear, newton_turn_drift A hR₂, high, newton_turn_prices hp one_pos,
    newton_turn_local_rows rotation spectators localRows pos hC hB hidden raw rows localForm
      growth hb hPrice hN₀,
    newton_colour_entry_rate globalRows pos hC hB globalForm hb,
    newton_colour_exit_rate globalRows pos hC hB globalForm hb]
    with L moves move hL₁ label fit drift order prices compare enter exit
  intro hL E reg F u v hu hv hvN initial
  obtain ⟨f,Y,M,hSmooth,hAmp,hFit,hSize,hNorm,hM,hExp,hForward,hMiddle,hReverse,hIn,hOut⟩ :=
    moves hL
  obtain ⟨hY,hY₆⟩ := Geometry.lower_X (n := 6) (by decide) hSmooth
  let R := L^(1/(16*p))
  let H := (1+R)^p
  let J := H * Real.exp (|t| * M + 1)
  let y := responseLargeKickCenterLabel A hL (toAmp c Y)
  let G : Unitary completedHilbert completedHilbert := Z.inner.map.trans U₀.map.symm
  let Wg : Unitary completedHilbert completedHilbert := (Z.regular (U₀.inverse.trans Ug)).map
  let Df (g : Amp) := (completedSectors.displacement (L • g)).trans (completedSectors.scaling L)
  have hH : 0 < H := by unfold H R; positivity
  have hJ : 0 < J := mul_pos hH (Real.exp_pos _)
  have hL₆₄ : 0 < L^(1/64:ℝ) := by positivity
  obtain ⟨hD,hEntry,hPaid,hLast⟩ :=
    prices hL₆₄ (Real.exp_pos _) hL₆₄ le_rfl hExp le_rfl
  obtain ⟨_,_,he,hlow,input⟩ := newton_ray_incident hL₁ hp hD hForward
  obtain ⟨hv',hvG⟩ := input hv hvN
  obtain ⟨hx,hxW,hx₁,hx₆₅⟩ := fit hL label.1 label.2.1 le_rfl label.2.2
  obtain ⟨ha,hu'⟩ := load hx hxW hx₁
  have hU' : U ≤ price := le_max_left _ _
  have step := compare hx hxW he hlow (hu'.trans hU') (ha.trans hU')
    (newton_ray_weight hx hxW hx₆₅ (by decide))
    (hx₆₅.trans (le_mul_of_one_le_left (by positivity) hN₀)) v hv' hvN hvG (hIn v hv hvN)
  obtain ⟨v₀,⟨g,hg,hgN⟩,forwardStep⟩ := enter hp hD hForward G v hv hvN step
  have hv₀ : E.graphBound p v₀ H :=
    ⟨g,hg,hgN.trans (hEntry.trans (mul_le_of_le_one_left hH.le (by norm_num)))⟩
  have hNear : ‖u - V (Df (f 0) v₀)‖ ≤ 4 * L^(-15/16:ℝ) := by
    have inv : L⁻¹ ≤ L^(-15/16:ℝ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F z₀ v) _).trans ?_
    have hxv : ‖F z₀ v - V (Df (f 0) v₀)‖ ≤ 3 * L^(-15/16:ℝ) := by
      change ‖V (Wg (Df (responseLargeKickCenterLabel A hL z₀) v)) - _‖ ≤ _
      rw [← map_sub,V.norm_map]
      exact forwardStep
    linarith only [initial.trans inv,hxv]
  obtain ⟨w,hw,hwN,middleStep⟩ := move hp hM hH hPaid hMiddle u hv₀ hu hNear
  have hStart : normAmp (toEnergy c (f t))^2 ≤ W₀ := by
    obtain ⟨hf,⟨k,hk,hk'⟩,_⟩ := hMiddle.2.2 t right_mem_uIcc
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2
    change normAmp (toEnergy c (f t)) ≤ ρ + T
    rw [← ampLp_norm hf,add_comm ρ T]
    refine (norm_le_insert' _ (ampLp k)).trans (add_le_add (hT _ (mem_image_of_mem _ hk)) ?_)
    rw [← ampLp_sub hf (hP k hk).1,ampLp_norm (amplitude_sub hf (hP k hk).1)]
    exact hk'
  have hy := bound hY hAmp (hY₆.trans hSize) hNorm hL
  obtain ⟨hyA,hyW,he',hfloor,hy₁₇,hUpper,hMean⟩ := newton_turn_terminal hL hReverse hStart hy
  obtain ⟨hPoly,hPolyN⟩ := polynomial hSmooth hAmp hSize hNorm
  obtain ⟨hd,hdN⟩ := drift hL hAmp hPoly hPolyN
  have hy₆₅ := order hAmp hyA hPoly hPolyN hd hdN (hyW 17) hy₁₇
  have hV : 4*W₀ + Q^2 + 1 ≤ price := le_max_right _ _
  have hV' : 4*W₀ ≤ price := (by linarith only [sq_nonneg Q] :
    4*W₀ ≤ 4*W₀ + Q^2 + 1).trans hV
  have pair : NewtonColourPair c s visible stage K Hg near
      true b L p J (L^(1/4:ℝ)) (f t) y := by
    obtain ⟨k,l,m,n,hk,join,hl,hm,hn,charge,left,right⟩ := hReverse
    exact ⟨k,l,m,n,hk,join,hl,hm,hn,charge.trans hLast,left,right⟩
  obtain ⟨a₁,⟨k,hk,hkN⟩,reverseStep⟩ := exit hp hJ pair G (fun r hr hrN hrG =>
    compare hyA hyW he' hfloor (hUpper.trans hV') (hMean.trans hV) hy₁₇ hy₆₅
      r hr hrN hrG (hOut r hr hrN hrG)) w hw hwN
  obtain ⟨k₄,hk₄,hk₄N⟩ := powerMono (completedSectors.joint_nonnegative c.quantum zero_le_one)
    (show (4:ℝ) ≤ p by linarith only [hp]) hk
  have h₄ := NewtonWeight.free .joint (S := completedSectors) (c := c) (by norm_num : (0:ℝ) ≤ 4)
    ⟨k₄,hk₄,hk₄N.trans hkN⟩
  have hy₆ := newton_lower_label (by decide : 6 ≤ 17) hyA (hyW 17)
  refine ⟨Y,a₁,hY,hAmp,hFit,h₄,⟨hy₆.1,hy₆.2.trans hy₁₇⟩,?_⟩
  have hOutErr : ‖pulse (V (Df (f t) w)) - pulse (F (toAmp c Y) a₁)‖ ≤ 6 * L^(-59/64:ℝ) := by
    change ‖pulse (V (Df (f t) w)) - pulse (V (Wg (Df y a₁)))‖ ≤ _
    rw [← map_sub,pulse.norm_map,← map_sub,V.norm_map]
    exact reverseStep.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)) (by norm_num))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add middleStep hOutErr).trans_eq (by ring))

end QG.Scalar.Fields
