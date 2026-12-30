import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnAmplitude
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnDrift
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnEntry
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnExit
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnLoad
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnLocal
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnPath
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnPolynomial
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnPrices
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnShear
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnTerminal

/-! Both endpoint projections for the signed waiting time. The inverse
word is tested on the low output of its two signed colours. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering Witness Canonical.RadialDelay QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000

/-- Joint propagation through the actual two colour factors on both
sides of the temporal evolution, at a single pair of fitted labels. -/
theorem newton_turn_wait_rows {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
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
    (flight : NewtonTurnPath s visible first stage K Hg near D
      A a O z target t) :
    NewtonBandWait A completedSectors (Z.regular (U₀.inverse.trans Ug)).map a O z target t .joint := by
  obtain ⟨P,hP,hCompact,paths⟩ := flight
  refine ⟨P,hP,hCompact,?_⟩
  intro ρ hρ η hη
  obtain ⟨p,hp,b,hb,R₁,hR₁,path⟩ := paths ρ hρ η hη
  obtain ⟨Q,_,bound⟩ := newton_turn_amplitude A hR₁
  obtain ⟨R₂,hR₂,polynomial⟩ := newton_turn_polynomial c hR₁
  obtain ⟨F,hF,high⟩ := newton_turn_high hR₂
  have hp₀ : 0 < p := by linarith only [hp]
  let θ := 1/(64*p)
  let z₀ := amplitude c.hbar z
  let R₀ := normAmp (weightAmp (labelWeight 3) z₀)
  obtain ⟨M₀,hM₀,shear⟩ := newton_turn_shear A (show 0 ≤ R₀ from Real.sqrt_nonneg _)
  obtain ⟨U,hU,load⟩ := newton_turn_load c hM₀
  obtain ⟨T,hT⟩ := hCompact.isBounded.exists_norm_le
  let V := (ρ + T)^2
  let price := max U (4*V + Q^2 + 1)
  have hPrice : 0 < price := hU.trans_le (le_max_left _ _)
  refine ⟨θ,by unfold θ; positivity,?_⟩
  filter_upwards [path, eventually_ge_atTop (1:ℝ), newton_turn_entry_label (c := c) z,
    shear, newton_turn_drift A hR₂, high, newton_turn_prices hp hη,
    newton_turn_local_rows rotation spectators localRows pos hC hB hidden raw rows localForm growth hb hPrice hF,
    newton_turn_entry globalRows pos hC hB globalForm hb hη,
    newton_turn_exit globalRows pos hC hB globalForm hb hη]
    with L moves hL₁ label fit drift order prices compare enter exit
  intro hL
  obtain ⟨f,Y,M,hSmooth,hAmp,hFit,hSize,hNorm,hM,hExp,hForward,hMiddle,hReverse,hIn,hOut⟩ :=
    moves hL
  obtain ⟨hY,hY₆⟩ := Geometry.lower_X (n := 6) (by decide) hSmooth
  let R := L^(1/(16*p))
  let J := (1+R)^p * Real.exp (|t| * M + 1)
  let y := responseLargeKickCenterLabel A hL (toAmp c Y)
  let G : Unitary completedHilbert completedHilbert := Z.inner.map.trans U₀.map.symm
  have hR : 0 ≤ R := Real.rpow_nonneg hL.le _
  have hJ : 0 < J := by unfold J; positivity
  have hL₆₄ : 0 < L^(1/64:ℝ) := by positivity
  obtain ⟨hD,hEntry,hPaid,hLast⟩ :=
    prices hL₆₄ (Real.exp_pos _) hL₆₄ le_rfl hExp le_rfl
  refine ⟨f,Y,p,M,R,hY,hAmp,hFit,hp,hM,hR,hPaid,hMiddle,?_,?_⟩
  · intro v hv hvN
    obtain ⟨_,_,he,hlow,input⟩ := newton_ray_incident hL₁ hp hD hForward
    obtain ⟨hv',hvG⟩ := input hv hvN
    obtain ⟨hx,hxW,hx₁,hx₆₅⟩ := fit hL label.1 label.2.1 le_rfl label.2.2
    obtain ⟨ha,hu⟩ := load hx hxW hx₁
    have hU' : U ≤ price := le_max_left _ _
    have step := compare hx hxW he hlow (hu.trans hU') (ha.trans hU')
      (newton_ray_weight hx hxW hx₆₅ (by decide))
      (hx₆₅.trans (le_mul_of_one_le_left (by positivity) hF)) v hv' hvN hvG (hIn v hv hvN)
    exact enter hp hR hD hEntry hForward G v hv hvN step
  · intro w _ hw hwN
    obtain ⟨he,⟨u,hu,hNear⟩,_⟩ := hMiddle.2.2 t right_mem_uIcc
    have hStart : normAmp (toEnergy c (f t))^2 ≤ V := by
      refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2
      change normAmp (toEnergy c (f t)) ≤ ρ + T
      rw [← ampLp_norm he]
      rw [add_comm ρ T]
      refine (norm_le_insert' _ (ampLp u)).trans (add_le_add (hT _ (mem_image_of_mem _ hu)) ?_)
      rw [← ampLp_sub he (hP u hu).1,ampLp_norm (amplitude_sub he (hP u hu).1)]
      exact hNear
    have hy := bound hY hAmp (hY₆.trans hSize) hNorm hL
    obtain ⟨hyA,hyW,he',hlow,hy₁₇,hUpper,hMean⟩ := newton_turn_terminal hL hReverse hStart hy
    obtain ⟨hPoly,hPolyN⟩ := polynomial hSmooth hAmp hSize hNorm
    obtain ⟨hd,hdN⟩ := drift hL hAmp hPoly hPolyN
    have hy₆₅ := order hAmp hyA hPoly hPolyN hd hdN (hyW 17) hy₁₇
    have hV : 4*V + Q^2 + 1 ≤ price := le_max_right _ _
    have hV' : 4*V ≤ price := (by linarith only [sq_nonneg Q] : 4*V ≤ 4*V + Q^2 + 1).trans hV
    have pair : NewtonColourPair c s visible stage K Hg near
        true b L p J (L^(1/4:ℝ)) (f t) y := by
      obtain ⟨g,k,m,n,hg,join,hk,hm,hn,charge,left,right⟩ := hReverse
      exact ⟨g,k,m,n,hg,join,hk,hm,hn,charge.trans hLast,left,right⟩
    exact exit hp hJ pair G (fun v hv hvN hvG =>
      compare hyA hyW he' hlow (hUpper.trans hV') (hMean.trans hV) hy₁₇ hy₆₅
        v hv hvN hvG (hOut v hv hvN hvG)) w hw hwN

/-- Specialization to the band lifts of the common rows. -/
theorem newton_turn_wait {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : Bool → ℕ → ∀ i : ℕ, Op (bandSpace c {p | frequency c p < (r i ^ 4)⁻¹})}
    {H₀ Hg : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T₀ Tg : Bool → ℕ → Op completedHilbert} {C B : ℝ}
    {U₀ Ug : FactorMap (elementaryBoundary c)}
    {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c}
    (rotation : NewtonLocalRotation Z D)
    (localRows : FromRows c s visible first stage (fun i => hiddenLift c (K i)) H₀ near T₀ C B U₀.map)
    (globalRows : FromRows c s visible first stage (fun i => hiddenLift c (K i)) Hg near Tg C B Ug.map)
    (pos : Position c first near) (hC : 0 ≤ C) (hB : 0 < B)
    (hidden : ∀ i, Hidden c visible (hiddenLift c (K i)) C)
    (raw : ∀ i, Raw c visible first stage (hiddenLift c (K i)) (H₀ i) C)
    (rows : NewtonRaySum Z H₀)
    (localForm : ∀ i, ∀ᶠ d : ℝ in atTop,
      NewtonColourRawForm c s visible first stage (hiddenLift c (K i)) (H₀ i) near d)
    (globalForm : ∀ i, ∀ᶠ d : ℝ in atTop,
      NewtonColourRawForm c s visible first stage (hiddenLift c (K i)) (Hg i) near d)
    (growth : Tendsto stage atTop atTop)
    {A : Shear c} {a t : ℝ} {O : ℕ → Op completedHilbert} {z : Label} {target : Amp}
    (flight : NewtonTurnPath s visible first stage (fun i => hiddenLift c (K i)) Hg near D
      A a O z target t) :
    NewtonBandWait A completedSectors (Z.regular (U₀.inverse.trans Ug)).map a O z target t .joint :=
  newton_turn_wait_rows (U₀ := U₀) (Ug := Ug) rotation
    (fun i => newton_ray_spectators_lift c visible (K i)) localRows globalRows pos hC hB
    hidden raw rows localForm globalForm growth flight

end QG.Scalar.Laboratory
