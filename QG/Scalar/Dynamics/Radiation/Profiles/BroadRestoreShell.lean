import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadProjected

/-! Removing the intermediate projection of the translated shell. The
carrier mask is tested only on the input and the ordered Taylor output. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

open Scattering
open Scattering.RadialRegistration (base)

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {i : ℕ → ℕ} {L R D B : ℕ → ℝ} {y : ℕ → Amp}
    {δ a : ℝ}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy


private theorem broad_restore_price {l R d : ℝ} (hl : 1 ≤ l) (hR : 1 ≤ R) (hd : 0 ≤ d)
    (rate : l^3*l^(-12:ℝ)+2*l^3*l^(-12:ℝ)+l^(-932/1000:ℝ)*R^(3/2:ℝ)*l^(1/2000:ℝ)+
          2*l^(-12:ℝ)+l^(-12:ℝ) ≤ l^(-931/1000:ℝ)*R^(3/2:ℝ))
    {a b e f g : ℝ} (ha : a ≤ l^(-12:ℝ)*d) (hb : b ≤ l^(-12:ℝ)*d)
    (he : e ≤ l^(-932/1000:ℝ)*R^(3/2:ℝ)*(l^(1/2000:ℝ)*d))
    (hf : f ≤ l^(-12:ℝ)*d) (hg : g ≤ l^(-12:ℝ)*d) :
    l^3*a+2*l^3*b+e+2*f+g ≤ l^(-931/1000:ℝ)*R^(3/2:ℝ)*d := by
  have hl₀ := zero_le_one.trans hl
  have hR₀ := zero_le_one.trans hR
  refine (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ l^3))
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*l^3))) he)
    (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 2))) hg).trans ?_
  simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right rate hd

theorem broad_restore_shell (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (hδ : 0 < δ) (ha : 0 < a) (M : ℕ → ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ (hl : 1 ≤ l) {R d : ℝ} (hR : 1 ≤ R), R ≤ l^(41/100:ℝ) →
      0 ≤ d → ∀ j, l^(98/100:ℝ) ≤ idealColourCutRadius w j →
        idealColourCutRadius w j ≤ l^(102/100:ℝ) →
      ∀ (B : ℝ) {y : Amp}, SmoothEnergy y → (∀ m, xNorm m y ≤ M m) →
      ∀ hf : Amplitude (toAmp c y), normAmp (toAmp c y) ≤ l^(1/20000:ℝ) →
      ∀ {Y}, BroadTaylorRow C w j δ a B hl hf Y → ∀ v : EnergyCore,
        let s := idealColourCutRadius w j
        let e := broadCoreScale c (hR.trans (le_max_left R (l/s)))
        let E := (completedSectors.fock c.hbar).energy
        let U : Unitary completedHilbert completedHilbert :=
          pulseLabFrame (base c) completedSectors l (l • toAmp c y)
        let H := newtonGlobalSmooth c δ a B s (w.J j)
        let u := U v.1
        let z := U (Y v).1
        ‖movingCorePower E 93 (e v)‖ ≤ l^(1/2000:ℝ)*d →
        ∀ (hD : 0 ≤ 2*l^(201/200:ℝ)) (P : Op completedHilbert), NewtonColourMask c P →
          ‖P u-u‖ ≤ l^(-12:ℝ)*d → ‖P z-z‖ ≤ l^(-12:ℝ)*d →
          ∀ b q : completedHilbert.E, boundedEnergy (base c) (l^(201/200:ℝ)) b →
            boundedEnergy (base c) (l^(201/200:ℝ)) q →
            ‖u-b‖ ≤ l^(-12:ℝ)*d → ‖z-q‖ ≤ l^(-12:ℝ)*d →
            ‖(P*H*broadReference C w hD j*H*P) u-z‖ ≤ l^(-931/1000:ℝ)*R^(3/2:ℝ)*d := by
  filter_upwards [broad_projected C w hδ ha M,broad_reference_band C w,broad_reference_clip C w,
    broad_reference_ceiling c,broad_final_rate] with l proj band clip ceil rate
  intro hl R d hR hRange hd j hs hs' B y hy hM hf hSize Y hY v s e E U H u z
    hGraph hD P hP hu hz b q hb hq hb' hq'
  let X := E.P (Iic ((3/2)*l^(201/200:ℝ)))
  let T := broadReference C w hD j
  have hl₀ := zero_lt_one.trans_le hl
  have hR₀ := zero_lt_one.trans_le hR
  have hX (x : completedHilbert.E) : ‖X x‖ ≤ ‖x‖ :=
    Events.contract ⟨E.P,E.unit,E.symm,E.inter⟩ measurableSet_Iic x
  have hH : NewtonColourMask c H := newton_global_smooth_mask c δ a B s (w.J j)
  have hT (x : completedHilbert.E) : ‖(H*T*H) x‖ ≤ l^3*‖x‖ := by
    have hNorm : ‖T‖ ≤ l^3 := clip hD ceil.1 j hs'
    exact (hH.contract _).trans ((T.le_opNorm (H x)).trans
      (mul_le_mul hNorm (hH.contract x) (norm_nonneg _) (by positivity)))
  have hFix : X q = q := boundedEnergy_mono
    (le_mul_of_one_le_left (Real.rpow_nonneg hl₀.le _) (by norm_num : (1:ℝ) ≤ 3/2)) hq
  have hErr := proj hl hR hRange j hs hs' B hy (fun k _ => hM k) hf hSize hY hD le_rfl ceil.1 v
  rw [mul_assoc P H, mul_assoc P (H*broadReference C w hD j)]
  refine (broad_restore_norm X P (H*T*H) hX hP.contract hT u z b q
    ((band hD le_rfl j).2 hH b hb) hFix).trans ?_
  exact broad_restore_price hl hR hd (rate hR hRange).2.2.2 hu hb'
    (hErr.trans (mul_le_mul_of_nonneg_left hGraph (by positivity))) hq' hz

end QG.Scalar.Dynamics.Radiation
