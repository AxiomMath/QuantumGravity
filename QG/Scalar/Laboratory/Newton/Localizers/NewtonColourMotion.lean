import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourGraph
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourPhysical
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRestoration
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourVelocity
import QG.Scalar.Laboratory.Newton.Shear.NewtonDriftBall

/-! The two signed motions on a Newton load. All local comparisons are
made on finite counts, before closing the colour or installing its slabs. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral Fields
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The physical weighted form at both signs, expressed using only the
hidden and raw rows and the position test. -/
def NewtonColourRawForm (c : Constants) (s : Schedule) (visible first : ℕ)
    (stage : ℕ → ℕ) (K H : ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (d : ℝ) : Prop :=
  ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    let W : Op completedHilbert := (base c).F.energy.bounded (newtonColourWeight d σ)
    ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      (base c).F.energy.P (Icc (d/4) (4*d)) v = v →
        |(⟪W v, W (newtonColourRaw c s visible first stage K H near n v)⟫_ℂ).im| ≤
          c.hbar * d / 2000 * ‖W v‖^2

/-- The centre and its scaled velocity are chosen before the incident
vectors. The target F is used at both placements of every active
narrow window. Only the central energy projection of its expansion
is required. -/
def NewtonColourMotion (c : Constants) (s : Schedule) (visible : ℕ) (stage : ℕ → ℕ)
    (K H : ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (b L t p M A : ℝ) (f : ℝ → Amp) : Prop :=
  (∀ u, Amplitude (f u)) ∧ (∀ u, Amplitude (weightAmp (labelWeight 1) (f u))) ∧
  let d := L * normAmp (toEnergy c (f 0))^2
  ∀ u ∈ uIcc 0 t,
    (∀ j, Amplitude (weightAmp (labelWeight j) (f u))) ∧
    Amplitude (toEnergy c (f u)) ∧ b ≤ normAmp (toEnergy c (f u))^2 ∧
    normAmp (weightAmp (labelWeight 17) (f u)) ≤ L^(1/4:ℝ) ∧
    |L * normAmp (toEnergy c (f u))^2 - d| ≤ d/1000 ∧
    ∃ g : Amp, Amplitude g ∧ Amplitude (weightAmp (labelWeight 1) g) ∧
      Amplitude (weightAmp (labelWeight 17) g) ∧ normAmp (weightAmp (labelWeight 17) g) ≤ L^2 ∧
      HasDerivAt (fun r => ampLp (L • f r)) (ampLp g) u ∧
      HasDerivAt (fun r => ampLp (weightAmp (labelWeight 1) (L • f r)))
        (ampLp (weightAmp (labelWeight 1) g)) u ∧
      let E := completedSectors.jointEnergy c.hbar 1
      let U := (completedSectors.displacement (L • f u)).trans (completedSectors.scaling L)
      let P : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 10)
      let δ := L^(-31/32:ℝ) / 8
      ∀ v y, E.P (Iic (L^(1/8:ℝ))) v = v → Graph (E.power p) v y → ‖y‖ ≤ A →
        ∀ G : Spectrum completedHilbert, Stone G (fun r => completedSectors.displacement (r • g)) →
        ∀ z, Graph G.operator v z →
        let w := newtonColourInput c L (f u) v
        ∃ (a : ℝ) (q : completedHilbert.E) (F : Op completedHilbert),
          |a| ≤ L^3 ∧ E.graphBound 16 q L ∧
          (∀ y', Graph (E.power (p+p)) v y' → |(⟪y',q⟫_ℂ).im| ≤ c.hbar * M * ‖y‖^2) ∧
          NewtonColourCorrection c s visible stage K H near d ⌈L^4⌉₊ w F δ ∧
          ‖P (F w - U (a • v + (q - c.hbar • z)))‖ ≤ δ

private theorem colour_motion_rate (c : Constants) :
    ∀ᶠ L : ℝ in atTop, (L^6)⁻¹ + (L⁻¹ + c.hbar⁻¹ * (L^(-31/32:ℝ) + 3*L⁻¹ + L⁻¹)) ≤
      L^(-15/16:ℝ) := by
  have h := tendsto_rpow_atTop (by norm_num : 0 < (1/32:ℝ))
  filter_upwards [eventually_ge_atTop (1:ℝ), h.eventually_ge_atTop (2 + 5*c.hbar⁻¹)]
    with L hL hPrice
  have hL₀ := zero_lt_one.trans_le hL
  have hI : L⁻¹ ≤ L^(-31/32:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hSix : (L^6)⁻¹ ≤ L^(-31/32:ℝ) :=
    (inv_anti₀ hL₀ (le_self_pow₀ hL (by decide))).trans hI
  have hℏ := c.quantum
  calc
    _ ≤ L^(-31/32:ℝ) + (L^(-31/32:ℝ) +
        c.hbar⁻¹ * (L^(-31/32:ℝ) + 3*L^(-31/32:ℝ) + L^(-31/32:ℝ))) := by gcongr
    _ = (2 + 5*c.hbar⁻¹) * L^(-31/32:ℝ) := by ring
    _ ≤ L^(1/32:ℝ) * L^(-31/32:ℝ) := mul_le_mul_of_nonneg_right hPrice (by positivity)
    _ = _ := by rw [← Real.rpow_add hL₀]; norm_num

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ}
    {V X : Unitary completedHilbert completedHilbert}

/-- Signed transport for an installed colour. One large-scale threshold
works for every qualifying centre path and every incident graph ball. -/
theorem newton_colour_transport (installed : FromRows c s visible first stage K H near T C B V)
    (pos : Position c first near) (hC : 0 ≤ C) (hB : 0 < B) {i : Bool}
    (colour : Installed c s visible first stage (K i) near (T i) (2*C) B X)
    (raw : ∀ᶠ d : ℝ in atTop, NewtonColourRawForm c s visible first stage (K i) (H i) near d)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {t p M A : ℝ}, t = 1 ∨ t = -1 → 17 ≤ p → 0 ≤ M → 0 < A →
      A * Real.exp (M+1) ≤ L^(1/4:ℝ) →
      ∀ {f : ℝ → Amp},
      NewtonColourMotion c s visible stage (K i) (H i) near b L t p M (A * Real.exp (M+1)) f →
      let E := completedSectors.jointEnergy c.hbar 1
      let U (u : ℝ) := (completedSectors.displacement (L • f u)).trans (completedSectors.scaling L)
      let W := if t = 1 then X else X.symm
      ∀ {v}, E.graphBound p v A →
        ∃ w, E.P (Iic (L^(1/8:ℝ))) w = w ∧ E.graphBound p w (A * Real.exp (M+1)) ∧
          ‖W (U 0 v) - U t w‖ ≤ L^(-15/16:ℝ) := by
  have rows : ∀ᶠ d : ℝ in atTop, NewtonColourRows c s visible first stage (K i) near (T i) d := by
    filter_upwards [raw] with d h
    intro σ hσ W n v hv hE
    rw [newton_colour_read installed pos i hv]
    exact h σ hσ n v hv hE
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.mp (rows.and (newton_colour_restore c s first))
  have hE := completedSectors.joint_nonnegative c.quantum zero_le_one
  filter_upwards [newton_colour_physical colour (by positivity) hB rows hb,
    newton_colour_graph installed pos hC hb, newton_colour_velocity (c := c) completedSectors,
    colour_motion_rate c, eventually_ge_atTop (1:ℝ), eventually_ge_atTop (d₀/b)]
    with L select graph velocity rate hL hBig
  intro t p M A ht hp hM hA hPrice f motion E U W v hv
  have ht' : |t| = 1 := by rcases ht with rfl | rfl <;> norm_num
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨hf,hfw,localTest⟩ := motion
  obtain ⟨hW,hEnergy,he,hN,_⟩ := localTest 0 left_mem_uIcc
  let d := L * normAmp (toEnergy c (f 0))^2
  have hLower : b * L ≤ d := (mul_comm b L).trans_le (mul_le_mul_of_nonneg_left he hL₀.le)
  have hd := (mul_pos hb hL₀).trans_le hLower
  obtain ⟨hRows,restore⟩ := hd₀ d (((div_le_iff₀ hb).mp hBig).trans ((mul_comm L b).trans_le hLower))
  obtain ⟨J,D,hJ,hSub,hRange,physical⟩ := select (hf 0) hW hEnergy he hN
  have form := hRows.form hd D hJ hRange
  have hA' : A ≤ L^(1/4:ℝ) :=
    (le_mul_of_one_le_right hA.le (Real.one_le_exp (by positivity))).trans hPrice
  have hAL : A ≤ L := hA'.trans ((Real.rpow_le_rpow_of_exponent_le hL
    (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq (Real.rpow_one L))
  have hSixteen : 16 ≤ p := by linarith
  have hPower {w : completedHilbert.E} {k : ℝ} (hk : k ≤ p)
      (hw : E.graphBound p w (L^(1/4:ℝ))) : E.graphBound k w (L^(1/4:ℝ)) := by
    obtain ⟨y,hy,hyN⟩ := hw
    obtain ⟨z,hz,hzN⟩ := powerMono hE hk hy
    exact ⟨z,hz,hzN.trans hyN⟩
  have hw (u : ℝ) : Amplitude (weightAmp (labelWeight 1) (L • f u)) := by
    rw [weightAmp_real_smul]
    exact line_valid (hfw u) L
  let ε := L^(-31/32:ℝ) + 3 * L⁻¹
  have drift : ∃ w, E.P (Iic (L^(1/8:ℝ))) w = w ∧ E.graphBound p w (A * Real.exp (M+1)) ∧
      ‖D.generator.bounded (forward c.hbar t) (U 0 v) - U t w‖ ≤
        L⁻¹ + c.hbar⁻¹ * (ε + L⁻¹) := by
    have price : A * Real.exp (|t| * M + 1) ≤ L^(1/4:ℝ) := by
      rwa [ht',one_mul]
    have transport := newton_weight_drift .joint c completedSectors (completedSectors.scaling L)
      D.generator (D := ε) (rate := 1) t hL₀ zero_lt_one hSixteen hA hAL hM
      (fun u => L • f u) (fun u => line_valid (hf u) L) hw (U 0 v) hv
    suffices h : ∃ w, E.P (Iic (L^(1/8:ℝ))) w = w ∧
        E.graphBound p w (A * Real.exp (|t| * M + 1)) ∧
        ‖D.generator.bounded (forward c.hbar (1*t)) (U 0 v) - U t w‖ ≤
          ‖U 0 v - U 0 v‖ + L⁻¹ + |t| * (c.hbar⁻¹ * (ε + L⁻¹)) by
      simpa only [ht',one_mul,sub_self,norm_zero,zero_add] using h
    apply transport
    intro u hu
    obtain ⟨huW,huE,hb',huN,hDrift,g,hg,hg₁,hg₁₇,hgN,hd₁,hd₂,test⟩ := localTest u hu
    refine ⟨g,hg,hg₁,hd₁,hd₂,?_⟩
    intro F w y hCut hy hyN G hG z hz
    have hyM : ‖y‖ ≤ A * Real.exp (M+1) := by simpa only [ht',one_mul] using hyN
    obtain ⟨a,q,Y,ha,hq,hForm,hCorr,hExpansion⟩ := test w y hCut hy hyM G hG z hz
    have hBound : E.graphBound p w (L^(1/4:ℝ)) := ⟨y,hy,hyN.trans price⟩
    have hOutput := velocity hg hg₁₇ hgN hG hz ha (hPower hp hBound) hq
    obtain ⟨hFixed,o,hGraph,hError⟩ := graph (hf u) huW huE hb' huN hLower hDrift
      hJ hSub D form (hPower hSixteen hBound) hOutput
    refine ⟨a,q,o,hq,hForm,hGraph,?_⟩
    rw [one_smul,one_mul,show o - a • w + c.hbar • z - q =
      o - (a • w + (q - c.hbar • z)) by abel]
    apply hError.trans
    apply add_le_add_left
    let x := newtonColourInput c L (f u) w
    let P : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 10)
    let R := newtonColourRaw c s visible first stage (K i) (H i) near ⌈L^4⌉₊ x
    let a' := a • w + (q - c.hbar • z)
    have h₁ := restore (by positivity : 0 ≤ L^(-31/32:ℝ) / 8) hFixed hCorr
    have hSplit : P (R - U u a') = P (R - Y x) + P (Y x - U u a') := by
      rw [← map_add,sub_add_sub_cancel]
    rw [hSplit]
    exact ((norm_add_le _ _).trans (add_le_add h₁ hExpansion)).trans_eq (by ring)
  obtain ⟨w,hCut,hGraph,hEnd⟩ := drift
  obtain ⟨y,hy,hyN⟩ := hv
  obtain ⟨direct,inverse⟩ := physical (hPower hSixteen ⟨y,hy,hyN.trans hA'⟩)
  have hCompare : ‖W (U 0 v) - D.generator.bounded (forward c.hbar t) (U 0 v)‖ ≤ (L^6)⁻¹ := by
    rw [forwardWave, show D.generator.bounded (Recognition.wave (-t/c.hbar)) (U 0 v) =
      D.flow (-t/c.hbar) (U 0 v) from (D.stone.1 _ _).symm]
    rcases ht with rfl | rfl
    · simp only [W,ite_true]
      exact direct
    · simp only [W,ite_eq_right (by norm_num : (-1:ℝ) ≠ 1),neg_neg]
      rwa [neg_div,neg_neg] at inverse
  exact ⟨w,hCut,hGraph,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hCompare hEnd).trans rate)⟩

end QG.Scalar.Laboratory
