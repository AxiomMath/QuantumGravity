import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourMotion
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourFittedTail

/-! The signed global product on the registered field and the fitted
projection at the entrance to the Newton experiment. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral Fields
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

/-- Two consecutive centre paths, in the physical order. In the inverse
the true colour acts first and both times are negative. -/
def NewtonColourPair (c : Constants) (s : Schedule) (visible : ℕ) (stage : ℕ → ℕ)
    (K H : Bool → ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (reverse : Bool) (b L p A D : ℝ) (x y : Amp) : Prop :=
  let t : ℝ := if reverse then -1 else 1
  ∃ (f g : ℝ → Amp) (M N : ℝ),
    f 0 = x ∧ f t = g 0 ∧ g t = y ∧ 0 ≤ M ∧ 0 ≤ N ∧
    let A₁ := A * Real.exp (M+1)
    let A₂ := A₁ * Real.exp (N+1)
    A₂ ≤ D ∧ NewtonColourMotion c s visible stage (K reverse) (H reverse) near b L t p M A₁ f ∧
      NewtonColourMotion c s visible stage (K (!reverse)) (H (!reverse)) near b L t p N A₂ g

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ}
    {V : Unitary completedHilbert completedHilbert}
    (installed : FromRows c s visible first stage K H near T C B V)
    (pos : Position c first near) (hC : 0 ≤ C) (hB : 0 < B)
    (raw : ∀ i, ∀ᶠ d : ℝ in atTop, NewtonColourRawForm c s visible first stage (K i) (H i) near d)
    {b : ℝ} (hb : 0 < b)

include installed pos hC hB raw hb

/-- Both orientations, with the same two installed maps and a single
large-scale threshold. The second step uses the first output graph. -/
theorem newton_colour_ordered :
    ∀ᶠ L : ℝ in atTop, ∀ {reverse : Bool} {p A D : ℝ} {x y : Amp},
      17 ≤ p → 0 < A → D ≤ L^(1/4:ℝ) →
      NewtonColourPair c s visible stage K H near reverse b L p A D x y →
      let E := completedSectors.jointEnergy c.hbar 1
      let U (z : Amp) := (completedSectors.displacement (L • z)).trans (completedSectors.scaling L)
      let W := if reverse then V.symm else V
      ∀ {v}, E.graphBound p v A →
        ∃ w, E.P (Iic (L^(1/8:ℝ))) w = w ∧ E.graphBound p w D ∧
          ‖W (U x v) - U y w‖ ≤ 2 * L^(-15/16:ℝ) := by
  obtain ⟨X,Y,hV,hX,hY⟩ := installed.ordered
  let Z (i : Bool) := if i then Y else X
  have hZ (i : Bool) : Installed c s visible first stage (K i) near (T i) (2*C) B (Z i) := by
    cases i
    · exact hX
    · exact hY
  have step := eventually_all.mpr fun i => newton_colour_transport installed pos hC hB
    (hZ i) (raw i) hb
  filter_upwards [step] with L move
  intro reverse p A D x y hp hA hD pair E U W v hv
  let t : ℝ := if reverse then -1 else 1
  have ht : t = 1 ∨ t = -1 := by cases reverse <;> simp [t]
  let R (i : Bool) := if t = 1 then Z i else (Z i).symm
  have word (u : completedHilbert.E) : W u = R (!reverse) (R reverse u) := by
    simp only [W,hV]
    cases reverse <;> norm_num [R,t,Z]
  obtain ⟨f,g,M,N,hx,join,hy,hM,hN,price,hf,hg⟩ := pair
  have h₁ : 0 < A * Real.exp (M+1) := by positivity
  have hPrice := price.trans hD
  have hMid := (le_mul_of_one_le_right h₁.le (Real.one_le_exp
    (show 0 ≤ N+1 by positivity))).trans hPrice
  obtain ⟨u,_,hu,firstStep⟩ := move reverse ht hp hM hA hMid hf hv
  obtain ⟨w,hw,⟨z,hz,hzN⟩,lastStep⟩ := move (!reverse) ht hp hN h₁ hPrice hg hu
  refine ⟨w,hw,⟨z,hz,hzN.trans price⟩,?_⟩
  change ‖R reverse (U (f 0) v) - U (f t) u‖ ≤ _ at firstStep
  change ‖R (!reverse) (U (g 0) u) - U (g t) w‖ ≤ _ at lastStep
  rw [hx,join] at firstStep
  rw [hy] at lastStep
  rw [word,two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (R (!reverse) (U (g 0) u)) _).trans
    (add_le_add ?_ lastStep)
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact firstStep

/-- At the opening, the local product is compared with the original
load before the global colours. Their common final centre defines the
fitted frame for every incident unit column. -/
theorem newton_colour_opening :
    ∀ᶠ L : ℝ in atTop, ∀ {p θ : ℝ} {x y : Amp}, 320 ≤ p →
      let E := completedSectors.jointEnergy c.hbar 1
      let U (z : Amp) := (completedSectors.displacement (L • z)).trans (completedSectors.scaling L)
      NewtonColourPair c s visible stage K H near false b L p ((1 + L^θ)^p) (L^(1/4:ℝ)) x y →
      ∀ (Z : Unitary completedHilbert completedHilbert) (v : completedHilbert.E),
        E.P (Iic (L^θ)) v = v → ‖v‖ ≤ 1 → ‖Z (U x v) - U x v‖ ≤ L^(-15/16:ℝ) →
        let u := (U y).symm (V (Z (U x v)))
        ‖u - E.P (Iic (L^(1/256:ℝ))) u‖ ≤ L^(-(7/8):ℝ) := by
  have hE := completedSectors.joint_nonnegative c.quantum zero_le_one
  have hRate := tendsto_rpow_atTop (show 0 < (1/16:ℝ) by norm_num)
  filter_upwards [newton_colour_ordered installed pos hC hB raw hb, eventually_ge_atTop (1:ℝ),
    hRate.eventually_ge_atTop 4] with L move hL hRate
  intro p θ x y hp E U pair Z v hv hvN localStep u
  have hL₀ := zero_lt_one.trans_le hL
  have hθ : 0 ≤ L^θ := by positivity
  have hA : 0 < (1 + L^θ)^p := by positivity
  obtain ⟨z,hz,hzN⟩ := newton_projected_power hE (show 0 ≤ p by linarith) hθ v
  rw [hv] at hz
  have hvG : E.graphBound p v ((1 + L^θ)^p) :=
    ⟨z,hz,hzN.trans (mul_le_of_le_one_right hA.le hvN)⟩
  obtain ⟨w,_,hw,globalStep⟩ := move (by linarith) hA le_rfl pair hvG
  have hCompare : ‖u - w‖ ≤ L^(-15/16:ℝ) + 2 * L^(-15/16:ℝ) := by
    rw [← (U y).norm_map, map_sub, show U y u = V (Z (U x v)) from
      LinearIsometryEquiv.apply_symm_apply _ _]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (V (U x v)) _).trans (add_le_add ?_ globalStep)
    rw [← map_sub, V.norm_map]
    exact localStep
  have hInv : L⁻¹ ≤ L^(-15/16:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  refine (newton_colour_fitted_tail hE hp hL le_rfl hw u).trans ?_
  calc
    _ ≤ 4 * L^(-15/16:ℝ) := by linarith only [hCompare,hInv]
    _ ≤ L^(1/16:ℝ) * L^(-15/16:ℝ) := mul_le_mul_of_nonneg_right hRate (by positivity)
    _ = _ := by rw [← Real.rpow_add hL₀]; norm_num

end QG.Scalar.Laboratory
