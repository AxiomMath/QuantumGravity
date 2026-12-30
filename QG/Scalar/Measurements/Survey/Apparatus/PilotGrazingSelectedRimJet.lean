import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingChronologicalRank
import QG.Scalar.Measurements.Survey.Apparatus.PilotBondiFace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The selected Bondi radius and the uniform signed zero-time grazing jet. -/

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory.PilotGrazingSelectedRimJet

open ScalarModel ScalarModel.Null Canonical Canonical.Stations
open PilotGrazingChronologicalRank
open NativePilotAdmission (PilotRadialADM PilotBondiFace)

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The fixed-coordinate candidate derivative of the incoming speed. The second
argument is date and isotropic radius. -/
def fixedSensitivity (S : Param → Param → ℝ) (q : Param × Param) : Param :=
  let L := fderiv ℝ (fun θ => S θ q.2) q.1
  (L (1,0), L (0,1))

private theorem fixedSensitivity_eq_ambient {S : Param → Param → ℝ} {q : Param × Param}
    (hS : DifferentiableAt ℝ (fun y : Param × Param => S y.1 y.2) q) :
    fixedSensitivity S q =
      (fderiv ℝ (fun y : Param × Param => S y.1 y.2) q ((1,0),0),
        fderiv ℝ (fun y : Param × Param => S y.1 y.2) q ((0,1),0)) := by
  have hp := (hasFDerivAt_id (𝕜 := ℝ) q.1).prodMk (hasFDerivAt_const q.2 q.1)
  have he := (hS.hasFDerivAt.comp q.1 hp).fderiv
  change fderiv ℝ (fun θ => S θ q.2) q.1 = _ at he
  unfold fixedSensitivity
  rw [he]
  rfl

/-- A joint open speed germ of order two supplies the fixed-coordinate mixed
derivative and its continuity on the same germ. -/
theorem fixedSensitivity_contDiffOn {S : Param → Param → ℝ}
    {O : Set (Param × Param)} (hO : IsOpen O)
    (hS : ContDiffOn ℝ 2 (fun q : Param × Param => S q.1 q.2) O) :
    ContDiffOn ℝ 1 (fixedSensitivity S) O := by
  let g (q : Param × Param) := S q.1 q.2
  have hD : ContDiffOn ℝ 1 (fderiv ℝ g) O :=
    hS.fderiv_of_isOpen hO (by norm_num)
  exact ((hD.clm_apply contDiffOn_const).prodMk (hD.clm_apply contDiffOn_const)).congr
    (fun _ hq => fixedSensitivity_eq_ambient
      ((hS.contDiffAt (hO.mem_nhds hq)).differentiableAt (by norm_num)))

/-- In a joint order-two germ the candidate derivative may be taken after
the fixed-coordinate time or radius derivative. -/
theorem fixedSensitivity_mixed {S : Param → Param → ℝ} {O : Set (Param × Param)}
    (hO : IsOpen O) (hS : ContDiffOn ℝ 2 (fun y : Param × Param => S y.1 y.2) O)
    {q : Param × Param} (hq : q ∈ O) (d : Param) :
    fixedSensitivity (fun θ p => fderiv ℝ (S θ) p d) q =
      fderiv ℝ (fixedSensitivity S) q (0,d) := by
  let g (y : Param × Param) := S y.1 y.2
  let H := fderiv ℝ (fderiv ℝ g) q
  have hD : HasFDerivAt (fderiv ℝ g) H q :=
    (((hS.contDiffAt (hO.mem_nhds hq)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt_one).hasFDerivAt
  have hEval (w : Param × Param) :
      HasFDerivAt (fun y => fderiv ℝ g y w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp H) q :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp q hD
  have hL (y : Param × Param) (hy : y ∈ O) :
      fderiv ℝ (S y.1) y.2 d = fderiv ℝ g y (0,d) := by
    have hp := (hasFDerivAt_const y.1 y.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) y.2)
    have hh := (((hS.contDiffAt (hO.mem_nhds hy)).differentiableAt
      (by norm_num)).hasFDerivAt.comp y.2 hp).fderiv
    exact congrFun (congrArg DFunLike.coe hh) d
  have hEqR : fixedSensitivity S =ᶠ[𝓝 q]
      fun y => (fderiv ℝ g y ((1,0),0), fderiv ℝ g y ((0,1),0)) := by
    filter_upwards [hO.mem_nhds hq] with y hy
    exact fixedSensitivity_eq_ambient
      ((hS.contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num))
  have hEqL : (fun θ => fderiv ℝ (S θ) q.2 d) =ᶠ[𝓝 q.1]
      (fun θ => fderiv ℝ g (θ,q.2) (0,d)) := by
    have hp : Continuous (fun θ : Param => (θ,q.2)) := continuous_id.prodMk continuous_const
    filter_upwards [hp.continuousAt.tendsto (hO.mem_nhds hq)] with θ hθ
    exact hL (θ,q.2) hθ
  have hp := (hasFDerivAt_id (𝕜 := ℝ) q.1).prodMk (hasFDerivAt_const q.2 q.1)
  have hL' := (hEval (0,d)).comp q.1 hp
  have hR' := (hEval ((1,0),0)).prodMk (hEval ((0,1),0))
  have hSymm := (hS.contDiffAt (hO.mem_nhds hq)).isSymmSndFDerivAt (by norm_num)
  have he : fderiv ℝ (fun θ : Param => fderiv ℝ g (θ,q.2) (0,d)) q.1 = _ :=
    hL'.fderiv
  simp only [fixedSensitivity, hEqL.fderiv_eq, he]
  rw [hEqR.fderiv_eq, hR'.fderiv]
  exact Prod.ext (hSymm ((1,0),0) (0,d)) (hSymm ((0,1),0) (0,d))

/-- The two fixed-coordinate derivatives of the sensitivity row, time then
radius, are evaluated by the ambient mixed Fréchet derivative. -/
def fixedSensitivityTime (S : Param → Param → ℝ) (q : Param × Param) : Param :=
  fderiv ℝ (fixedSensitivity S) q (0,(1,0))

def fixedSensitivityRadius (S : Param → Param → ℝ) (q : Param × Param) : Param :=
  fderiv ℝ (fixedSensitivity S) q (0,(0,1))

/-- Chain rule on the actual moving radius. The time derivative does not
differentiate the candidate's trajectory. -/
theorem incomingSensitivity_hasDerivAt
    {v V : Param → ℝ → ℝ → ℝ} {R : Param → ℝ → ℝ}
    {β : Param} {t : ℝ}
    (hR : HasDerivAt (R β) (-(v β t (R β t) + V β t (R β t))) t)
    (hD : DifferentiableAt ℝ
      (fixedSensitivity (fun θ p => v θ p.1 p.2 + V θ p.1 p.2)) (β,(t,R β t))) :
    let S := fun (θ p : Param) => v θ p.1 p.2 + V θ p.1 p.2
    let q := (β,(t,R β t))
    HasDerivAt (incomingSensitivity v V R β)
      (fixedSensitivityTime S q - S β q.2 • fixedSensitivityRadius S q) t := by
  dsimp only
  let S := fun (θ p : Param) => v θ p.1 p.2 + V θ p.1 p.2
  let q := (β,(t,R β t))
  let D := fderiv ℝ (fixedSensitivity S) q
  have hPath := (hasDerivAt_const t β).prodMk ((hasDerivAt_id' t).prodMk hR)
  have h := hD.hasFDerivAt.comp_hasDerivAt t hPath
  change HasDerivAt (incomingSensitivity v V R β) (D (0,(1,-S β q.2))) t at h
  have he : ((0,(1,-S β q.2)) : Param × Param) =
      (0,(1,0)) - S β q.2 • (0,(0,1)) := by ext <;> simp
  rw [he, map_sub, map_smul] at h
  exact h

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {b : ℝ} {H : Harmonics}

/-- Specialization to a chosen radial ADM representative of each original
diamond and the literal Bondi face from the same representative. -/
theorem selectedBondiSensitivity_zero (P : Prior e χ b H)
    (A : ∀ θ, PilotRadialADM (P.D θ)) (F : ∀ θ, PilotBondiFace (A θ))
    (β : Param)
    (hD : DifferentiableAt ℝ
      (fixedSensitivity (fun θ p => (A θ).lightSpeed p + (A θ).shift p)) (β,(0,b))) :
    let S := fun (θ p : Param) => (A θ).lightSpeed p + (A θ).shift p
    HasDerivAt (incomingSensitivity (fun θ t r => (A θ).lightSpeed (t,r))
      (fun θ t r => (A θ).shift (t,r)) (fun θ => (F θ).radius) β)
      (fixedSensitivityTime S (β,(0,b)) -
        S β (0,b) • fixedSensitivityRadius S (β,(0,b))) 0 := by
  have hR := (F β).deriv_radius 0 ⟨neg_lt_zero.mpr (F β).time_pos, (F β).time_pos⟩
  have hD' : DifferentiableAt ℝ
      (fixedSensitivity (fun θ p => (A θ).lightSpeed p + (A θ).shift p))
      (β,(0,(F β).radius 0)) := by
    simpa only [(F β).initial_radius] using hD
  have h := incomingSensitivity_hasDerivAt
    (v := fun θ t r => (A θ).lightSpeed (t,r))
    (V := fun θ t r => (A θ).shift (t,r))
    (R := fun θ => (F θ).radius) hR hD'
  simpa only [(F β).initial_radius] using h

/-- Strength and shape readings of the Newton potential, for the fixed
completion and the originally selected radius. -/
def rimNewtonValue (a ac c b : ℝ) : Param :=
  (a - b^2/6 + c*b^4/10 - c^2*b^6/42, ac + b^4/10 - c*b^6/21)

/-- Strength and shape readings of the radius derivative of the same
Newton potential. -/
def rimNewtonRadial (c b : ℝ) : Param :=
  (-b/3 + 2*c*b^3/5 - c^2*b^5/7, 2*b^3/5 - 2*c*b^5/7)

/-- The second column already contains one power of the seed strength. -/
def weightShape (s : ℝ) (u : Param) : Param := (u.1, s * u.2)

/-- A differentiated quadratic strength remainder gives exactly the column
orders used by the determinant. Apply this to the initial speed and its
fixed-coordinate time and radius rates, with their respective coefficients. -/
theorem fixedSensitivity_of_strengthExpansion {G : Param → ℝ} {f : ℝ → ℝ} {r : Param → ℝ}
    {β p : Param} {k offset fp : ℝ}
    (hG : ∀ᶠ θ in 𝓝 β, G θ = offset + k * θ.1 * f θ.2 + θ.1^2 * r θ)
    (hf : HasDerivAt f fp β.2) (hr : DifferentiableAt ℝ r β) :
    fixedSensitivity (fun θ _ => G θ) (β,p) =
      weightShape β.1 (k • (f β.2, fp) + β.1 •
        (2 * r β + β.1 * fderiv ℝ r β (1,0), fderiv ℝ r β (0,1))) := by
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := β)
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := β)
  have hf' := hf.comp_hasFDerivAt β hsnd
  have hd := (((hfst.const_mul k).mul hf').const_add offset).add
    ((hfst.pow 2).mul hr.hasFDerivAt)
  have hdf := (hd.congr_of_eventuallyEq hG).fderiv
  unfold fixedSensitivity weightShape
  rw [hdf]
  ext <;> simp <;> ring

private theorem abs_rowDet_le (u v : Param) :
    |rowDet u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  have first (w : Param) : |w.1| ≤ ‖w‖ := by
    rw [← Real.norm_eq_abs, Prod.norm_def]
    exact le_max_left _ _
  have second (w : Param) : |w.2| ≤ ‖w‖ := by
    rw [← Real.norm_eq_abs, Prod.norm_def]
    exact le_max_right _ _
  calc
    _ ≤ |u.1 * v.2| + |u.2 * v.1| := abs_sub _ _
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by
      rw [abs_mul, abs_mul]
      gcongr
      · exact first u
      · exact second v
      · exact second u
      · exact first v
    _ = _ := by ring

private theorem weighted_rowDet_error {s B C : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {u v e₀ e₁ : Param} (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B)
    (he₀ : ‖e₀‖ ≤ C) (he₁ : ‖e₁‖ ≤ C) :
    |rowDet (weightShape s (u + s • e₀)) (weightShape s (v + s • e₁)) -
        s * rowDet u v| ≤ (4 * B * C + 2 * C^2) * s^2 := by
  have hB := (norm_nonneg u).trans hu
  have hC := (norm_nonneg e₀).trans he₀
  have hsplit :
      rowDet (weightShape s (u + s • e₀)) (weightShape s (v + s • e₁)) - s * rowDet u v =
        s^2 * (rowDet u e₁ + rowDet e₀ v + s * rowDet e₀ e₁) := by
    simp only [rowDet, weightShape, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have h₀ : |rowDet u e₁| ≤ 2 * B * C :=
    (abs_rowDet_le u e₁).trans (by gcongr)
  have h₁ : |rowDet e₀ v| ≤ 2 * C * B :=
    (abs_rowDet_le e₀ v).trans (by gcongr)
  have h₂ : |rowDet e₀ e₁| ≤ 2 * C^2 :=
    (abs_rowDet_le e₀ e₁).trans (by
      calc
        2 * ‖e₀‖ * ‖e₁‖ ≤ 2 * C * C := by gcongr
        _ = _ := by ring)
  have h₃ : |s * rowDet e₀ e₁| ≤ 2 * C^2 := by
    rw [abs_mul, abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans h₂
  rw [hsplit, abs_mul, abs_of_nonneg (sq_nonneg s)]
  rw [mul_comm (s^2)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg s)
  exact (abs_add_le _ _).trans <|
    (add_le_add_left (abs_add_le _ _) _).trans <|
    (add_le_add (add_le_add h₀ h₁) h₃).trans (by ring_nf; exact le_rfl)

/-- Uniform remainder in the max norm after extracting the strength
factor from the shape column. This supplies the signed determinant
consumer with an explicit constant on the original strength interval. -/
theorem selectedRimDet_remainder {s a ac c b S₀ E M : ℝ}
    {D₀ T₀ R₀ e₀ et er : Param}
    (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hA : ‖rimNewtonValue a ac c b‖ ≤ M) (hAr : ‖rimNewtonRadial c b‖ ≤ M)
    (hSpeed : |S₀ - 1| ≤ E * s)
    (he₀ : ‖e₀‖ ≤ E) (het : ‖et‖ ≤ E) (her : ‖er‖ ≤ E)
    (hD₀ : D₀ = weightShape s ((-10 : ℝ) • rimNewtonValue a ac c b + s • e₀))
    (hT₀ : T₀ = weightShape s ((6 : ℝ) • rimNewtonRadial c b + s • et))
    (hR₀ : R₀ = weightShape s ((-10 : ℝ) • rimNewtonRadial c b + s • er)) :
    let C := E + (1 + E) * E + 10 * E * M
    |rowDet D₀ (T₀ - S₀ • R₀) - (-160 * s * rimNewtonCoreDet a ac c b)| ≤
      (4 * (16 * M) * C + 2 * C^2) * s^2 := by
  dsimp only
  let U := rimNewtonValue a ac c b
  let W := rimNewtonRadial c b
  let C := E + (1 + E) * E + 10 * E * M
  let k := if s = 0 then 0 else (S₀ - 1) / s
  have hk : |k| ≤ E := by
    by_cases hz : s = 0
    · simpa [k, hz] using hE
    · dsimp only [k]
      rw [ite_eq_right hz, abs_div, abs_of_nonneg hs,
        div_le_iff₀ (lt_of_le_of_ne hs (Ne.symm hz))]
      exact hSpeed
  have hS : S₀ = 1 + s * k := by
    by_cases hz : s = 0
    · have h : S₀ - 1 = 0 := by simpa [hz] using hSpeed
      simpa only [hz, zero_mul, add_zero] using sub_eq_zero.mp h
    · dsimp only [k]
      rw [ite_eq_right hz, mul_div_cancel₀ _ hz]
      ring
  have hSabs : |S₀| ≤ 1 + E := by
    rw [hS]
    apply (abs_add_le _ _).trans
    rw [abs_one, abs_mul, abs_of_nonneg hs]
    exact add_le_add_right ((mul_le_of_le_one_left (abs_nonneg k) hs1).trans hk) 1
  let e₁ := et - S₀ • er + (10 * k) • W
  have he₁ : ‖e₁‖ ≤ C := by
    have hs₀ : ‖S₀ • er‖ ≤ (1 + E) * E := by
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
    have hs₁ : ‖(10*k) • W‖ ≤ 10 * E * M := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 10)]
      gcongr
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add het hs₀)) hs₁)
  have he₀C : ‖e₀‖ ≤ C := he₀.trans (by dsimp [C]; nlinarith)
  have hu : ‖(-10 : ℝ) • U‖ ≤ 16 * M := by
    rw [norm_smul]
    norm_num
    linarith
  have hv : ‖(16 : ℝ) • W‖ ≤ 16 * M := by
    rw [norm_smul]
    norm_num
    gcongr
  have hrow : T₀ - S₀ • R₀ = weightShape s ((16 : ℝ) • W + s • e₁) := by
    rw [hT₀, hR₀]
    ext <;>
      simp only [weightShape, e₁, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hS] <;> ring
  have hdet : s * rowDet ((-10 : ℝ) • U) ((16 : ℝ) • W) =
      -160 * s * rimNewtonCoreDet a ac c b := by
    simp only [U, W, rowDet, rimNewtonValue, rimNewtonRadial, rimNewtonCoreDet,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hD₀, hrow, ← hdet]
  exact weighted_rowDet_error hs hs1 hu hv he₀C he₁

/-- The signed chronological derivative along a specified face in the
coordinates of the original ambient candidate speed. -/
def incomingSensitivityTime (S : Param → Param → ℝ) (R : Param → ℝ → ℝ)
    (β : Param) (t : ℝ) : Param :=
  let q := (β,(t,R β t))
  fixedSensitivityTime S q - S β q.2 • fixedSensitivityRadius S q

/-- The fixed prior's strength endpoints follow in the canonical max norm. -/
theorem priorStrengthBounds (P : Prior e χ b H) {β : Param} (hβ : β ∈ P.box) :
    0 < P.center.1 - P.radius ∧
      P.center.1 - P.radius ≤ β.1 ∧ β.1 ≤ P.center.1 + P.radius := by
  have hb : ‖β - P.center‖ ≤ P.radius := by
    simpa only [Prior.box, Metric.mem_closedBall, dist_eq_norm] using hβ
  rw [Prod.norm_def, Prod.fst_sub, Real.norm_eq_abs, max_le_iff, abs_le] at hb
  exact ⟨sub_pos.mpr P.positive.2.1, by linarith [hb.1.1], by linarith [hb.1.2]⟩

/-- On the selected diamonds the fixed-coordinate inputs propagate through
the literal moving face to a strict signed initial margin on the full prior. -/
theorem selectedBondiRimJet (P : Prior e χ b H)
    (A : ∀ θ, PilotRadialADM (P.D θ)) (F : ∀ θ, PilotBondiFace (A θ))
    (a ac : ℝ → ℝ) {σ g E M : ℝ}
    (hσ : |σ| = 1) (hg : 0 < g) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hUpper : P.center.1 + P.radius ≤ 1)
    (hSmall :
      let C := E + (1 + E) * E + 10 * E * M
      (4 * (16 * M) * C + 2 * C^2) * (P.center.1 + P.radius) ≤ 80 * g)
    (hNewton : ∀ β ∈ P.box,
      let G := rimNewtonCoreDet (a β.2) (ac β.2) β.2 b
      σ * G = -|G| ∧ g ≤ |G| ∧
      ‖rimNewtonValue (a β.2) (ac β.2) β.2 b‖ ≤ M ∧ ‖rimNewtonRadial β.2 b‖ ≤ M)
    (hJet : ∀ β ∈ P.box,
      let S := fun (θ p : Param) => (A θ).lightSpeed p + (A θ).shift p
      let q := (β,(0,b))
      let U := rimNewtonValue (a β.2) (ac β.2) β.2 b
      let W := rimNewtonRadial β.2 b
      DifferentiableAt ℝ (fixedSensitivity S) q ∧ |S β q.2 - 1| ≤ E * β.1 ∧
      ∃ e₀ et er : Param, ‖e₀‖ ≤ E ∧ ‖et‖ ≤ E ∧ ‖er‖ ≤ E ∧
        fixedSensitivity S q = weightShape β.1 ((-10 : ℝ) • U + β.1 • e₀) ∧
        fixedSensitivityTime S q = weightShape β.1 ((6 : ℝ) • W + β.1 • et) ∧
        fixedSensitivityRadius S q = weightShape β.1 ((-10 : ℝ) • W + β.1 • er)) :
    ∀ β ∈ P.box,
      let v := fun (θ : Param) t r => (A θ).lightSpeed (t,r)
      let V := fun (θ : Param) t r => (A θ).shift (t,r)
      let S := fun (θ p : Param) => v θ p.1 p.2 + V θ p.1 p.2
      let R := fun θ => (F θ).radius
      let D := incomingSensitivity v V R
      let D' := incomingSensitivityTime S R
      HasDerivAt (D β) (D' β 0) 0 ∧
        80 * (P.center.1 - P.radius) * g ≤ σ * rowDet (D β 0) (D' β 0) := by
  intro β hβ
  dsimp only
  obtain ⟨hDiff, hSpeed, e₀, et, er, he₀, het, her, hD, hT, hR⟩ := hJet β hβ
  obtain ⟨hsign, hG, hU, hW⟩ := hNewton β hβ
  obtain ⟨hmin, hlo, hhi⟩ := priorStrengthBounds P hβ
  have hs : 0 ≤ β.1 := (hmin.trans_le hlo).le
  let C := E + (1 + E) * E + 10 * E * M
  let K := 4 * (16 * M) * C + 2 * C^2
  have hK : 0 ≤ K := by dsimp [K, C]; positivity
  have hdet := selectedRimDet_remainder hs (hhi.trans hUpper) hM hE hU hW
    hSpeed he₀ het her hD hT hR
  have hmargin := rim_speed_jet_margin hσ hsign hdet
  change _ - K * β.1^2 ≤ _ at hmargin
  have hsmall : K * β.1 ≤ 80 * g :=
    (mul_le_mul_of_nonneg_left hhi hK).trans hSmall
  have hquadratic : K * β.1^2 ≤ 80 * g * β.1 := by
    rw [show K * β.1^2 = (K * β.1) * β.1 by ring]
    exact mul_le_mul_of_nonneg_right hsmall hs
  have hleading : 160 * β.1 * g ≤
      160 * β.1 * |rimNewtonCoreDet (a β.2) (ac β.2) β.2 b| := by gcongr
  have hlower : 80 * (P.center.1 - P.radius) * g ≤ 80 * β.1 * g := by gcongr
  constructor
  · simpa only [incomingSensitivityTime, (F β).initial_radius] using
      selectedBondiSensitivity_zero P A F β hDiff
  · let S := fun (θ p : Param) => (A θ).lightSpeed p + (A θ).shift p
    have hfinal : 80 * (P.center.1 - P.radius) * g ≤
        σ * rowDet (fixedSensitivity S (β,(0,b)))
          (fixedSensitivityTime S (β,(0,b)) -
            S β (0,b) • fixedSensitivityRadius S (β,(0,b))) := by
      linarith only [hmargin, hquadratic, hleading, hlower]
    simpa only [S, incomingSensitivity, incomingSensitivityTime, fixedSensitivity,
      (F β).initial_radius] using hfinal

/-- Joint regularity on the original reached face and a strict initial
orientation supply a common interval for the chronological rank theorem. -/
theorem selectedBondiSensitivity_early_on_compact
    {z : Param → Label} {D : ∀ θ, QG.Canonical.Null.Diamond e b (z θ)}
    {K : Set Param} (hK : IsCompact K)
    (A : ∀ θ, PilotRadialADM (D θ)) (F : ∀ θ, PilotBondiFace (A θ))
    {O : Set (Param × Param)} (hO : IsOpen O) {T σ γ : ℝ} (hT : 0 < T)
    (hS : ContDiffOn ℝ 2
      (fun q : Param × Param => (A q.1).lightSpeed q.2 + (A q.1).shift q.2) O)
    (hFace : ∀ β ∈ K, T ≤ (F β).time)
    (hR : ContinuousOn (fun y : Param × ℝ => (F y.1).radius y.2)
      (K ×ˢ Metric.ball 0 T))
    (hImage : MapsTo (fun y : Param × ℝ => (y.1,(y.2,(F y.1).radius y.2)))
      (K ×ˢ Metric.ball 0 T) O)
    (hJet : ∀ β ∈ K,
      let S := fun (θ p : Param) => (A θ).lightSpeed p + (A θ).shift p
      let q := (β,(0,b))
      γ < σ * rowDet (fixedSensitivity S q)
        (fixedSensitivityTime S q - S β q.2 • fixedSensitivityRadius S q)) :
    let v := fun (θ : Param) t r => (A θ).lightSpeed (t,r)
    let V := fun (θ : Param) t r => (A θ).shift (t,r)
    let S := fun (θ p : Param) => v θ p.1 p.2 + V θ p.1 p.2
    let R := fun θ => (F θ).radius
    let row := incomingSensitivity v V R
    let D' := incomingSensitivityTime S R
    ∃ τ > 0, τ ≤ T ∧ ∀ β ∈ K,
      (∀ t ∈ Icc 0 τ, HasDerivAt (row β) (D' β t) t) ∧
      ContinuousOn (D' β) (Icc 0 τ) ∧
      ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, γ ≤ σ * rowDet (row β s) (D' β t) := by
  dsimp only
  let v (θ : Param) (t r : ℝ) := (A θ).lightSpeed (t,r)
  let V (θ : Param) (t r : ℝ) := (A θ).shift (t,r)
  let S (θ p : Param) := v θ p.1 p.2 + V θ p.1 p.2
  let R (θ : Param) := (F θ).radius
  let row := incomingSensitivity v V R
  let D' := incomingSensitivityTime S R
  let path (y : Param × ℝ) := (y.1,(y.2,R y.1 y.2))
  let U := K ×ˢ Metric.ball (0 : ℝ) T
  have hPath : ContinuousOn path U :=
    continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk hR)
  have hf := fixedSensitivity_contDiffOn (S := S) hO hS
  have hm : ContinuousOn (fderiv ℝ (fixedSensitivity S)) O :=
    (hf.fderiv_of_isOpen hO (m := 0) (by norm_num)).continuousOn
  have hFixedTime : ContinuousOn (fixedSensitivityTime S) O :=
    hm.clm_apply continuousOn_const
  have hFixedRadius : ContinuousOn (fixedSensitivityRadius S) O :=
    hm.clm_apply continuousOn_const
  have hDc : ContinuousOn (fun y : Param × ℝ => row y.1 y.2) U :=
    hf.continuousOn.comp hPath hImage
  have hD'c : ContinuousOn (fun y : Param × ℝ => D' y.1 y.2) U :=
    (hFixedTime.comp hPath hImage).sub
      ((hS.continuousOn.comp hPath hImage).smul (hFixedRadius.comp hPath hImage))
  let J := K ×ˢ Metric.ball (0 : Param) T
  let atS (y : Param × Param) := (y.1,y.2.1)
  let atT (y : Param × Param) := (y.1,y.2.2)
  have hsMap : MapsTo atS J U := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    have hh := hy.2
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hh
    exact hh.1
  have htMap : MapsTo atT J U := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    have hh := hy.2
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hh
    exact hh.2
  have hs := hDc.comp (show ContinuousOn atS J from
    (continuous_fst.prodMk continuous_snd.fst).continuousOn) hsMap
  have ht := hD'c.comp (show ContinuousOn atT J from
    (continuous_fst.prodMk continuous_snd.snd).continuousOn) htMap
  have hOrient : ContinuousOn
      (fun y : Param × Param => σ * rowDet (row y.1 y.2.1) (D' y.1 y.2.2)) J :=
    continuousOn_const.mul ((hs.fst.mul ht.snd).sub (hs.snd.mul ht.fst))
  have hAtZero : ∀ β ∈ K, γ < σ * rowDet (row β 0) (D' β 0) := by
    intro β hβ
    simpa only [row, D', S, R, incomingSensitivity, incomingSensitivityTime, fixedSensitivity,
      (F β).initial_radius] using hJet β hβ
  obtain ⟨τ,hτ,hτT,hAll⟩ := early_uniform_orientation
    hK hT hOrient hAtZero
  have hτ2 : τ/2 ≤ τ := (half_lt_self hτ).le
  have htBall (t : ℝ) (ht : t ∈ Icc 0 (τ/2)) : t ∈ Metric.ball 0 T := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact (ht.2.trans_lt (half_lt_self hτ)).trans_le hτT
  refine ⟨τ/2, half_pos hτ, hτ2.trans hτT, fun β hβ => ⟨?_,?_,?_⟩⟩
  · intro t ht
    have hq := hImage (show (β,t) ∈ U from ⟨hβ, htBall t ht⟩)
    have ht' : t ∈ Ioo (-(F β).time) (F β).time := by
      refine ⟨(neg_lt_zero.mpr (F β).time_pos).trans_le ht.1,?_⟩
      have hb := htBall t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at hb
      exact hb.trans_le (hFace β hβ)
    have hd := (F β).deriv_radius t ht'
    exact incomingSensitivity_hasDerivAt (v := v) (V := V) (R := R) hd
      ((hf.contDiffAt (hO.mem_nhds hq)).differentiableAt_one)
  · exact hD'c.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hβ, htBall t ht⟩)
  · exact fun s hs t ht => hAll β hβ s ⟨hs.1,hs.2.trans hτ2⟩ t ⟨ht.1,ht.2.trans hτ2⟩

/-- Joint regularity on the original reached face and a strict initial
orientation supply a common interval for the chronological rank theorem. -/
theorem selectedBondiSensitivity_early (P : Prior e χ b H)
    (A : ∀ θ, PilotRadialADM (P.D θ)) (F : ∀ θ, PilotBondiFace (A θ))
    {O : Set (Param × Param)} (hO : IsOpen O) {T σ γ : ℝ} (hT : 0 < T)
    (hS : ContDiffOn ℝ 2
      (fun q : Param × Param => (A q.1).lightSpeed q.2 + (A q.1).shift q.2) O)
    (hFace : ∀ β ∈ P.box, T ≤ (F β).time)
    (hR : ContinuousOn (fun y : Param × ℝ => (F y.1).radius y.2)
      (P.box ×ˢ Metric.ball 0 T))
    (hImage : MapsTo (fun y : Param × ℝ => (y.1,(y.2,(F y.1).radius y.2)))
      (P.box ×ˢ Metric.ball 0 T) O)
    (hJet : ∀ β ∈ P.box,
      let S := fun (θ p : Param) => (A θ).lightSpeed p + (A θ).shift p
      let q := (β,(0,b))
      γ < σ * rowDet (fixedSensitivity S q)
        (fixedSensitivityTime S q - S β q.2 • fixedSensitivityRadius S q)) :
    let v := fun (θ : Param) t r => (A θ).lightSpeed (t,r)
    let V := fun (θ : Param) t r => (A θ).shift (t,r)
    let S := fun (θ p : Param) => v θ p.1 p.2 + V θ p.1 p.2
    let R := fun θ => (F θ).radius
    let D := incomingSensitivity v V R
    let D' := incomingSensitivityTime S R
    ∃ τ > 0, τ ≤ T ∧ ∀ β ∈ P.box,
      (∀ t ∈ Icc 0 τ, HasDerivAt (D β) (D' β t) t) ∧
      ContinuousOn (D' β) (Icc 0 τ) ∧
      ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, γ ≤ σ * rowDet (D β s) (D' β t) := by
  exact selectedBondiSensitivity_early_on_compact (isCompact_closedBall _ _) A F hO hT hS
    hFace hR hImage hJet

/-- The differentiated trace-free radial equation fixes the leading shift
once its normalized coefficient has the unit-end limit on the entire slice. -/
theorem initialShiftCoefficient_of_radialStrain {W Ar Wr Arr : ℝ → ℝ}
    (hW : ∀ r > 0, HasDerivAt W (Wr r) r)
    (hAr : ∀ r > 0, HasDerivAt Ar (Arr r) r)
    (hStrain : ∀ r > 0, Wr r - W r / r = 6 * (Arr r - Ar r / r))
    (hEnd : Tendsto (fun r => (W r - 6 * Ar r) / r) atTop (𝓝 0)) :
    ∀ r > 0, W r = 6 * Ar r := by
  let w (r : ℝ) := (W r - 6 * Ar r) / r
  have hd (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : HasDerivAt w 0 r := by
    have hd := ((hW r hr).sub ((hAr r hr).const_mul 6)).div
      (hasDerivAt_id' r) (ne_of_gt hr)
    refine hd.congr_deriv ?_
    change ((Wr r - 6 * Arr r) * r - (W r - 6 * Ar r) * 1) / r^2 = 0
    apply div_eq_zero_iff.mpr
    left
    have he := hStrain r hr
    have hrne : r ≠ 0 := ne_of_gt (show 0 < r from hr)
    field_simp [hrne] at he
    linarith only [he]
  obtain ⟨k,hk⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi (0 : ℝ)).isPreconnected
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv)
  have hConst : w =ᶠ[atTop] fun _ => k :=
    (eventually_gt_atTop 0).mono hk
  have hzero : k = 0 := tendsto_nhds_unique
    (tendsto_const_nhds (x := k)) (hEnd.congr' hConst)
  intro r hr
  have hq : w r = 0 := (hk r hr).trans hzero
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hq).resolve_right (ne_of_gt hr))

end QG.Scalar.Laboratory.PilotGrazingSelectedRimJet
