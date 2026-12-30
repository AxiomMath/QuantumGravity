import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingADM
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingMargin
import QG.Scalar.Fields.Reconstruction.CausalCone
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The canonical Bondi upper face in ADM time in a positive isotropic radial chart. -/

noncomputable section
open Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel QG.Canonical

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The assembled radial spacetime metric in a fixed unit direction. -/
def pilotRadialADM (ψ lapse shift : ℝ) (n : Space3) : Tensor :=
  assemble (ψ ^ 4 • (1 : Mat3)) lapse (fun j => shift * n j)

/-- Signed radial ADM coefficients of the actual diamond metric, locally at its rim. -/
structure PilotRadialADM {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b : ℝ} {z : Label} (G : Canonical.Null.Diamond e b z) where
  region : Set (ℝ × ℝ)
  open_region : IsOpen region
  rim_mem : (0,b) ∈ region
  ψ : ℝ × ℝ → ℝ
  lapse : ℝ × ℝ → ℝ
  shift : ℝ × ℝ → ℝ
  ψ_pos : ∀ a ∈ region, 0 < ψ a
  lapse_pos : ∀ a ∈ region, 0 < lapse a
  ψ_smooth : ContDiffOn ℝ 2 ψ region
  lapse_smooth : ContDiffOn ℝ 2 lapse region
  shift_smooth : ContDiffOn ℝ 2 shift region
  metric : ∀ (t : ℝ) (y : Space3), (t,‖y‖) ∈ region → 0 < ‖y‖ →
    G.g (t,y) = pilotRadialADM (ψ (t,‖y‖)) (lapse (t,‖y‖)) (shift (t,‖y‖))
      (grazingUnitRadius y)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {b : ℝ} {z : Label}
variable {G : Canonical.Null.Diamond e b z}

/-- The positive normal cone speed in the Cartesian spatial coordinates. -/
def PilotRadialADM.lightSpeed (A : PilotRadialADM G) (p : ℝ × ℝ) : ℝ :=
  A.lapse p / (A.ψ p)^2

/-- The ADM-time component of the original Bondi face chart. -/
def pilotBondiTime (G : Canonical.Null.Diamond e b z) (s : ℝ) : ℝ := (G.q (0,s)).1

/-- The isotropic radius component of the original Bondi face chart. -/
def pilotBondiRadius (G : Canonical.Null.Diamond e b z) (s : ℝ) : ℝ := (G.q (0,s)).2

private theorem bondi_components_smooth {s : ℝ} (hs : (0,s) ∈ G.patch) (m : ℕ) :
    ContDiffAt ℝ m (pilotBondiTime G) s ∧ ContDiffAt ℝ m (pilotBondiRadius G) s := by
  have h := ((G.chart.2.2.1 m).1.contDiffAt (G.chart.1.mem_nhds hs)).comp s
    (show ContDiffAt ℝ m (fun s : ℝ => ((0 : ℝ),s)) s by fun_prop)
  exact ⟨h.fst,h.snd⟩

private theorem bondi_polarFrame_radial {s : ℝ} (hs : (0,s) ∈ G.patch) (n : Space3) :
    ScalarModel.Null.polarFrame G.q (0,s) n (0,1) 0 =
      (deriv (pilotBondiTime G) s, deriv (pilotBondiRadius G) s • n) := by
  have hq := (G.chart.2.2.1 1).1.contDiffAt (G.chart.1.mem_nhds hs)
  have hmap : DifferentiableAt ℝ (fun a => ScalarModel.Null.radialMap G.q a n) (0,s) := by
    apply ContDiffAt.differentiableAt (n := 1) _ one_ne_zero
    exact hq.fst.prodMk (hq.snd.smul contDiffAt_const)
  have hLine : HasDerivAt (fun t : ℝ => ((0 : ℝ),t)) (0,1) s :=
    (hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s)
  have h := hmap.hasFDerivAt.comp_hasDerivAt s hLine
  obtain ⟨hT,hR⟩ := bondi_components_smooth hs 1
  have h' := (hT.differentiableAt one_ne_zero).hasDerivAt.prodMk
    (((hR.differentiableAt one_ne_zero).hasDerivAt).smul_const n)
  have hEq := h.unique h'
  unfold ScalarModel.Null.polarFrame
  rw [hEq]
  simp

private theorem radialADM_pair (ψ N V : ℝ) {n : Space3} (hn : ‖n‖ = 1) (τ ρ : ℝ) :
    metricPair (pilotRadialADM ψ N V n) (τ,ρ • n) (τ,ρ • n) =
      -(N^2) * τ^2 + ψ^4 * (ρ + V * τ)^2 := by
  have hh : (ψ ^ 4 • (1 : Mat3)).IsSymm := by
    ext i j
    simp [Matrix.one_apply, eq_comm]
  rw [pilotRadialADM, QG.Scalar.Fields.adm_metricPair _ _ _ hh]
  have hVec : (fun j : Axis => (ρ • n) j) + τ • (fun j => V * n j) =
      (ρ + V * τ) • (fun j => n j) := by
    funext j
    simp [PiLp.smul_apply, add_mul, mul_comm V τ, mul_assoc]
  rw [hVec]
  have hs : (fun j : Axis => n j) ⬝ᵥ (fun j : Axis => n j) = 1 := by
    rw [dotProduct, ← grazingInner_coords, real_inner_self_eq_norm_sq, hn, one_pow]
  simp only [QG.Scalar.Fields.admSpatialPair, Matrix.mulVec_smul, Matrix.one_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, hs]
  ring

private theorem norm_radial {n : Space3} (hn : ‖n‖ = 1) {r : ℝ} (hr : 0 < r) :
    ‖r • n‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hn, mul_one]

private theorem unit_radial {n : Space3} (hn : ‖n‖ = 1) {r : ℝ} (hr : 0 < r) :
    grazingUnitRadius (r • n) = n := by
  rw [grazingUnitRadius, norm_radial hn hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private theorem bondi_null_square (A : PilotRadialADM G) {s : ℝ}
    (hs : (0,s) ∈ G.patch) (hA : (pilotBondiTime G s,pilotBondiRadius G s) ∈ A.region)
    (hR : 0 < pilotBondiRadius G s) :
    (deriv (pilotBondiRadius G) s + A.shift (pilotBondiTime G s,pilotBondiRadius G s) *
      deriv (pilotBondiTime G) s)^2 =
      (A.lightSpeed (pilotBondiTime G s,pilotBondiRadius G s) * deriv (pilotBondiTime G) s)^2 ∧
    deriv (pilotBondiTime G) s ≠ 0 := by
  let n := axis (0 : Axis)
  have hn : ‖n‖ = 1 := by simp [n,axis]
  let p := (pilotBondiTime G s,pilotBondiRadius G s)
  let X := ScalarModel.Null.polarFrame G.q (0,s) n
  have h := (G.chart.2.2.2 (0,s) hs).2.2.2.2 n hn
  have hNull : metricPair (G.g (p.1,p.2 • n)) (X (0,1) 0) (X (0,1) 0) = 0 := by
    simpa [Canonical.Null.Diamond.g, p, pilotBondiTime, pilotBondiRadius, ScalarModel.Null.radialMap, X] using
      h.2 (0,1) (0,1) 0 0
  have hCross : metricPair (G.g (p.1,p.2 • n)) (X (0,1) 0) (X (1,0) 0) = -G.k (0,s) := by
    simpa [Canonical.Null.Diamond.g, p, pilotBondiTime, pilotBondiRadius, ScalarModel.Null.radialMap, X] using
      h.2 (0,1) (1,0) 0 0
  have hX := bondi_polarFrame_radial hs n
  have hM := A.metric p.1 (p.2 • n)
    (by rwa [norm_radial hn hR]) (by rwa [norm_radial hn hR])
  rw [norm_radial hn hR, unit_radial hn hR] at hM
  change X (0,1) 0 = _ at hX
  rw [hX,hM,radialADM_pair _ _ _ hn] at hNull
  have hψ := A.ψ_pos p hA
  have hSquare : (deriv (pilotBondiRadius G) s + A.shift p * deriv (pilotBondiTime G) s)^2 =
      (A.lightSpeed p * deriv (pilotBondiTime G) s)^2 := by
    unfold PilotRadialADM.lightSpeed
    field_simp
    nlinarith only [hNull]
  refine ⟨hSquare, ?_⟩
  intro ht
  have hr : deriv (pilotBondiRadius G) s = 0 := by
    rw [ht, mul_zero, add_zero, mul_zero, zero_pow (by decide : 2 ≠ 0)] at hSquare
    exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hSquare
  rw [hX, ht, hr] at hCross
  have hk := (G.chart.2.2.2 _ hs).1
  simp [metricPair, at4, Fin.sum_univ_succ] at hCross
  linarith


private theorem bondi_rim_patch (G : Canonical.Null.Diamond e b z) : (0,G.rim) ∈ G.patch :=
  G.chart.2.1 ⟨G.regular.2.2.2.2.2.1,le_rfl⟩

private theorem bondi_rim_coordinates (G : Canonical.Null.Diamond e b z) :
    (pilotBondiTime G G.rim,pilotBondiRadius G G.rim) = (0,b) := by
  exact G.ends.2.2.2

/-- The null pullback rules out a degenerate ADM time derivative at the rim.
The canonical upper cone also specifies the time orientation. -/
theorem pilotBondiTime_deriv_ne_zero (A : PilotRadialADM G) :
    deriv (pilotBondiTime G) G.rim ≠ 0 := by
  have h := bondi_rim_coordinates G
  exact (bondi_null_square A (bondi_rim_patch G) (h.symm ▸ A.rim_mem)
    (by rw [show pilotBondiRadius G G.rim = b from congrArg Prod.snd h]; exact G.regular.2.2.2.2.1)).2

/-- A signed ADM-time graph of the literal Bondi chart on an open interval at the rim.
The physical positive dates lie on its original one-sided face. -/
structure PilotBondiFace (A : PilotRadialADM G) where
  time : ℝ
  time_pos : 0 < time
  parameter : ℝ → ℝ
  radius : ℝ → ℝ
  initial_parameter : parameter 0 = G.rim
  initial_radius : radius 0 = b
  graph : ∀ t ∈ Ioo (-time) time, G.q (0,parameter t) = (t,radius t)
  original_face : ∀ t ∈ Ico 0 time, parameter t ∈ Ioc 0 G.rim
  inside : ∀ t ∈ Ioo (-time) time, (t,radius t) ∈ A.region
  deriv_radius : ∀ t ∈ Ioo (-time) time,
    HasDerivAt radius (-(A.lightSpeed (t,radius t) + A.shift (t,radius t))) t

/-- Every sphere on the physical side of the graph lies on the same
future-tip causal boundary certified by the canonical diamond. -/
theorem PilotBondiFace.futureBoundary {A : PilotRadialADM G} (F : PilotBondiFace A)
    {t : ℝ} (ht : t ∈ Ico 0 F.time) {n : Space3} (hn : ‖n‖ = 1) :
    Canonical.Null.nullBoundary G.g G.slab (t,F.radius t • n) (G.future,0) := by
  have ht' : t ∈ Ioo (-F.time) F.time :=
    ⟨(neg_lt_zero.mpr F.time_pos).trans_le ht.1,ht.2⟩
  have h := G.upper.face (F.parameter t) (F.original_face t ht) n hn
  simpa only [Canonical.Null.Diamond.g, ScalarModel.Null.radialMap, F.graph t ht'] using h

/-- The canonical time orientation selects the original one-sided face.
The signed radial tangent selects the inward null branch. -/
theorem exists_pilotBondiFace (A : PilotRadialADM G)
    (hin : 0 < deriv (pilotBondiRadius G) G.rim + A.shift (0,b) *
      deriv (pilotBondiTime G) G.rim) : Nonempty (PilotBondiFace A) := by
  let f := pilotBondiTime G
  let r := pilotBondiRadius G
  let p (s : ℝ) := (f s,r s)
  let j (s : ℝ) := deriv r s + A.shift (p s) * deriv f s
  have hrim := bondi_rim_patch G
  have ht : deriv f G.rim < 0 := (G.upper.oriented (0,G.rim) hrim).2.2
  have hp₀ : p G.rim = (0,b) := bondi_rim_coordinates G
  have hf₀ : f G.rim = 0 := congrArg Prod.fst hp₀
  have hr₀ : r G.rim = b := congrArg Prod.snd hp₀
  have hJ : 0 < j G.rim := by simpa only [j,hp₀] using hin
  obtain ⟨hf,hr⟩ := bondi_components_smooth hrim 2
  have hfc : ContinuousAt f G.rim := hf.continuousAt
  have hrc : ContinuousAt r G.rim := hr.continuousAt
  have hpc : ContinuousAt p G.rim := hfc.prodMk hrc
  have hderF : ContinuousAt (deriv f) G.rim :=
    (hf.derivWithin (m := 1) (by norm_num)).continuousAt
  have hderR : ContinuousAt (deriv r) G.rim :=
    (hr.derivWithin (m := 1) (by norm_num)).continuousAt
  have hV : ContinuousAt A.shift (p G.rim) :=
    (A.shift_smooth.continuousOn.continuousAt
      (A.open_region.mem_nhds (hp₀.symm ▸ A.rim_mem)))
  have hjc : ContinuousAt j G.rim :=
    hderR.add ((hV.comp hpc).mul hderF)
  have hPatch : ∀ᶠ s in 𝓝 G.rim, (0,s) ∈ G.patch :=
    (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds (G.chart.1.mem_nhds hrim)
  have hRegion : ∀ᶠ s in 𝓝 G.rim, p s ∈ A.region :=
    hpc.preimage_mem_nhds (A.open_region.mem_nhds (hp₀.symm ▸ A.rim_mem))
  have hRpos : ∀ᶠ s in 𝓝 G.rim, 0 < r s :=
    hrc.preimage_mem_nhds (Ioi_mem_nhds (hr₀.symm ▸ G.regular.2.2.2.2.1))
  have hSpos : ∀ᶠ s in 𝓝 G.rim, 0 < s := Ioi_mem_nhds G.regular.2.2.2.2.2.1
  have hFneg : ∀ᶠ s in 𝓝 G.rim, deriv f s < 0 := hderF.preimage_mem_nhds (Iio_mem_nhds ht)
  have hJpos : ∀ᶠ s in 𝓝 G.rim, 0 < j s := hjc.preimage_mem_nhds (Ioi_mem_nhds hJ)
  have hNear : ∀ᶠ s in 𝓝 G.rim,
      (0,s) ∈ G.patch ∧ p s ∈ A.region ∧ 0 < r s ∧ 0 < s ∧ deriv f s < 0 ∧ 0 < j s := by
    filter_upwards [hPatch,hRegion,hRpos,hSpos,hFneg,hJpos] with s h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  obtain ⟨δ,hδ,hNear⟩ := Metric.eventually_nhds_iff.mp hNear
  have hLocal (s : ℝ) (hs : s ∈ ball G.rim δ) :
      (0,s) ∈ G.patch ∧ p s ∈ A.region ∧ 0 < r s ∧ 0 < s ∧ deriv f s < 0 ∧ 0 < j s :=
    hNear (Metric.mem_ball.mp hs)
  have hAntitone : StrictAntiOn f (ball G.rim δ) := by
    apply strictAntiOn_of_deriv_neg (convex_ball _ _)
    · exact fun s hs => ((bondi_components_smooth (hLocal s hs).1 1).1.continuousAt).continuousWithinAt
    · intro s hs
      exact (hLocal s (interior_subset hs)).2.2.2.2.1
  have hF := (hf.hasStrictDerivAt (by norm_num)).hasStrictFDerivAt_equiv ht.ne
  let H := hF.toOpenPartialHomeomorph f
  let σ := H.symm
  have hTarget₀ : (0 : ℝ) ∈ H.target := hf₀ ▸ hF.image_mem_toOpenPartialHomeomorph_target
  have hσ₀ : σ 0 = G.rim := hf₀ ▸ hF.localInverse_apply_image
  have hNear' : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ H.target ∧ σ t ∈ ball G.rim δ := by
    filter_upwards [H.open_target.mem_nhds hTarget₀, (H.continuousAt_symm hTarget₀).preimage_mem_nhds
      (show ball G.rim δ ∈ 𝓝 (σ 0) by rw [hσ₀]; exact ball_mem_nhds _ hδ)] with t h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨T,hT,hNear'⟩ := Metric.eventually_nhds_iff.mp hNear'
  have hOn (t : ℝ) (ht' : t ∈ Ioo (-T) T) : t ∈ H.target ∧ σ t ∈ ball G.rim δ := by
    apply hNear'
    rwa [Real.dist_eq, sub_zero, abs_lt]
  let R := r ∘ σ
  have hExact (t : ℝ) (ht' : t ∈ Ioo (-T) T) : f (σ t) = t := H.right_inv (hOn t ht').1
  refine ⟨⟨T,hT,σ,R,hσ₀,?_,?_,?_,?_,?_⟩⟩
  · change r (σ 0) = b
    rw [hσ₀,hr₀]
  · intro t ht'
    exact Prod.ext (hExact t ht') rfl
  · intro t ht'
    have ht'' : t ∈ Ioo (-T) T := ⟨(neg_lt_zero.mpr hT).trans_le ht'.1,ht'.2⟩
    have hσ := (hOn t ht'').2
    refine ⟨(hLocal _ hσ).2.2.2.1,?_⟩
    by_contra! hlarge
    have h := hAntitone (mem_ball_self hδ) hσ hlarge
    rw [hExact t ht'',hf₀] at h
    exact (not_lt_of_ge ht'.1) h
  · intro t ht'
    have he : p (σ t) = (t,R t) := Prod.ext (hExact t ht') rfl
    exact he ▸ (hLocal _ (hOn t ht').2).2.1
  · intro t ht'
    obtain ⟨htT,hσ⟩ := hOn t ht'
    obtain ⟨hp,hpA,hRpos,_,hneg,hjpos⟩ := hLocal _ hσ
    obtain ⟨hTf,hRf⟩ := bondi_components_smooth hp 1
    have hDerT := (hTf.differentiableAt one_ne_zero).hasDerivAt
    have hDerR := (hRf.differentiableAt one_ne_zero).hasDerivAt
    have hInv : HasDerivAt σ (deriv f (σ t))⁻¹ t := by
      apply HasDerivAt.of_local_left_inverse (H.continuousAt_symm htT) hDerT hneg.ne
      filter_upwards [H.open_target.mem_nhds htT] with u hu
      exact H.right_inv hu
    have hSquare := (bondi_null_square A hp hpA hRpos).1
    have hv : 0 < A.lightSpeed (p (σ t)) := div_pos (A.lapse_pos _ hpA) (sq_pos_of_pos (A.ψ_pos _ hpA))
    have hvneg := mul_neg_of_pos_of_neg hv hneg
    have heq : j (σ t) = -(A.lightSpeed (p (σ t)) * deriv f (σ t)) := by
      change j (σ t)^2 = (A.lightSpeed (p (σ t)) * deriv f (σ t))^2 at hSquare
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSquare with he | he
      · linarith
      · exact he
    have hAt : p (σ t) = (t,R t) := Prod.ext (hExact t ht') rfl
    refine (hDerR.comp t hInv).congr_deriv ?_
    rw [← hAt]
    have hLine : deriv r (σ t) =
        -(A.lightSpeed (p (σ t)) + A.shift (p (σ t))) * deriv f (σ t) := by
      dsimp only [j] at heq
      linarith only [heq]
    rw [hLine, mul_assoc, mul_inv_cancel₀ hneg.ne, mul_one]


private theorem positive_on_Ioc {f : ℝ → ℝ} {l u : ℝ}
    (hf : ContinuousOn f (Ioc l u)) (hn : ∀ s ∈ Ioc l u, f s ≠ 0) (hu : 0 < f u) :
    ∀ s ∈ Ioc l u, 0 < f s := by
  intro s hs
  by_contra! h
  have hSub : Icc s u ⊆ Ioc l u := fun _ hv => ⟨hs.1.trans_le hv.1,hv.2⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hs.2 (hf.mono hSub)
    (show (0 : ℝ) ∈ Icc (f s) (f u) from ⟨h,hu.le⟩)
  exact hn t (hSub ht) he

/-- The smooth canonical vertex fixes the inward rim branch when the radial
ADM representative covers the positive face arc and the near-tip shift is
strictly smaller in magnitude than the positive normal light speed. -/
theorem pilotBondi_rim_inward_of_tip (A : PilotRadialADM G)
    (hArc : ∀ s ∈ Ioc 0 G.rim, (pilotBondiTime G s,pilotBondiRadius G s) ∈ A.region)
    (hShift : ∀ᶠ s in 𝓝[>] (0 : ℝ), |A.shift (pilotBondiTime G s,pilotBondiRadius G s)| <
      A.lightSpeed (pilotBondiTime G s,pilotBondiRadius G s)) :
    0 < deriv (pilotBondiRadius G) G.rim + A.shift (0,b) * deriv (pilotBondiTime G) G.rim := by
  let f := pilotBondiTime G
  let r := pilotBondiRadius G
  let p (s : ℝ) := (f s,r s)
  let j (s : ℝ) := deriv r s + A.shift (p s) * deriv f s
  have hRim := G.regular.2.2.2.2.2.1
  have hr₀ : r 0 = 0 := congrArg Prod.snd G.ends.2.2.1
  have hPatch (s : ℝ) (hs : s ∈ Ioc 0 G.rim) : (0,s) ∈ G.patch := G.chart.2.1 hs
  have hRadius (s : ℝ) (hs : s ∈ Ioc 0 G.rim) : 0 < r s :=
    (G.upper.oriented (0,s) (hPatch s hs)).2.1
  have hTneg (s : ℝ) (hs : s ∈ Ioc 0 G.rim) : deriv f s < 0 :=
    (G.upper.oriented (0,s) (hPatch s hs)).2.2
  have hrCont : ContinuousOn r (Icc 0 G.rim) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst s
      obtain ⟨δ,hδ,_,hSmooth,_⟩ := G.upper.vertex
      have hq := ((hSmooth 1).1.contDiffAt
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
          (show (0,0) ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ from
            ⟨⟨neg_lt_zero.mpr hδ,hδ⟩,⟨neg_lt_zero.mpr hδ,hδ⟩⟩))).continuousAt
      exact ((hq.comp (continuousAt_const.prodMk continuousAt_id)).snd).continuousWithinAt
    · exact ((bondi_components_smooth (hPatch s ⟨h,hs.2⟩) 1).2.continuousAt).continuousWithinAt
  have hSquare (s : ℝ) (hs : s ∈ Ioc 0 G.rim) :
      j s ^ 2 = (A.lightSpeed (p s) * deriv f s)^2 ∧ deriv f s ≠ 0 :=
    bondi_null_square A (hPatch s hs) (hArc s hs) (hRadius s hs)
  have hVpos (s : ℝ) (hs : s ∈ Ioc 0 G.rim) : 0 < A.lightSpeed (p s) :=
    div_pos (A.lapse_pos _ (hArc s hs)) (sq_pos_of_pos (A.ψ_pos _ (hArc s hs)))
  have hJcont (s : ℝ) (hs : s ∈ Ioc 0 G.rim) : ContinuousAt j s := by
    obtain ⟨hf,hr⟩ := bondi_components_smooth (hPatch s hs) 2
    have hV : ContinuousAt A.shift (p s) :=
      A.shift_smooth.continuousOn.continuousAt (A.open_region.mem_nhds (hArc s hs))
    have hp : ContinuousAt p s := hf.continuousAt.prodMk hr.continuousAt
    exact ((hr.derivWithin (m := 1) (by norm_num)).continuousAt).add
      ((hV.comp hp).mul ((hf.derivWithin (m := 1) (by norm_num)).continuousAt))
  have hJne (s : ℝ) (hs : s ∈ Ioc 0 G.rim) : j s ≠ 0 := by
    intro hj
    have h := (hSquare s hs).1
    rw [hj] at h
    have hp := sq_pos_of_ne_zero (mul_ne_zero (hVpos s hs).ne' (hSquare s hs).2)
    norm_num at h
    linarith
  have hj : 0 < j G.rim := by
    by_contra! h
    have hAt : j G.rim < 0 := lt_of_le_of_ne h (hJne _ ⟨hRim,le_rfl⟩)
    have hJneg (s : ℝ) (hs : s ∈ Ioc 0 G.rim) : j s < 0 := neg_pos.mp <|
      positive_on_Ioc (f := fun s => -(j s)) (fun s hs => (hJcont s hs).neg.continuousWithinAt)
        (fun s hs => neg_ne_zero.mpr (hJne s hs)) (neg_pos.mpr hAt) s hs
    obtain ⟨δ,hδ,hShift⟩ := Metric.mem_nhdsWithin_iff.mp hShift
    let ε := min (δ / 2) (G.rim / 2)
    have hε : 0 < ε := lt_min (half_pos hδ) (half_pos hRim)
    have hεδ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hεRim : ε ≤ G.rim := (min_le_right _ _).trans (half_le_self hRim.le)
    have hMon := strictAntiOn_of_deriv_neg (convex_Icc 0 ε)
      (hrCont.mono (Icc_subset_Icc_right hεRim)) (by
      intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Ioc 0 G.rim := ⟨hs.1,hs.2.le.trans hεRim⟩
      have hv := hVpos s hs'
      have ht' := hTneg s hs'
      have hj' := hJneg s hs'
      have he : j s = A.lightSpeed (p s) * deriv f s := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hSquare s hs').1 with h | h
        · exact h
        · linarith only [h,hj',mul_neg_of_pos_of_neg hv ht']
      have hWeak := hShift ⟨by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs.1]
        exact hs.2.trans hεδ,hs.1⟩
      have hSpeed : 0 < A.lightSpeed (p s) - A.shift (p s) :=
        sub_pos.mpr ((le_abs_self _).trans_lt hWeak)
      have hRate : deriv r s = (A.lightSpeed (p s) - A.shift (p s)) * deriv f s := by
        dsimp only [j] at he
        linarith only [he]
      rw [hRate]
      exact mul_neg_of_pos_of_neg hSpeed ht')
    have hR := hMon ⟨le_rfl,hε.le⟩ ⟨hε.le,le_rfl⟩ hε
    rw [hr₀] at hR
    exact (not_lt_of_ge (hRadius ε ⟨hε,hεRim⟩).le) hR
  simpa only [j,show p G.rim = (0,b) from bondi_rim_coordinates G] using hj

end QG.Scalar.Laboratory.NativePilotAdmission
