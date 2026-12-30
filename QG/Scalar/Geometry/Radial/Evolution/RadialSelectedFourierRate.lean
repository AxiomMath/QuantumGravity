import QG.Scalar.Geometry.Radial.Evolution.RadialAffineConfiguration
import QG.Scalar.Geometry.Radial.Evolution.RadialPhaseReconstruction

/-! The four literal selected ADM rates share one screened Fourier phase. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Scalar.Fields
open private scalarGenerator from QG.Scalar.Geometry.Radial.Evolution.RadialLinearScalar
open private projected_spatial_word_weak from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricFull

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private theorem radial_native_spatial_words {m : ℕ} {X : Function3} (H : SpatialLpJets 2 m X) :
    RadialWeakWords (fun l hl => (H.mem l hl).toLp (spatialDerivative X l)) := by
  intro i l hl q
  let f := spatialDerivative X l
  have hf : ContDiff ℝ 1 f := spatial_smooth H.smooth l 1
  have hf₀ : MemLp f 2 volume := H.mem l (Nat.le_of_succ_le hl)
  have hf₁ : MemLp (partialD f i) 2 volume := H.mem (i :: l) hl
  have hPair (g : Test) {u : Function3} (hu : MemLp u 2 volume) :
      ⟪scalarL2 g, hu.toLp u⟫_ℝ = ∫ x, g x * u x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [g.coeFn_toLp 2 volume, hu.coeFn_toLp] with x hg hx
    change ⟪g.toLp 2 volume x, hu.toLp u x⟫_ℝ = _
    rw [hg,hx,real_inner_comm]
    rfl
  change ⟪scalarL2 q, hf₁.toLp (partialD f i)⟫_ℝ =
    -⟪scalarL2 (testD i q), hf₀.toLp f⟫_ℝ
  rw [hPair q hf₁,hPair (testD i q) hf₀]
  have hq : MemLp (fun x => q x) 2 volume := q.memLp 2 volume
  have hd : MemLp (partialD q i) 2 volume := (testD i q).memLp 2 volume
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := axis i)
    (hd.integrable_mul hf₀) (hq.integrable_mul hf₁) (hq.integrable_mul hf₀)
    (fun x _ => q.differentiableAt) (fun x _ => hf.differentiable one_ne_zero x)

/-- The actual selected stationary derivative admits a screened completed
phase satisfying the four projected affine ADM equations. Both tensor
rows use the original spatial TT projection. -/
theorem radial_selected_completed_rate (hK : IsCompact K) (hC : 0 ≤ C)
    (r : SelectedScalarDirection A K C) :
    ∃ F : Phase, F ∈ freeSpace ∧ RadialSelectedPhaseRate r F := by
  choose S hS hSD using fun a => radial_selected_scalar_native_jets A hK hC r a
  obtain ⟨_,_,M,hM,hMD,_⟩ := radial_tensor_momentum_screened_price (A := A) hK hC
  choose G hG using fun a => radial_tensor_metric_gradient_full_price (A := A) hK hC a
  choose N hN W hND hW₀ hWD hWprice using fun a => (hG a).2 r
  obtain ⟨D,hD,hDD,hDCurl⟩ := radial_selected_projected_configuration_curl hK hC r
  let M₀ (l : List Axis) (hl : l.length ≤ 6) := spatialTT.starProjection
    (spatialTensorL2 (fun x => Matrix.of fun i j => spatialDerivative (M r (i,j)) l x)
      (fun i j => (hM r (i,j)).mem l hl))
  let U (c : Component) (b : Option Axis) (l : List Axis) (hl : l.length ≤ 6) : RadialLinearL2 :=
    match c, b with
    | .inr _, b => ((hS b).mem l hl).toLp (spatialDerivative (S b) l)
    | .inl ij, none => M₀ l hl ij
    | .inl ij, some a => W a l hl ij
  have hWeak (c : Component) (a : Option Axis) : RadialWeakWords (U c a) := by
    rcases c with ⟨i,j⟩ | ⟨⟩
    · cases a with
      | none => exact projected_spatial_word_weak (fun i j => hM r (i,j)) i j
      | some a => exact hWD a i j
    · exact radial_native_spatial_words (hS a)
  have hDN (a : Axis) : D a = N a := by
    funext x
    ext i j
    exact (hDD a i j x).unique (hND a i j x)
  have hCull (c : Component) (a b : Axis) (q : Test) :
      ⟪scalarL2 (testD a q), U c (some b) [] (by simp)⟫_ℝ =
        ⟪scalarL2 (testD b q), U c (some a) [] (by simp)⟫_ℝ := by
    rcases c with ⟨i,j⟩ | ⟨⟩
    · change ⟪scalarL2 (testD a q), W b [] (by simp) (i,j)⟫_ℝ =
        ⟪scalarL2 (testD b q), W a [] (by simp) (i,j)⟫_ℝ
      rw [hW₀ a, hW₀ b]
      have hEqu (a : Axis) : spatialTensorL2 (D a) (hD a) = spatialTensorL2 (N a) (hN a) := by
        have eq := hDN a
        congr
      simpa only [hEqu] using hDCurl a b i j q
    · change ⟪scalarL2 (testD a q), U sc (some b) [] (by simp)⟫_ℝ =
        ⟪scalarL2 (testD b q), U sc (some a) [] (by simp)⟫_ℝ
      obtain ⟨V,hV,hV'⟩ := radial_selected_configuration_potential hK r sc
      have hEq (a : Axis) : S (some a) = partialD V a :=
        funext fun x => (hSD (some a) x).unique (hV' a x)
      have hDab : partialD (S (some b)) a = partialD (S (some a)) b := by
        rw [hEq b,hEq a]
        exact (partialD_comm hV a b).symm
      have hWords : U sc (some b) [a] (by simp) = U sc (some a) [b] (by simp) := by
        apply Lp.ext
        filter_upwards [((hS (some b)).mem [a] (by simp)).coeFn_toLp,
          ((hS (some a)).mem [b] (by simp)).coeFn_toLp] with x hx hy
        exact hx.trans ((congrFun hDab x).trans hy.symm)
      apply neg_injective
      rw [← hWeak sc (some b) a [] (by simp) q,
        ← hWeak sc (some a) b [] (by simp) q, hWords]
  have hTT (b : Option Axis) :
      WithLp.toLp 2 (fun ij : Axis × Axis => U (tt ij.1 ij.2) b [] (by simp)) ∈ spatialTT := by
    cases b with
    | none => exact spatialTT.starProjection_apply_mem _
    | some a =>
      change W a [] (by simp) ∈ spatialTT
      rw [hW₀ a]
      exact spatialTT.starProjection_apply_mem _
  obtain ⟨F,hF,hRows⟩ := radial_screened_phase_of_weak_rows U hWeak hCull hTT
  refine ⟨F,hF,⟨?_,?_,?_⟩⟩
  · intro a V hV hDV
    have he : V = S a := funext fun x => (hDV x).unique (hSD a x)
    subst V
    exact hRows sc a [] (by simp)
  · intro V hV hDV
    have he : V = fun i j => M r (i,j) := by
      funext i j x
      exact (hDV i j x).unique (hMD r i j x)
    subst V
    ext ⟨i,j⟩ : 1
    exact hRows (tt i j) none [] (by simp)
  · intro a V hV hDV i j
    have he : V = N a := by
      funext x
      ext i j
      exact (hDV i j x).unique (hND a i j x)
    subst V
    rw [hRows, show U (tt i j) (some a) [] (by simp) = W a [] (by simp) (i,j) from rfl, hW₀ a]

/-- A unique completed screened rate for the actual selected radial
Hamiltonian on every smooth direction. -/
theorem radial_affine_completed_rate (A : Canonical.BH.Continuation g J)
    (t : ℝ) (w : Amp) (hw : SmoothEnergy w) :
    ∃! F : Phase, F ∈ freeSpace ∧ RadialAffinePhaseRate A t w F := by
  obtain ⟨C,hC,hDirections⟩ := radial_selected_direction_on_compact A (K := {t}) isCompact_singleton
  obtain ⟨r,hr,hw'⟩ := hDirections t (mem_singleton t) w hw
  obtain ⟨F,hF,hRate⟩ := radial_selected_completed_rate isCompact_singleton hC r
  have hA := (radial_selected_phase_rate_iff_affine r F).mp hRate
  rw [hr,hw'] at hA
  exact ⟨F,⟨hF,hA⟩,fun V hV => radial_affine_phase_rate_unique A t hw hV.1 hF hV.2 hA⟩

end QG.Scalar.Geometry.Dirichlet
