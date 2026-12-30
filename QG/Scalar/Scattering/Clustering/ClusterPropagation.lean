import QG.Scalar.Scattering.Clustering.ClusterBarrier
import QG.Scalar.Scattering.Clustering.ClusterJump
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Exponential number-slice bounds along the physical collision group. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Recognition

open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private abbrev propSlice (x : Realized c) (i : ℕ) : Op x.H :=
  x.F.number.P {(i : ℝ)}

private theorem propSlice_hasSum (v : x.H.E) :
    HasSum (fun i : ℕ => propSlice x i v) v := by
  have h := (radialNumber x).add (fun i : ℕ => ({i} : Set ℕ)) (fun _ => measurableSet_singleton _)
    (fun _ _ hij => Set.disjoint_singleton.mpr hij) v
  rw [show (⋃ i : ℕ, ({i} : Set ℕ)) = univ by ext; simp,
    (radialNumber x).unit, one_apply_eq_self] at h
  simpa only [radialNumber_singleton] using h

private theorem propSlice_idem (i : ℕ) (v : x.H.E) :
    propSlice x i (propSlice x i v) = propSlice x i v := by
  change (propSlice x i * propSlice x i) v = _
  rw [← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), inter_self]

private theorem propSlice_contract (i : ℕ) (v : x.H.E) :
    ‖propSlice x i v‖ ≤ ‖v‖ :=
  (fromSpectral x.F.number).toEvents.contract (measurableSet_singleton _) v

private theorem propagation_graph_inner {v w y z : x.H.E}
    (hv : Graph x.K.operator v y) (hw : Graph x.K.operator w z) :
    ⟪y,w⟫_ℂ = ⟪v,z⟫_ℂ := by
  obtain ⟨hv, hv'⟩ := hv
  obtain ⟨hw, hw'⟩ := hw
  have h := realSymmetric x.K (f := id) measurable_id ⟨v,hv⟩ ⟨w,hw⟩
  change ⟪x.K.operator ⟨v,hv⟩,w⟫_ℂ = ⟪v,x.K.operator ⟨w,hw⟩⟫_ℂ at h
  rwa [hv', hw'] at h

private theorem propagation_summable_price {G θ : ℝ} (hG : 0 ≤ G) (hθ : 1 ≤ θ)
    (i : ℕ) (v : x.H.E) :
    Summable (fun j : ℕ => G * Real.exp (-θ * |(i : ℝ)-j|) * ‖propSlice x j v‖) := by
  apply (Real.summable_exp_neg_nat.mul_left (G * Real.exp (i : ℝ) * ‖v‖)).of_nonneg_of_le
    (fun _ => by positivity)
  intro j
  have hδ : (j : ℝ) - i ≤ |(i : ℝ)-j| := by
    simpa only [neg_sub] using neg_le_abs ((i : ℝ)-j)
  have he : Real.exp (-θ * |(i : ℝ)-j|) ≤ Real.exp (i : ℝ) * Real.exp (-(j : ℝ)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [le_mul_of_one_le_left (abs_nonneg ((i : ℝ)-j)) hθ]
  calc
    _ ≤ G * (Real.exp (i : ℝ) * Real.exp (-(j : ℝ))) * ‖v‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left he hG) (propSlice_contract j v)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem collision_slice_velocity_bound (g : GeneratorLaw p A true)
    {D θ J : ℝ} (hJ : 0 ≤ J) (hθ : 1 ≤ θ)
    (hJump : ∀ (i j : ℕ), i ≠ j → ∀ (u v y : x.H.E),
      boundedEnergy x D u → boundedEnergy x D v →
      propSlice x i u = u → propSlice x j v = v →
      Graph x.K.operator v y →
      ‖⟪u,y⟫_ℂ‖ ≤ J * Real.sqrt ((i : ℝ)+1) * Real.exp (-θ * |(i : ℝ)-j|) * ‖u‖ * ‖v‖)
    {v y : x.H.E} (hv : boundedEnergy x D v) (hy : Graph x.K.operator v y) (i : ℕ) :
    |(Complex.I * ⟪propSlice x i v, propSlice x i y⟫_ℂ).re| ≤
      ∑' j : ℕ, J * Real.sqrt ((i : ℝ)+1) * Real.exp (-θ * |(i : ℝ)-j|) *
        ‖propSlice x i v‖ * ‖propSlice x j v‖ := by
  let w (j : ℕ) := propSlice x j v
  have hSup (j : ℕ) : boundedEnergy x D (w j) ∧ finiteCount x j (w j) := by
    simpa only [w, radialNumber_singleton] using radialNumber_singleton_support x j hv
  have hdom (j : ℕ) : w j ∈ x.K.operator.domain :=
    g.1 ⟨j, D, (hSup j).1, (hSup j).2⟩
  let z (j : ℕ) := x.K.operator ⟨w j,hdom j⟩
  have hGraph (j : ℕ) : Graph x.K.operator (w j) (z j) := ⟨hdom j,rfl⟩
  have hProj : ⟪w i, propSlice x i y⟫_ℂ = ⟪w i,y⟫_ℂ := by
    have hMove := ContinuousLinearMap.adjoint_inner_right (propSlice x i) (w i) y
    have hSelf : IsSelfAdjoint (propSlice x i) := x.F.number.symm _ (measurableSet_singleton _)
    rw [hSelf.adjoint_eq] at hMove
    rw [hMove]
    change ⟪propSlice x i (propSlice x i v), y⟫_ℂ = _
    rw [propSlice_idem]
  have hMain : ⟪w i, propSlice x i y⟫_ℂ = ⟪z i,v⟫_ℂ :=
    hProj.trans (propagation_graph_inner (hGraph i) hy).symm
  have hIm : (⟪z i,w i⟫_ℂ).im = 0 := by
    have hConj : conj ⟪z i,w i⟫_ℂ = ⟪z i,w i⟫_ℂ :=
      (inner_conj_symm (w i) (z i)).trans (propagation_graph_inner (hGraph i) (hGraph i)).symm
    have h := congrArg Complex.im hConj
    rw [Complex.conj_im] at h
    linarith
  let F (j : ℕ) : ℂ := if j = i then 0 else ⟪z i,w j⟫_ℂ
  have hSum : HasSum F (⟪z i,v⟫_ℂ - ⟪z i,w i⟫_ℂ) := by
    refine (((innerSL ℂ (z i)).hasSum (propSlice_hasSum v)).sub
      (hasSum_ite_eq i ⟪z i,w i⟫_ℂ)).congr_fun ?_
    intro j
    by_cases hji : j = i
    · subst j
      simp [F,w]
    · simp [F,w,hji]
  let price (j : ℕ) := J * Real.sqrt ((i : ℝ)+1) * Real.exp (-θ * |(i : ℝ)-j|) *
    ‖w i‖ * ‖w j‖
  have hPriceSum : Summable price := by
    convert propagation_summable_price (x := x)
      (G := J * Real.sqrt ((i : ℝ)+1) * ‖w i‖) (by positivity) hθ i v using 1
    funext j
    dsimp [price, w]
    ring
  have hTerm (j : ℕ) : ‖F j‖ ≤ price j := by
    by_cases hji : j = i
    · simp only [F,hji,ite_true,norm_zero]
      dsimp [price]
      positivity
    · simp only [F, ite_eq_right hji]
      rw [propagation_graph_inner (hGraph i) (hGraph j)]
      exact hJump i j (fun hij => hji hij.symm) (w i) (w j) (z j) (hSup i).1 (hSup j).1
        (propSlice_idem i v) (propSlice_idem j v) (hGraph j)
  have hNormSum := hPriceSum.of_nonneg_of_le (fun j => norm_nonneg (F j)) hTerm
  have hOff : (Complex.I * ⟪w i, propSlice x i y⟫_ℂ).re =
      (Complex.I * (∑' j, F j)).re := by
    rw [hMain, hSum.tsum_eq, mul_sub, Complex.sub_re]
    simp [Complex.mul_re,hIm]
  change |(Complex.I * ⟪w i, propSlice x i y⟫_ℂ).re| ≤ ∑' j, price j
  rw [hOff]
  calc
    _ ≤ ‖Complex.I * (∑' j, F j)‖ := Complex.abs_re_le_norm _
    _ = ‖∑' j, F j‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ ∑' j, ‖F j‖ := norm_tsum_le_tsum_norm hNormSum
    _ ≤ _ := hNormSum.tsum_le_tsum hTerm hPriceSum

private theorem propagation_collision_deriv {u v : x.H.E}
    (hu : Graph x.K.operator u v) (i : ℕ) (s : ℝ) :
    HasDerivAt (fun t => ‖propSlice x i (collision x t u)‖^2)
      (2 * (Complex.I * ⟪propSlice x i (collision x s u),
        propSlice x i (collision x s v)⟫_ℂ).re) s := by
  let : InnerProductSpace ℝ x.H.E := InnerProductSpace.rclikeToReal ℂ x.H.E
  have h : HasDerivAt (fun t => propSlice x i (collision x t u))
      (propSlice x i (Complex.I • collision x s v)) s :=
    ((propSlice x i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (collisionUnitary_deriv hu s)
  have hn := h.norm_sq
  rwa [map_smul, real_inner_eq_re_inner ℂ, RCLike.re_to_complex, inner_smul_right] at hn

private theorem propagation_collision_energy (g : GeneratorLaw p A true) {D : ℝ}
    {u : x.H.E} (hu : boundedEnergy x D u) (t : ℝ) :
    boundedEnergy x D (collision x t u) := by
  have h := (collision_energy g t (Iic D) measurableSet_Iic u).symm
  rw [show x.F.energy.P (Iic D) u = u from hu] at h
  exact h

/-- The full physical collision group propagates an exponential envelope
of the exact occupation probabilities on every fixed finite energy band. -/
theorem exists_collision_number_envelope (h : FullCollisionCoreBounds p A)
    (g : GeneratorLaw p A true) (hreserve : OrdinaryBandReserve p A)
    {D a R : ℝ} (hD : 0 ≤ D) (ha : 0 < a) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : x.H.E) (B : ℝ), 0 ≤ B → boundedEnergy x D u →
      (∀ i : ℕ, ‖x.F.number.P {(i : ℝ)} u‖^2 ≤ B * Real.exp (-(a+R)*i)) →
      ∀ t : ℝ, |t| ≤ R → ∀ i : ℕ,
        ‖x.F.number.P {(i : ℝ)} (collision x t u)‖^2 ≤ C * B * Real.exp (-a*i) := by
  let θ := a+R+2
  have hθ : 1 ≤ θ := by dsimp [θ]; linarith
  obtain ⟨J,hJ,hJump⟩ := exists_collision_number_jump_bound h g hreserve hD
    (zero_le_one.trans hθ)
  obtain ⟨β,hβ,hBarrier⟩ := exists_numberSlice_exponential_envelope ha hR
    (show 0 ≤ 2*J by positivity)
  let C := Real.exp (β*R)
  have hCore (u : x.H.E) (B : ℝ) (hB : 0 ≤ B) (hu : boundedEnergy x D u)
      (huInit : ∀ i : ℕ, ‖propSlice x i u‖^2 ≤ B * Real.exp (-(a+R)*i))
      (hmem : u ∈ collisionCore x) (t : ℝ) (ht : |t| ≤ R) (i : ℕ) :
      ‖propSlice x i (collision x t u)‖^2 ≤ C * B * Real.exp (-a*i) := by
    let y := x.K.operator ⟨u,g.1 hmem⟩
    have hy : Graph x.K.operator u y := ⟨g.1 hmem,rfl⟩
    have hZero : collision x 0 u = u := by
      change x.K.bounded (wave 0) u = u
      rw [waveZero, boundedOne]
    let σ : ℝ := if 0 ≤ t then 1 else -1
    have hσ : |σ| = 1 := by dsimp [σ]; split <;> norm_num
    have hσt : σ * |t| = t := by
      dsimp [σ]
      split <;> simp_all [abs_of_nonneg, abs_of_neg]
    let F (i : ℕ) (s : ℝ) := ‖propSlice x i (collision x (σ*s) u)‖^2
    let V (i : ℕ) (s : ℝ) := (Complex.I * ⟪propSlice x i (collision x s u),
        propSlice x i (collision x s y)⟫_ℂ).re
    let F' (i : ℕ) (s : ℝ) := σ * (2 * V i (σ*s))
    have hFvals (j : ℕ) (s : ℝ) (_ : s ∈ Icc 0 R) : 0 ≤ F j s ∧ F j s ≤ ‖u‖^2 := by
      refine ⟨sq_nonneg _, ?_⟩
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (propSlice_contract j _).trans_eq ((collisionUnitary x (σ*s)).norm_map u)
    have hFderiv (j : ℕ) (s : ℝ) (_ : s ∈ Icc 0 R) : HasDerivAt (F j) (F' j s) s := by
      have hd := (propagation_collision_deriv hy j (σ*s)).scomp_of_eq s
        ((hasDerivAt_id' s).const_mul σ) (by rfl)
      simpa only [F,F',V,mul_one,id_eq,smul_eq_mul,Function.comp_def] using hd
    have hFinit (j : ℕ) : F j 0 ≤ B * Real.exp (-(a+R)*j) := by
      simpa only [F,mul_zero,hZero] using huInit j
    have hFineq (j : ℕ) (s : ℝ) (_ : s ∈ Icc 0 R) : F' j s ≤
        ∑' k : ℕ, (2*J) * Real.sqrt ((j : ℝ)+1) * Real.exp (-(a+R+2)*|(j : ℝ)-k|) *
          Real.sqrt (F j s) * Real.sqrt (F k s) := by
      have hVel := collision_slice_velocity_bound g hJ hθ hJump
        (propagation_collision_energy g hu (σ*s)) (collisionUnitary_graph hy (σ*s)) j
      change |V j (σ*s)| ≤ _ at hVel
      calc
        _ ≤ |F' j s| := le_abs_self _
        _ = 2 * |V j (σ*s)| := by dsimp [F']; rw [abs_mul, hσ, one_mul, abs_mul]; norm_num
        _ ≤ 2 * _ := mul_le_mul_of_nonneg_left hVel (by norm_num)
        _ = _ := by
          rw [← tsum_mul_left]
          congr 1
          funext k
          simp only [F, Real.sqrt_sq (norm_nonneg _), θ]
          ring
    have hF := hBarrier hB (sq_nonneg ‖u‖) F F' hFvals hFderiv hFinit hFineq
      i |t| ⟨abs_nonneg _,ht⟩
    have hTime : Real.exp (β*|t|) ≤ C := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hβ)
    have hDecay : Real.exp ((|t|-a-R)*i) ≤ Real.exp (-a*i) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg i))
    have h' := hF.trans (mul_le_mul hTime (mul_le_mul_of_nonneg_left hDecay hB) (by positivity)
      (Real.exp_nonneg _))
    simpa only [F,hσt,mul_assoc] using h'
  refine ⟨C,Real.exp_nonneg _,?_⟩
  intro u B hB hu huInit t ht i
  let cut (N : ℕ) := x.F.number.P (Iic (N : ℝ))
  have hcutEnergy (N : ℕ) : boundedEnergy x D (cut N u) := by
    change (x.F.energy.P (Iic D) * cut N) u = cut N u
    rw [(energy_number_commute x measurableSet_Iic (measurableSet_Iic (a := (N : ℝ)))).eq,
      mul_apply_eq_comp, show x.F.energy.P (Iic D) u = u from hu]
  have hcutCount (N : ℕ) : finiteCount x N (cut N u) := by
    change (cut N * cut N) u = cut N u
    rw [← x.F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hcutInit (N j : ℕ) : ‖propSlice x j (cut N u)‖^2 ≤ B * Real.exp (-(a+R)*j) := by
    have he : propSlice x j (cut N u) = cut N (propSlice x j u) := by
      change (propSlice x j * cut N) u = (cut N * propSlice x j) u
      rw [← x.F.number.inter _ _ (measurableSet_singleton _) measurableSet_Iic,
        ← x.F.number.inter _ _ measurableSet_Iic (measurableSet_singleton _), inter_comm]
    rw [he]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((fromSpectral x.F.number).toEvents.contract
      measurableSet_Iic (propSlice x j u)) 2).trans (huInit j)
  have hcutTend : Tendsto (fun N => cut N u) atTop (𝓝 u) := spectrum_Iic_tendsto x.F.number u
  have hlim : Tendsto (fun N => ‖propSlice x i (collision x t (cut N u))‖^2) atTop
      (𝓝 (‖propSlice x i (collision x t u)‖^2)) := by
    exact (((propSlice x i).continuous.tendsto _).comp
      ((collisionUnitary x t).continuous.tendsto _ |>.comp hcutTend)).norm.pow 2
  exact le_of_tendsto hlim (Eventually.of_forall fun N =>
    hCore (cut N u) B hB (hcutEnergy N) (hcutInit N) ⟨N,D,hcutEnergy N,hcutCount N⟩ t ht i)

end QG.Scalar.Scattering
