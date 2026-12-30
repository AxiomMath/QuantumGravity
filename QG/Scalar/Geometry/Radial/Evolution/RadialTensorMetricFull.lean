import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricScreened
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumWords
import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalStrainSix
import QG.Scalar.Geometry.Radial.Evolution.RadialProjectedStrain
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedShiftSpectrum

/-! Include the full stationary shift strain in the order-zero projected
tensor configuration-gradient rate and in the order-six remainder. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Scalar.Fields

open private partialD_add from QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorRemainder
open private spatial_word_frequency screen_mul_weight inverseAngular_weakDerivative_of_ae
  from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumWords
open private realInverseAngular from QG.Scalar.Geometry.Dirichlet.Plancherel

set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private theorem physical_tensor_add_smul {F G H : Metric3}
    (hF : ∀ i j, MemLp (fun x => F x i j) 2 volume)
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 volume)
    (hH : ∀ i j, MemLp (fun x => H x i j) 2 volume)
    (c : ℝ) (h : ∀ i j x, H x i j = F x i j + c * G x i j) :
    spatialTensorL2 H hH = spatialTensorL2 F hF + c • spatialTensorL2 G hG := by
  ext ⟨i,j⟩ : 1
  let f := spatialTensorL2 F hF (i,j)
  let g := spatialTensorL2 G hG (i,j)
  change spatialTensorL2 H hH (i,j) = f + c • g
  apply Lp.ext
  filter_upwards [spatialTensorL2_ae hH i j, spatialTensorL2_ae hF i j, spatialTensorL2_ae hG i j,
    Lp.coeFn_add f (c • g), Lp.coeFn_smul c g] with x hh hf hg ha hc
  rw [hh, ha, Pi.add_apply, hc, Pi.smul_apply, smul_eq_mul, h i j x, hf, hg]

/-- The complete frozen-conformal shift strain has the same order-zero
physical TT projection as the part with the asymptotic constant removed. -/
theorem radial_projected_frozen_shift_strain (hK : IsCompact K) (hC : 0 ≤ C)
    (r : SelectedScalarDirection A K C) (a : Axis) :
    let F : Metric3 := fun x => Matrix.of fun i j =>
      partialD ((A.a r.t).1.1 * r.tangentShiftStrain i j) a x
    let G : Metric3 := fun x => Matrix.of fun i j =>
      partialD (r.frozenConformal * r.tangentShiftStrain i j) a x
    ∀ (hF : ∀ i j, MemLp (fun x => F x i j) 2 volume),
      ∃ hG : ∀ i j, MemLp (fun x => G x i j) 2 volume,
        spatialTT.starProjection (spatialTensorL2 G hG) =
          spatialTT.starProjection (spatialTensorL2 F hF) := by
  intro F G hF
  obtain ⟨_, _, hShift⟩ := SelectedScalarDirection.tangent_shift_spectrum_priced (A := A) hK hC
  obtain ⟨Y, _, hStrain, _⟩ := hShift r
  choose H hSpec using hStrain
  let V : Metric3 := fun x => Matrix.of fun i j => partialD (r.tangentShiftStrain i j) a x
  have hV (i j : Axis) : MemLp (fun x => V x i j) 2 volume := ((H i j).diff a).value
  have hE (i j : Axis) (x : Space3) : G x i j = F x i j + 1 * V x i j := by
    have hCon : ContDiff ℝ 1 (A.a r.t).1.1 :=
      ((A.lift r.t).2.2.2.2.2.1.regular _ (auxiliarySlot_mem _ (false,none))).1 1
    have hProd : (r.frozenConformal * r.tangentShiftStrain i j) =
        ((A.a r.t).1.1 * r.tangentShiftStrain i j) + r.tangentShiftStrain i j := by
      funext x
      change (1 + (A.a r.t).1.1 x) * r.tangentShiftStrain i j x = _
      simp only [Pi.add_apply, Pi.mul_apply, add_mul, one_mul]
      ring
    change partialD (r.frozenConformal * r.tangentShiftStrain i j) a x = _
    rw [hProd]
    have hd := partialD_add (f := (A.a r.t).1.1 * r.tangentShiftStrain i j)
      ((hCon.mul ((H i j).smooth 1)).differentiable one_ne_zero x)
      (((H i j).smooth 1).differentiable one_ne_zero x) a
    exact hd.trans (by simp only [F, V, Matrix.of_apply, one_mul])
  have hG (i j : Axis) : MemLp (fun x => G x i j) 2 volume :=
    ((hF i j).add ((hV i j).const_smul (1 : ℝ))).ae_eq (.of_forall fun x => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hE i j x])
  refine ⟨hG, ?_⟩
  have hZero := r.constant_tangent_strain_projection_zero a H (fun i j => (hSpec i j).1)
  rw [physical_tensor_add_smul hF hV hG 1 hE, map_add, map_smul, hZero, smul_zero, add_zero]

private theorem projected_spatial_word_weak
    {m : ℕ} {X : Axis → Axis → Function3} (hX : ∀ p q, SpatialLpJets 2 m (X p q)) :
    let V (l : List Axis) (hl : l.length ≤ m) := spatialTT.starProjection (spatialTensorL2
      (fun x => Matrix.of fun p q => spatialDerivative (X p q) l x) (fun p q => (hX p q).mem l hl))
    ∀ p q i l (hl : (i :: l).length ≤ m) (g : Test),
      ⟪scalarL2 g, V (i :: l) hl (p,q)⟫_ℝ =
        -⟪scalarL2 (testD i g), V l (Nat.le_of_succ_le hl) (p,q)⟫_ℝ := by
  intro V p q i l hl g
  let N (l : List Axis) (hl : l.length ≤ m) := spatialTensorL2
    (fun x => Matrix.of fun p q => spatialDerivative (X p q) l x) (fun p q => (hX p q).mem l hl)
  let F (l : List Axis) (hl : l.length ≤ m) : Amp := fun k =>
    Sum.elim (fun a : Axis × Axis => angularFourierL2 (N l hl a) k) (fun _ => 0)
  let ht := Nat.le_of_succ_le hl
  have hStep (p q : Axis) : (fun k => F (i :: l) hl k (tt p q)) =ᵐ[volume]
      derivWeight i (fun k => F l ht k (tt p q)) := by
    filter_upwards [spatial_word_frequency (hX p q) (i :: l) hl,
      spatial_word_frequency (hX p q) l ht] with k hs ht'
    change angularFourierL2 (N (i :: l) hl (p,q)) k = _
    rw [show angularFourierL2 (N (i :: l) hl (p,q)) k = _ from hs]
    change ((k i : ℂ) * Complex.I) * spatialWeight l _ k =
      ((k i : ℂ) * Complex.I) * angularFourierL2 (N l ht (p,q)) k
    rw [show angularFourierL2 (N l ht (p,q)) k = _ from ht']
  have hF : ∀ᵐ k ∂volume, F (i :: l) hl k = fun c => derivWeight i (fun z => F l ht z c) k := by
    filter_upwards [eventually_all.mpr (fun p : Axis => eventually_all.mpr (hStep p))]
      with k hk
    funext c
    rcases c with ⟨p,q⟩ | ⟨⟩
    · exact hk p q
    · simp [F, derivWeight]
  have hProj (u : List Axis) (hu : u.length ≤ m) :
      ∃ h : ∀ p q, MemLp (fun k => radialMeshFibreProjection k (F u hu k) (tt p q)) 2 volume,
        ∀ p q, V u hu (p,q) = realInverseAngular ((h p q).toLp _) :=
    radial_physical_tt_projection (N u hu) (v := F u hu)
      (fun _ _ => .of_forall fun _ => rfl) (.of_forall fun _ => rfl)
  obtain ⟨hD, hDE⟩ := hProj (i :: l) hl
  obtain ⟨hS, hSE⟩ := hProj l ht
  rw [hDE p q, hSE p q]
  apply inverseAngular_weakDerivative_of_ae i _ g
  filter_upwards [(hD p q).coeFn_toLp, (hS p q).coeFn_toLp, hF] with k hd hs he
  rw [hd, he, screen_mul_weight]
  simp only [derivWeight, hs]

/-- The order-six tensor gradient readouts include the priced weak
shift-strain words. At order zero the resulting readout is exactly the
physical orthogonal projection of the actual selected native rate. -/
theorem radial_tensor_metric_gradient_full_price (hK : IsCompact K) (hC : 0 ≤ C) (a : Axis) :
    ∃ B ≥ (0 : ℝ), ∀ r : SelectedScalarDirection A K C,
      ∃ (N : Metric3) (hN : ∀ i j, MemLp (fun x => N x i j) 2 volume)
        (U : (l : List Axis) → l.length ≤ 6 → TensorL2),
        (∀ i j x, HasDerivAt (fun s => partialD (fun y => units.kappa⁻¹ * (r.gen s y).metric i j) a x)
          (N x i j) 0) ∧
        U [] (by simp) = spatialTT.starProjection (spatialTensorL2 N hN) ∧
        (∀ p q i l (hl : (i :: l).length ≤ 6) (g : Test),
          ⟪scalarL2 g, U (i :: l) hl (p,q)⟫_ℝ =
            -⟪scalarL2 (testD i g), U l (Nat.le_of_succ_le hl) (p,q)⟫_ℝ) ∧
        ∀ l hl, ∃ R : TensorL2, (∀ i : RadialTensorIndex, ‖R i‖ ≤ B * r.weight) ∧
          ∀ i j, ⇑(U l hl (i,j)) =ᵐ[volume] fun x =>
            R (i,j) x + ∑ b : Option Axis, radialTensorMetricPrincipal A r.t r.w l a b x i j := by
  obtain ⟨B, hB, X, hX, hRate, hPrice⟩ := radial_tensor_metric_gradient_screened_price
    (A := A) hK hC a
  obtain ⟨D, hD, hStrain⟩ := SelectedScalarDirection.tangent_screened_strain_physical_orderSix
    (A := A) hK hC
  let c : ℝ := units.kappa⁻¹
  refine ⟨B + ‖c‖ * D, by positivity, fun r => ?_⟩
  obtain ⟨hNonconst, V, hVzero, hVbound, hVweak⟩ := hStrain r a
  obtain ⟨hStr, hProj⟩ := radial_projected_frozen_shift_strain hK hC r a hNonconst
  let W (l : List Axis) (hl : l.length ≤ 6) : TensorL2 := WithLp.toLp 2 fun ij => V ij.1 ij.2 l hl
  let U₀ (l : List Axis) (hl : l.length ≤ 6) : TensorL2 :=
    spatialTT.starProjection (spatialTensorL2 (fun x => Matrix.of fun i j =>
      spatialDerivative (X r (i,j)) l x) (fun i j => (hX r (i,j)).mem l hl))
  let U (l : List Axis) (hl : l.length ≤ 6) := U₀ l hl + c • W l hl
  let N : Metric3 := fun x => Matrix.of fun i j =>
    X r (i,j) x + c * partialD (r.frozenConformal * r.tangentShiftStrain i j) a x
  have hN (i j : Axis) : MemLp (fun x => N x i j) 2 volume :=
    (hX r (i,j)).value.add ((hStr i j).const_smul c)
  refine ⟨N, hN, U, hRate r, ?_, ?_, ?_⟩
  · have he := physical_tensor_add_smul (fun i j => (hX r (i,j)).value) hStr hN c (fun _ _ _ => rfl)
    rw [he, map_add, map_smul, hProj]
    change U₀ [] (by simp) + c • W [] (by simp) = _
    congr 2
    ext ⟨i,j⟩ : 1
    exact hVzero i j
  · intro p q i l hl g
    change ⟪scalarL2 g, U₀ (i :: l) hl (p,q) + c • V p q (i :: l) hl⟫_ℝ =
      -⟪scalarL2 (testD i g), U₀ l (Nat.le_of_succ_le hl) (p,q) +
        c • V p q l (Nat.le_of_succ_le hl)⟫_ℝ
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      projected_spatial_word_weak (fun i j => hX r (i,j)) p q i l hl g, hVweak p q i l hl g]
    ring
  · intro l hl
    obtain ⟨R, hR, hRE⟩ := hPrice r l hl
    refine ⟨R + c • W l hl, fun i => ?_, fun i j => ?_⟩
    · change ‖R i + c • V i.1 i.2 l hl‖ ≤ _
      exact ((norm_add_le _ _).trans (add_le_add (hR i)
        ((norm_smul c (V i.1 i.2 l hl)).trans_le
          (mul_le_mul_of_nonneg_left (hVbound _ _ l hl) (norm_nonneg c))))).trans_eq (by ring)
    · change ⇑(U₀ l hl (i,j) + c • W l hl (i,j)) =ᵐ[volume] _
      filter_upwards [hRE i j, Lp.coeFn_add (U₀ l hl (i,j)) (c • W l hl (i,j)),
        Lp.coeFn_add (R (i,j)) (c • W l hl (i,j))] with x hr hu hv
      rw [hu, Pi.add_apply, hr]
      change _ = (R (i,j) + c • W l hl (i,j)) x + _
      rw [hv, Pi.add_apply]
      ring

end QG.Scalar.Geometry.Dirichlet
