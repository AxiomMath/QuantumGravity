import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOccupiedWeight
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialClosedWeight

/-! Width summation for the exact collision anticommutator on the installed band. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Scattering QG.Spectral Recognition Canonical LogMass RadialGroup
open Canonical.LowerClock (low totalRadial totalAction)

open private rareReturn_bandSymbol_bb from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialLowerWeight
open private rareReturn_weight_commutes_cut from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOccupiedWeight
open private lowerClock_coreK from QG.Scalar.Scattering.LowerClock.LowerClockGatedTotal
open private collisionColumn collisionColumn_graph from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {ϑ : Cutoff} {B q : ℝ} {full : Bool}

private def rareReturn_weightCore (hq : 0 ≤ q) :
    collisionCoreSubmodule x →ₗ[ℂ] collisionCoreSubmodule x :=
  ((rareReturn_lowerWeight x B q).toLinearMap.comp (collisionCoreSubmodule x).subtype).codRestrict _
    (fun u => rareReturn_lowerWeight_core hq u.property)

private theorem rareReturn_collision_weight_graph (g : GeneratorLaw p A full) (hq : 0 ≤ q)
    {u y : x.H.E} (hw : Graph x.K.operator u y)
    (hcore : rareReturn_lowerWeight x B q u ∈ collisionCore x) :
    Graph x.K.operator (rareReturn_lowerWeight x B q u) (rareReturn_lowerWeight x B q y) := by
  let W := rareReturn_lowerWeight x B q
  let U := collisionUnitary x
  obtain ⟨z, hz⟩ := graphExists.mp (g.1 hcore)
  have he (t : ℝ) : U t (W u) = W (U t u) :=
    transportBounded (collision_energy g t) (rareReturn_bandSymbol_bb B hq) u
  have h₀ (v : x.H.E) : U 0 v = v := by
    change x.K.bounded (wave 0) v = v
    rw [waveZero, boundedOne]
  have hz' := collisionUnitary_deriv hz 0
  change HasDerivAt (fun r => U r (W u)) (Complex.I • U 0 z) 0 at hz'
  have hy := (W.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (collisionUnitary_deriv hw 0)
  change HasDerivAt (fun r => W (U r u)) (W (Complex.I • U 0 y)) 0 at hy
  simp only [h₀, map_smul] at hy hz'
  simp_rw [he] at hz'
  have hd := hz'.unique hy
  have hzW : z = W y := (smul_right_injective _ Complex.I_ne_zero) hd
  exact hzW ▸ hz

private def rareReturn_lowCore (B : ℝ) :
    collisionCoreSubmodule x →ₗ[ℂ] collisionCoreSubmodule x := by
  apply ((low x B).toLinearMap.comp (collisionCoreSubmodule x).subtype).codRestrict _
  intro u
  change low x B u ∈ collisionCore x
  exact ⟨u.property.choose, B, LowerClock.low_boundedEnergy B (u : x.H.E),
    LowerClock.low_finiteCount B u.property.choose_spec.choose_spec.2⟩

private def rareReturn_radialCore (T : Carrier x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ))))) (B : ℝ) :
    collisionCoreSubmodule x →ₗ[ℂ] collisionCoreSubmodule x :=
  ((totalRadial T B).toLinearMap.comp (collisionCoreSubmodule x).subtype).codRestrict _
    (fun u => LowerClock.totalRadial_core T B u.property)

private theorem rareReturn_lowCore_fixed (B : ℝ) (u : x.H.E) :
    low x B (low x B u) = low x B u :=
  DFunLike.congr_fun (LowerClock.low_idempotent (x := x) B) u

private theorem rareReturn_total_radial_right_low (T : Carrier x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))))
    (B : ℝ) (u : x.H.E) :
    totalRadial T B (low x B u) = totalRadial T B u := by
  change low x B (T.op (low x B (low x B u))) = low x B (T.op (low x B u))
  rw [rareReturn_lowCore_fixed]

private theorem rareReturn_total_radial_left_low (T : Carrier x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))))
    (B : ℝ) (u : x.H.E) :
    low x B (totalRadial T B u) = totalRadial T B u :=
  rareReturn_lowCore_fixed B (T.op (low x B u))

/-- The total collision anticommutator has a bounded relative commutator.
The collision estimate on the fixed band may include the entire ordinary
part of the installed collision column. -/
theorem rareReturn_total_weight_commutator (g : GeneratorLaw p A full)
    (T : Carrier x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))))
    (hscreen : OccupationRadialRestScreen x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))))
    {D M : ℝ} (hD : 0 ≤ D) (hcut : ∀ t, |ϑ.value t| ≤ D) (hq : 0 ≤ q) (hM : 0 ≤ M)
    (hprice : ∀ n (u : collisionCoreSubmodule x) y, boundedEnergy x B u → finiteCount x n u →
      Graph x.K.operator u y → ‖y‖ ≤ M * ((n : ℝ)+1) * ‖(u : x.H.E)‖) :
    ∃ C ≥ (0 : ℝ), ∀ u : collisionCoreSubmodule x,
      ‖rareReturn_lowerWeight x B q (totalAction g T B u) -
        totalAction g T B (rareReturn_weightCore (B := B) hq u)‖ ≤
      C * ‖rareReturn_lowerWeight x B q u‖ := by
  let W := rareReturn_lowerWeight x B q
  let Wc := rareReturn_weightCore (B := B) (x := x) hq
  let L := totalRadial T B
  let Lc := rareReturn_radialCore T B
  let P := low x B
  let Pc := rareReturn_lowCore (x := x) B
  let K₀ := lowerClock_coreK g
  let K := K₀.comp Pc
  let J := W*L - L*W
  let Jc := Wc.comp Lc - Lc.comp Wc
  have hWc (u : collisionCoreSubmodule x) : (Wc u : x.H.E) = W u := rfl
  have hJc (u : collisionCoreSubmodule x) : (Jc u : x.H.E) = J u := rfl
  have hP (u : collisionCoreSubmodule x) : K u = P (K₀ u) :=
    graphUnique (lowerClock_coreK_graph g (Pc u))
      (LowerClock.low_graph g B (lowerClock_coreK_graph g u))
  have hsym (u v : collisionCoreSubmodule x) : ⟪K u, (v : x.H.E)⟫_ℂ = ⟪(u : x.H.E), K v⟫_ℂ := by
    have h₁ := lowerClock_coreK_graph g (Pc u)
    have h₂ := lowerClock_coreK_graph g v
    have hs := realSymmetric x.K measurable_id ⟨(Pc u : x.H.E), h₁.choose⟩ ⟨(v : x.H.E), h₂.choose⟩
    change ⟪x.K.operator ⟨(Pc u : x.H.E), h₁.choose⟩, (v : x.H.E)⟫_ℂ =
      ⟪(Pc u : x.H.E), x.K.operator ⟨(v : x.H.E), h₂.choose⟩⟫_ℂ at hs
    rw [h₁.choose_spec, h₂.choose_spec] at hs
    change ⟪K u, (v : x.H.E)⟫_ℂ = ⟪P u, K₀ v⟫_ℂ at hs
    rw [← P.adjoint_inner_right, show P.adjoint = P from (LowerClock.low_isSelfAdjoint (x := x) B).adjoint_eq, ← hP] at hs
    exact hs
  have hn (n : ℕ) (u : collisionCoreSubmodule x) (hu : finiteCount x n u) :
      ‖K u‖ ≤ M * ((n : ℝ)+1) * ‖(u : x.H.E)‖ := by
    refine (hprice n (Pc u) (K u) (LowerClock.low_boundedEnergy B (u : x.H.E))
      (LowerClock.low_finiteCount B hu) (lowerClock_coreK_graph g (Pc u))).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((fromSpectral x.F.energy).toEvents.contract measurableSet_Ioo u) (by positivity)
  have hc (u : collisionCoreSubmodule x) : W (K u) = K (Wc u) := by
    have hh := rareReturn_collision_weight_graph g hq (lowerClock_coreK_graph g (Pc u)) (Wc (Pc u)).property
    have he : W (Pc u) = (Pc (Wc u) : x.H.E) :=
      rareReturn_weight_commutes_cut (B := B) hq (measurableSet_Ioo (a := (0 : ℝ)) (b := B)) (u : x.H.E)
    rw [he] at hh
    exact graphUnique hh (lowerClock_coreK_graph g (Pc (Wc u)))
  let V := radialEnergyCommuteSchurBound none D q
  have hV : 0 ≤ V := radialEnergyCommuteSchurBound_nonneg (width := none) trivial hD q
  let S := V * M * ∑' n : ℕ, ((n : ℝ)+1) * (1/2 : ℝ)^n
  have hS : 0 ≤ S := mul_nonneg (mul_nonneg hV hM) (tsum_nonneg fun _ => by positivity)
  have htwo := rareReturn_count_width_compositions W J K Wc Jc hWc hJc hc hsym hV hM hn
    (rareReturn_totalRadial_weight_slices T hscreen hD hcut hq)
  have htot (u : collisionCoreSubmodule x) :
      totalAction g T B u = (-(1/4 : ℂ)) • (L (K u) + K (Lc u)) := by
    have h₁ : L (K₀ u) = L (K u) := by rw [hP]; exact (rareReturn_total_radial_right_low T B _).symm
    have h₂ : Pc (Lc u) = Lc u := Subtype.ext (rareReturn_total_radial_left_low T B u)
    change (-(1/4 : ℂ)) • (L (K₀ u) + collisionColumn g L (fun _ h => LowerClock.totalRadial_core T B h) u) = _
    have he : collisionColumn g L (fun _ h => LowerClock.totalRadial_core T B h) u = K₀ (Lc u) :=
      graphUnique (collisionColumn_graph g L _ u) (lowerClock_coreK_graph g (Lc u))
    rw [he, h₁, show K (Lc u) = K₀ (Pc (Lc u)) from rfl, h₂]
  refine ⟨S, hS, fun u => ?_⟩
  have hu : W (totalAction g T B u) - totalAction g T B (Wc u) =
      (-(1/4 : ℂ)) • (J (K u) + K (Jc u)) := by
    rw [htot, htot, map_smul, ← smul_sub, map_add, hc (Lc u), ← hc u]
    change (-(1/4 : ℂ)) •
      (W (L (K u)) + K (Wc (Lc u)) - (L (W (K u)) + K (Lc (Wc u)))) =
      (-(1/4 : ℂ)) • ((W (L (K u)) - L (W (K u))) + K (Wc (Lc u) - Lc (Wc u)))
    rw [map_sub]
    congr 1
    abel
  change ‖W (totalAction g T B u) - totalAction g T B (Wc u)‖ ≤ _
  rw [hu, norm_smul]
  obtain ⟨h₁, h₂⟩ := htwo u
  have hh : ‖(-(1/4 : ℂ))‖ ≤ (1/2 : ℝ) := by
    rw [norm_neg, norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  calc
    _ ≤ (1/2 : ℝ) * (‖J (K u)‖ + ‖K (Jc u)‖) :=
      mul_le_mul hh (norm_add_le _ _) (norm_nonneg _) (by norm_num)
    _ ≤ (1/2 : ℝ) * (S * ‖W u‖ + S * ‖W u‖) :=
      mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (by norm_num)
    _ = _ := by ring

end QG.Scalar.Fields
