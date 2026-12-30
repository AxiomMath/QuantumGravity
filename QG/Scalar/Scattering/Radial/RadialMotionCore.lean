import QG.Scalar.Scattering.Radial.RadialMotion
import QG.Scalar.Scattering.UpperClock.Operators.FittedRoundedSymmetry
import QG.Scalar.Scattering.PhaseSpace.CollisionBoostCore
import QG.Scalar.Fields.Occupation.LocalizerSum
import QG.Spectral.Translations

/-! A common real action on the collision core. This covers the
antiunitary mate as well as the complex-linear symmetries. -/

noncomputable section
open Set MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate
namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Recognition QG.Spectral Canonical
open private realUnitary realMate energyEvent_equivariant
  from QG.Scalar.Scattering.UpperClock.Operators.FittedRoundedSymmetry
open private shellMask_spatiallyEquivariant from QG.Scalar.Scattering.Reserves.PhysicalFibreFreeSymmetry

variable {c : Constants} (S : RadialMotion) (x : Realized c)

def realAction : x.H.E ≃ₗᵢ[ℝ] x.H.E :=
  match S with
  | .sign => realUnitary x.θ.boundary.symmetry.sign
  | .mate => realMate x.θ.boundary.symmetry
  | .spatial y => realUnitary (translations x.F.charge c.hbar (0,y))
  | .rotate A _ => realUnitary (x.F.boost A)

theorem realAction_apply (u : x.H.E) : S.realAction x u = S.act x u := by
  cases S <;> rfl

theorem continuous_act : Continuous (S.act x) := by
  rw [← funext (S.realAction_apply x)]
  exact (S.realAction x).continuous

theorem act_surjective : Function.Surjective (S.act x) := by
  rw [← funext (S.realAction_apply x)]
  exact (S.realAction x).surjective

theorem act_add (u v : x.H.E) : S.act x (u + v) = S.act x u + S.act x v := by
  rw [← funext (S.realAction_apply x),map_add]

theorem act_sub (u v : x.H.E) : S.act x (u - v) = S.act x u - S.act x v := by
  rw [← funext (S.realAction_apply x),map_sub]

theorem act_sum {ι : Type*} (s : Finset ι) (f : ι → x.H.E) :
    S.act x (∑ i ∈ s, f i) = ∑ i ∈ s, S.act x (f i) := by
  rw [← funext (S.realAction_apply x),map_sum]

theorem inner_act (u v : x.H.E) :
    ⟪S.act x u,S.act x v⟫_ℂ = S.scalar ⟪u,v⟫_ℂ := by
  cases S with
  | sign => exact x.θ.boundary.symmetry.sign.inner_map_map u v
  | mate => exact x.θ.boundary.symmetry.anti u v
  | spatial y => exact (translations x.F.charge c.hbar (0,y)).inner_map_map u v
  | rotate A _ => exact (x.F.boost A).inner_map_map u v

theorem scalar_real (r : ℝ) : S.scalar (r : ℂ) = r := by
  cases S <;> simp [scalar]

theorem scalar_conj (z : ℂ) : S.scalar (conj z) = conj (S.scalar z) := by
  cases S <;> rfl

theorem scalar_sum {ι : Type*} {f : ι → ℂ} {z : ℂ} (h : HasSum f z) :
    HasSum (fun i => S.scalar (f i)) (S.scalar z) :=
  h.map S.scalar (by cases S <;> simp [scalar] <;> fun_prop)

variable {x}

theorem op_commute {T : Op x.H} (hT : CellFrame.spatiallyEquivariant x T) :
    Function.Commute T (S.act x) := by
  cases S with
  | sign => exact fun v => DFunLike.congr_fun hT.2.2.1.eq v
  | mate => exact hT.2.2.2
  | rotate A hA => exact fun v => DFunLike.congr_fun (hT.2.1 A hA).eq v
  | spatial y =>
    let e (z : Space3) := -⟪y,z⟫_ℝ / c.hbar
    have he : Measurable e := by unfold e; fun_prop
    have hχ : character c.hbar (0,y) = wave 1 ∘ (e ∘ Prod.snd) := by
      funext p
      simp [character,wave,e]
    have hm : Measurable (e ∘ (Prod.snd : Four → Space3)) := he.comp measurable_snd
    have hc := Fields.bounded_commutes_of_events (marginal x.F.charge hm).spectral T
      (fun B hB => hT.1 _ (he hB)) (waveBB 1)
    rw [marginalBounded _ hm (waveBB 1)] at hc
    intro v
    change T (x.F.charge.bounded (character c.hbar (0,y)) v) =
      x.F.charge.bounded (character c.hbar (0,y)) (T v)
    rw [hχ]
    exact DFunLike.congr_fun hc.eq v

theorem energy_commute {D : Set ℝ} (hD : MeasurableSet D) :
    Function.Commute (x.F.energy.P D) (S.act x) :=
  S.op_commute (energyEvent_equivariant D hD)

theorem number_commute {D : Set ℝ} (hD : MeasurableSet D) :
    Function.Commute (x.F.number.P D) (S.act x) := by
  let E (n : ℕ) : Set (Shell n) := fun _ => (n : ℝ) ∈ D
  have he (n : ℕ) : MeasurableSet (E n) := measurable_const hD
  have hp (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Shell n) : k ∘ σ ∈ E n ↔ k ∈ E n := Iff.rfl
  have hc : x.F.number.P D = CellRegion.shellSetProjection x E he hp := by
    apply ContinuousLinearMap.ext
    intro v
    apply wave_extensionality x.F
    intro n
    filter_upwards [x.F.count D hD n v, CellRegion.shellSetProjection_wave x E he hp n v]
      with k hk hE
    exact hk.trans hE.symm
  rw [hc]
  exact S.op_commute (shellMask_spatiallyEquivariant x E he hp (fun _ _ _ => Iff.rfl))

theorem energy {D : ℝ} {v : x.H.E} (hv : boundedEnergy x D v) :
    boundedEnergy x D (S.act x v) :=
  (S.energy_commute measurableSet_Iic v).trans (congrArg (S.act x) hv)

theorem count {N : ℕ} {v : x.H.E} (hv : finiteCount x N v) :
    finiteCount x N (S.act x v) :=
  (S.number_commute measurableSet_Iic v).trans (congrArg (S.act x) hv)

/-- Testing against the transformed core suffices for a closed graph.
The two matrices use the same finite count and the same energy. -/
theorem graph_map (G : x.H.E → x.H.E → Prop)
    (hcore : ∀ u ∈ collisionCore x, ∃ y, G u y)
    (hclosed : ∀ u y, G u y ↔ (u,y) ∈ closure {z : x.H.E × x.H.E |
      z.1 ∈ collisionCore x ∧ G z.1 z.2})
    (h : ∀ N D u v y z, boundedEnergy x D u → boundedEnergy x D v →
      finiteCount x N u → finiteCount x N v → G u y → G (S.act x u) z →
      ⟪S.act x v,z⟫_ℂ = S.scalar ⟪v,y⟫_ℂ) :
    ∀ u y, G u y → G (S.act x u) (S.act x y) := by
  let C := {z : x.H.E × x.H.E | z.1 ∈ collisionCore x ∧ G z.1 z.2}
  have hm : MapsTo (Prod.map (S.act x) (S.act x)) C C := by
    rintro ⟨u,y⟩ ⟨⟨N,D,hu,hn⟩,hy⟩
    have hu' : S.act x u ∈ collisionCore x := ⟨N,D,S.energy hu,S.count hn⟩
    obtain ⟨z,hz⟩ := hcore _ hu'
    have he : (fun v => ⟪S.act x v,z⟫_ℂ) = (fun v => ⟪S.act x v,S.act x y⟫_ℂ) := by
      refine Continuous.ext_on (dense_collisionCore x)
        ((S.continuous_act x).inner continuous_const)
        ((S.continuous_act x).inner continuous_const) ?_
      rintro v ⟨M,E,hv,hm⟩
      change ⟪S.act x v,z⟫_ℂ = ⟪S.act x v,S.act x y⟫_ℂ
      rw [inner_act]
      exact h (max N M) (max D E) u v y z
        (boundedEnergy_mono (le_max_left _ _) hu) (boundedEnergy_mono (le_max_right _ _) hv)
        (finiteCount_mono (le_max_left _ _) hn) (finiteCount_mono (le_max_right _ _) hm) hy hz
    have hzy : z = S.act x y := by
      apply ext_inner_left ℂ
      intro v
      obtain ⟨v,rfl⟩ := S.act_surjective x v
      exact congrFun he v
    exact ⟨hu',show G (S.act x u) (S.act x y) from hzy ▸ hz⟩
  intro u y hy
  exact (hclosed _ _).mpr (hm.closure ((S.continuous_act x).prodMap (S.continuous_act x))
    ((hclosed _ _).mp hy))

end QG.Scalar.Scattering.RadialMotion
