import QG.Scalar.Fields.Slices.ADMFrameEquation
import QG.Scalar.Fields.Peierls.WaitWaveCoefficients
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Linear lower coefficients and exact scalar forcing in ADM wave coordinates. -/

noncomputable section

open Matrix Set
open scoped Matrix ContDiff

namespace QG.Scalar.Fields

open ScalarModel

private def waveNormal : ADMFirstOrderState →ₗ[ℝ] ℝ := LinearMap.fst ℝ _ _

private def waveSpatial (j : Axis) : ADMFirstOrderState →ₗ[ℝ] ℝ :=
  (LinearMap.proj j).comp ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))

private def waveCoordinateDerivative (N : ℝ) (V : Axis → ℝ) :
    Index → ADMFirstOrderState →ₗ[ℝ] ℝ :=
  Fin.cases (N • waveNormal + ∑ j, V j • waveSpatial j) waveSpatial

/-- Lower part of the scalar wave as a linear map on the raw ADM state. -/
def admScalarLower (g : Metric4) (N : Function4) (V : Four → Axis → ℝ) (p : Four) :
    ADMFirstOrderState →ₗ[ℝ] ADMFirstOrderState :=
  let Γ := ∑ i : Index, ∑ j : Index, (g p)⁻¹ i j •
    (∑ k : Index, connection g p k i j • waveCoordinateDerivative (N p) (V p) k)
  let normal := (-N p) • Γ - (N p)⁻¹ •
    (admNormalD V N p • waveNormal + ∑ k, admNormalD V (fun q => V q k) p • waveSpatial k)
  let spatial := LinearMap.pi fun i : Axis =>
    d4 N i.succ p • waveNormal + ∑ k, d4 (fun q => V q k) i.succ p • waveSpatial k
  normal.prod (spatial.prod (N p • waveNormal))

private theorem waveCoordinateDerivative_state {N u : Function4} {V : Four → Axis → ℝ}
    {p : Four} (hN : N p ≠ 0) (k : Index) :
    waveCoordinateDerivative (N p) (V p) k (admScalarWaveState N V u p) = d4 u k p := by
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [waveCoordinateDerivative, Fin.cases_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, smul_eq_mul, waveNormal, waveSpatial, LinearMap.fst_apply,
      LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.proj_apply, admScalarWaveState,
      admUnitNormalD]
    rw [mul_div_cancel₀ _ hN]
    unfold admNormalD
    ring
  · rfl

theorem admScalarLower_state {g : Metric4} {N u : Function4} {V : Four → Axis → ℝ}
    {p : Four} (hN : N p ≠ 0) :
    admScalarLower g N V p (admScalarWaveState N V u p) =
      (-N p * waveConnectionTerm g u p -
          (admNormalD V N p * admUnitNormalD N V u p +
            ∑ k, admNormalD V (fun q => V q k) p * d4 u k.succ p) / N p,
        fun i => d4 N i.succ p * admUnitNormalD N V u p +
          ∑ k, d4 (fun q => V q k) i.succ p * d4 u k.succ p,
        N p * admUnitNormalD N V u p) := by
  simp only [admScalarLower, LinearMap.prod_apply, Function.prod_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply, smul_eq_mul,
    waveNormal, waveSpatial, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply, admScalarWaveState,
    waveConnectionTerm, div_eq_inv_mul]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · have hd (k : Index) :
        waveCoordinateDerivative (N p) (V p) k
          (admUnitNormalD N V u p, fun j => d4 u j.succ p, u p) = d4 u k p :=
        waveCoordinateDerivative_state hN k
    simp only [hd]
  · funext j
    simp [LinearMap.pi_apply, LinearMap.sum_apply]

theorem admScalarLower_apply (g : Metric4) (N : Function4) (V : Four → Axis → ℝ)
    (p : Four) (U : ADMFirstOrderState) :
    let d := fun k => waveCoordinateDerivative (N p) (V p) k U
    let C := ∑ i : Index, ∑ j : Index, (g p)⁻¹ i j * ∑ k : Index, connection g p k i j * d k
    admScalarLower g N V p U =
      (-N p * C - (admNormalD V N p * U.1 +
        ∑ k, admNormalD V (fun q => V q k) p * U.2.1 k) / N p,
        fun i => d4 N i.succ p * U.1 + ∑ k, d4 (fun q => V q k) i.succ p * U.2.1 k,
        N p * U.1) := by
  simp only [admScalarLower, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply,
    smul_eq_mul, waveNormal, waveSpatial, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, LinearMap.proj_apply, div_eq_inv_mul]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext j
  simp [LinearMap.pi_apply, LinearMap.sum_apply]

private theorem scalarWave_d4_smooth {f : Function4} (hf : ContDiff ℝ ∞ f) (i : Index) :
    ContDiff ℝ ∞ (d4 f i) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem admScalarLower_smooth {g : Metric4} {N : Function4} {V : Four → Axis → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (fun p => g p i j)) (hdet : ∀ p, (g p).det ≠ 0)
    (hN : ContDiff ℝ ∞ N) (hn : ∀ p, N p ≠ 0)
    (hV : ∀ k, ContDiff ℝ ∞ (fun p => V p k)) {U : Four → ADMFirstOrderState}
    (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (fun p => admScalarLower g N V p (U p)) := by
  have hW (j : Axis) : ContDiff ℝ ∞ (fun p => (U p).2.1 j) :=
    (contDiff_apply ℝ ℝ j).comp hU.snd.fst
  have hD (k : Index) : ContDiff ℝ ∞ (fun p => waveCoordinateDerivative (N p) (V p) k (U p)) := by
    refine Fin.cases ?_ (fun j => hW j) k
    simp only [waveCoordinateDerivative, Fin.cases_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, smul_eq_mul, waveNormal, waveSpatial, LinearMap.fst_apply,
      LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.proj_apply]
    exact (hN.mul hU.fst).add (ContDiff.sum fun j _ => (hV j).mul (hW j))
  have hG (i j : Index) : ContDiff ℝ ∞ (fun p => (g p)⁻¹ i j) :=
    contDiffOn_univ.mp (inv_contDiffOn_entries (fun a b => (hg a b).contDiffOn)
      (fun p _ => hdet p) i j)
  have hΓ (k i j : Index) : ContDiff ℝ ∞ (fun p => connection g p k i j) :=
    contDiffOn_univ.mp (contDiffOn_connection_entries isOpen_univ
      (fun a b => (hg a b).contDiffOn) (fun p _ => hdet p) k i j)
  have hC : ContDiff ℝ ∞ (fun p => ∑ i : Index, ∑ j : Index, (g p)⁻¹ i j *
      ∑ k : Index, connection g p k i j * waveCoordinateDerivative (N p) (V p) k (U p)) :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (hG i j).mul (ContDiff.sum fun k _ => (hΓ k i j).mul (hD k))
  have hNormal {f : Function4} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (admNormalD V f) :=
    (scalarWave_d4_smooth hf 0).sub
      (ContDiff.sum fun k _ => (hV k).mul (scalarWave_d4_smooth hf k.succ))
  have hL : ContDiff ℝ ∞ (fun p => admNormalD V N p * (U p).1 +
      ∑ k : Axis, admNormalD V (fun q => V q k) p * (U p).2.1 k) :=
    ((hNormal hN).mul hU.fst).add
    (ContDiff.sum fun k _ => (hNormal (hV k)).mul (hW k))
  simp only [admScalarLower_apply]
  exact ((hN.neg.mul hC).sub (hL.div hN hn)).prodMk
    ((contDiff_pi.mpr fun (i : Axis) =>
      ((scalarWave_d4_smooth hN i.succ).mul hU.fst).add
        (ContDiff.sum fun k _ => (scalarWave_d4_smooth (hV k) i.succ).mul (hW k))).prodMk
      (hN.mul hU.fst))

/-- The raw source contributes only to the normal derivative equation. -/
def admScalarForcing (N F : ℝ) : ADMFirstOrderState := (-N * F, 0, 0)

/-- The exact first-order equation separated into a linear lower part and the wave forcing. -/
theorem admScalarWaveState_equation_lower {h : Four → Mat3} {V : Four → Axis → ℝ} {N u : Function4}
    (hh : ∀ p, (h p).PosDef) (hV : ∀ i, ContDiff ℝ 1 (fun p => V p i))
    (hNc : ContDiff ℝ 1 N) (hN : ∀ p, 0 < N p) (hu : ContDiff ℝ 2 u) (p : Four) :
    let g : Metric4 := fun q => assemble (h q) (N q) (V q)
    let U := admScalarWaveState N V u
    admWaveStateD U 0 p +
        ∑ k : Axis, admWaveSymbol (h p) (N p) (V p) (fun j => axis k j)
          (admWaveStateD U k.succ p) =
      admScalarLower g N V p (U p) + admScalarForcing (N p) (box g u p) := by
  intro g U
  rw [admScalarWaveState_equation hh hV hNc hN hu p, admScalarLower_state (hN p).ne']
  apply Prod.ext
  · simp only [Prod.fst_add, admScalarForcing]
    ring
  · simp [admScalarForcing]

private def admUnframeMap (R : Mat3) : (ADMWaveSlot → ℝ) →ₗ[ℝ] ADMFirstOrderState :=
  (LinearMap.proj (some none)).prod
    (((R⁻¹).toLin'.comp (LinearMap.pi fun j : Axis => LinearMap.proj (some (some j)))).prod
      (LinearMap.proj none))

@[simp]
private theorem admUnframeMap_apply (R : Mat3) (z : ADMWaveSlot → ℝ) :
    admUnframeMap R z = admUnframeState R z := by
  rfl

private def admFrameDerivativeMap (R : Four → Mat3) (i : Index) (p : Four) :
    ADMFirstOrderState →ₗ[ℝ] ADMWaveSlot → ℝ :=
  LinearMap.pi fun j => match j with
    | some (some j) => ∑ k, d4 (fun q => R q j k) i p • waveSpatial k
    | _ => 0

@[simp]
private theorem admFrameDerivativeMap_apply (R : Four → Mat3) (i : Index) (p : Four)
    (U : ADMFirstOrderState) : admFrameDerivativeMap R i p U = admFrameDerivative R i p U := by
  funext j
  rcases j with _ | (_ | j) <;>
    simp [admFrameDerivativeMap, admFrameDerivative, waveSpatial, LinearMap.sum_apply]

private def admFrameLowerMap (g : Metric4) (R : Four → Mat3)
    (N : Function4) (V : Four → Axis → ℝ) (p : Four) :
    (ADMWaveSlot → ℝ) →ₗ[ℝ] ADMWaveSlot → ℝ :=
  let A (k : Axis) := admFramePrincipal (R p) (N p) (V p) (fun j => axis k j)
  (((admFrameMap (R p)).comp (admScalarLower g N V p) + admFrameDerivativeMap R 0 p) +
    ∑ k : Axis, (A k).toLin'.comp (admFrameDerivativeMap R k.succ p)).comp (admUnframeMap (R p))

/-- The lower matrix in symmetric ADM coordinates, including the derivative
of the variable spatial frame. -/
def admFrameLower (g : Metric4) (R : Four → Mat3)
    (N : Function4) (V : Four → Axis → ℝ) (p : Four) :
    Matrix ADMWaveSlot ADMWaveSlot ℝ :=
  LinearMap.toMatrix' (admFrameLowerMap g R N V p)

theorem admFrameLower_mulVec (g : Metric4) (R : Four → Mat3)
    (N : Function4) (V : Four → Axis → ℝ) (p : Four) (z : ADMWaveSlot → ℝ) :
    let U := admUnframeState (R p) z
    let A (k : Axis) := admFramePrincipal (R p) (N p) (V p) (fun j => axis k j)
    admFrameLower g R N V p *ᵥ z =
      admFrameState (R p) (admScalarLower g N V p U) + admFrameDerivative R 0 p U +
        ∑ k : Axis, A k *ᵥ admFrameDerivative R k.succ p U := by
  simp [admFrameLower, LinearMap.toMatrix'_mulVec, admFrameLowerMap,
    Matrix.toLin'_apply]

theorem admFrameLower_apply (g : Metric4) (R : Four → Mat3)
    (N : Function4) (V : Four → Axis → ℝ) (p : Four) (i j : ADMWaveSlot) :
    let U := admUnframeState (R p) (Pi.single j 1)
    let A (k : Axis) := admFramePrincipal (R p) (N p) (V p) (fun j => axis k j)
    admFrameLower g R N V p i j =
      admFrameState (R p) (admScalarLower g N V p U) i + admFrameDerivative R 0 p U i +
        ∑ k : Axis, (A k *ᵥ admFrameDerivative R k.succ p U) i := by
  simp [admFrameLower, LinearMap.toMatrix'_apply, admFrameLowerMap, Matrix.toLin'_apply, Finset.sum_apply]

private theorem admFrameState_smooth {R : Four → Mat3} {U : Four → ADMFirstOrderState}
    (hR : ∀ a b, ContDiff ℝ ∞ (fun p => R p a b)) (hU : ContDiff ℝ ∞ U) (i : ADMWaveSlot) :
    ContDiff ℝ ∞ (fun p => admFrameState (R p) (U p) i) := by
  rcases i with _ | (_ | i)
  · exact hU.snd.snd
  · exact hU.fst
  · change ContDiff ℝ ∞ (fun p => ∑ k : Axis, R p i k * (U p).2.1 k)
    exact ContDiff.sum fun k _ => (hR i k).mul ((contDiff_apply ℝ ℝ k).comp hU.snd.fst)

private theorem admFrameDerivative_smooth {R : Four → Mat3} {U : Four → ADMFirstOrderState}
    (hR : ∀ a b, ContDiff ℝ ∞ (fun p => R p a b)) (hU : ContDiff ℝ ∞ U) (d : Index)
    (i : ADMWaveSlot) : ContDiff ℝ ∞ (fun p => admFrameDerivative R d p (U p) i) := by
  rcases i with _ | (_ | i)
  · exact contDiff_const
  · exact contDiff_const
  · exact ContDiff.sum fun k _ =>
      (scalarWave_d4_smooth (hR i k) d).mul ((contDiff_apply ℝ ℝ k).comp hU.snd.fst)

theorem admFrameLower_smooth {g : Metric4} {R : Four → Mat3} {N : Function4}
    {V : Four → Axis → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (fun p => g p i j)) (hdet : ∀ p, (g p).det ≠ 0)
    (hR : ∀ a b, ContDiff ℝ ∞ (fun p => R p a b)) (hRd : ∀ p, (R p).det ≠ 0)
    (hN : ContDiff ℝ ∞ N) (hn : ∀ p, N p ≠ 0) (hV : ∀ k, ContDiff ℝ ∞ (fun p => V p k))
    (i j : ADMWaveSlot) : ContDiff ℝ ∞ (fun p => admFrameLower g R N V p i j) := by
  let Z : ADMWaveSlot → ℝ := Pi.single j 1
  let U (p : Four) := admUnframeState (R p) Z
  have hInv (a b : Axis) : ContDiff ℝ ∞ (fun p => (R p)⁻¹ a b) :=
    contDiffOn_univ.mp (inv_contDiffOn_entries (fun a b => (hR a b).contDiffOn)
      (fun p _ => hRd p) a b)
  have hUs : ContDiff ℝ ∞ U := by
    refine contDiff_const.prodMk ((contDiff_pi.mpr fun a => ?_).prodMk contDiff_const)
    change ContDiff ℝ ∞ (fun p => ∑ b : Axis, (R p)⁻¹ a b * Z (some (some b)))
    exact ContDiff.sum fun b _ => (hInv a b).mul contDiff_const
  have hB := admFrameState_smooth hR (admScalarLower_smooth hg hdet hN hn hV hUs) i
  have hD (k : Index) (l : ADMWaveSlot) := admFrameDerivative_smooth hR hUs k l
  have hA (k : Axis) (l : ADMWaveSlot) :
      ContDiff ℝ ∞ (fun p => admFramePrincipal (R p) (N p) (V p) (fun a => axis k a) i l) :=
    contDiffOn_univ.mp (admFramePrincipal_contDiffOn (fun a b => (hR a b).contDiffOn)
      hN.contDiffOn (fun k => (hV k).contDiffOn) (fun a => axis k a) i l)
  simp only [admFrameLower_apply, mulVec, dotProduct]
  exact (hB.add (hD 0 i)).add (ContDiff.sum fun k _ => ContDiff.sum fun l _ =>
    (hA k l).mul (hD k.succ l))

/-- The physically supported scalar forcing in symmetric coordinates. -/
def admFrameForcing (N F : ℝ) : ADMWaveSlot → ℝ
  | some none => -N * F
  | _ => 0

theorem admFrameState_forcing (R : Mat3) (N F : ℝ) :
    admFrameState R (admScalarForcing N F) = admFrameForcing N F := by
  funext i
  rcases i with _ | (_ | i) <;> simp [admFrameState, admScalarForcing, admFrameForcing]

theorem admFrameLower_equation_iff {h : Mat3} {g : Metric4} {R : Four → Mat3}
    {N : Function4} {V : Four → Axis → ℝ} {U : Four → ADMFirstOrderState}
    {p : Four} (hR : (R p)ᵀ * R p = h⁻¹) (hdet : IsUnit (R p).det)
    (hRd : ∀ j k, DifferentiableAt ℝ (fun q => R q j k) p)
    (hU : ∀ j, DifferentiableAt ℝ (fun q => (U q).2.1 j) p) (F : ℝ) :
    let A (k : Axis) := admFramePrincipal (R p) (N p) (V p) (fun j => axis k j)
    (admFrameStateD R U 0 p + (∑ k : Axis, A k *ᵥ admFrameStateD R U k.succ p) =
      admFrameLower g R N V p *ᵥ admFrameState (R p) (U p) + admFrameForcing (N p) F) ↔
    admWaveStateD U 0 p + ∑ k : Axis, admWaveSymbol h (N p) (V p) (fun j => axis k j)
      (admWaveStateD U k.succ p) =
      admScalarLower g N V p (U p) + admScalarForcing (N p) F := by
  intro A
  have h := admFrameState_equation_iff hR hdet hRd hU (N p) (V p)
    (admScalarLower g N V p (U p) + admScalarForcing (N p) F)
  have hB (Y Z : ADMFirstOrderState) :
      admFrameState (R p) (Y + Z) = admFrameState (R p) Y + admFrameState (R p) Z :=
    (admFrameMap (R p)).map_add Y Z
  rw [admFrameLower_mulVec, admUnframeState_frame hdet, ← admFrameState_forcing (R p)]
  dsimp only at h
  rw [hB] at h
  convert h using 2
  abel

/-- Exact framed scalar ADM equation with the covariant scalar forcing. -/
theorem admFramedScalarWave_equation {h R : Four → Mat3} {V : Four → Axis → ℝ} {N u : Function4}
    (hh : ∀ p, (h p).PosDef) (hV : ∀ i, ContDiff ℝ 1 (fun p => V p i))
    (hNc : ContDiff ℝ 1 N) (hN : ∀ p, 0 < N p) (hu : ContDiff ℝ 2 u)
    (p : Four) (hR : (R p)ᵀ * R p = (h p)⁻¹) (hdet : IsUnit (R p).det)
    (hRd : ∀ j k, DifferentiableAt ℝ (fun q => R q j k) p) :
    let g : Metric4 := fun q => assemble (h q) (N q) (V q)
    let U := admScalarWaveState N V u
    let A (k : Axis) := admFramePrincipal (R p) (N p) (V p) (fun j => axis k j)
    admFrameStateD R U 0 p + (∑ k : Axis, A k *ᵥ admFrameStateD R U k.succ p) =
      admFrameLower g R N V p *ᵥ admFrameState (R p) (U p) + admFrameForcing (N p) (box g u p) := by
  intro g U A
  have hUd (j : Axis) : DifferentiableAt ℝ (fun q => (U q).2.1 j) p :=
    (QG.Scalar.Geometry.Gauge.d4_smooth hu j.succ).differentiable one_ne_zero p
  have he := admFrameState_equation hR hRd hUd (N p) (V p)
    (admScalarLower g N V p (U p) + admScalarForcing (N p) (box g u p))
    (admScalarWaveState_equation_lower hh hV hNc hN hu p)
  have hadd (Y Z : ADMFirstOrderState) :
      admFrameState (R p) (Y + Z) = admFrameState (R p) Y + admFrameState (R p) Z :=
    (admFrameMap (R p)).map_add Y Z
  rw [admFrameLower_mulVec, admUnframeState_frame hdet, ← admFrameState_forcing (R p)]
  dsimp only at he
  rw [hadd] at he
  rw [he]
  abel

theorem admFramedScalarWave_equation_iff {h R : Four → Mat3} {V : Four → Axis → ℝ}
    {N u : Function4}
    (hh : ∀ p, (h p).PosDef) (hV : ∀ i, ContDiff ℝ 1 (fun p => V p i))
    (hNc : ContDiff ℝ 1 N) (hN : ∀ p, 0 < N p) (hu : ContDiff ℝ 2 u)
    (p : Four) (hR : (R p)ᵀ * R p = (h p)⁻¹) (hdet : IsUnit (R p).det)
    (hRd : ∀ j k, DifferentiableAt ℝ (fun q => R q j k) p) (F : ℝ) :
    let g : Metric4 := fun q => assemble (h q) (N q) (V q)
    let U := admScalarWaveState N V u
    let A (k : Axis) := admFramePrincipal (R p) (N p) (V p) (fun j => axis k j)
    (admFrameStateD R U 0 p + (∑ k : Axis, A k *ᵥ admFrameStateD R U k.succ p) =
      admFrameLower g R N V p *ᵥ admFrameState (R p) (U p) + admFrameForcing (N p) F) ↔
    box g u p = F := by
  intro g U A
  have he := admFramedScalarWave_equation hh hV hNc hN hu p hR hdet hRd
  dsimp only at he
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hf := add_left_cancel (he.symm.trans h)
    exact mul_left_cancel₀ (neg_ne_zero.mpr (hN p).ne') (congrFun hf (some none))
  · rw [h] at he
    exact he

end QG.Scalar.Fields
