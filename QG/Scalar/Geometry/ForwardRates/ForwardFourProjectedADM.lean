import QG.Scalar.Geometry.ForwardRates.ForwardFourTensorProjection
import QG.Scalar.Geometry.ForwardRates.ForwardFourWeights

/-! Assembly of the completed projected ADM rows from the remaining
tensor momentum input, on the common comparison sets. -/

noncomputable section
open Set Metric MeasureTheory Matrix ContinuousLinearMap
open scoped ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

private abbrev SpatialL2 := Lp ℝ 2 (volume : Measure Space3)
/-- The energy-normalized commuted tensor momentum rate before projection. -/
def tensorMomentumADMWord (y : Amp) (a : Aux) (l : List Axis) (x : Space3) : Mat3 :=
  Matrix.of fun p q => units.kappa * spatialDerivative (fun v =>
    (Hamiltonian.generator units (Energy.data y) (Energy.potentials a) (1 + a.2.1) a.2.2 v).momentum p q) l x

/-- The energy-normalized commuted tensor configuration-gradient rate before projection. -/
def tensorMetricADMWord (y : Amp) (a : Aux) (k : Axis) (l : List Axis) (x : Space3) : Mat3 :=
  Matrix.of fun p q => units.kappa⁻¹ * spatialDerivative (partialD (fun v =>
    (Hamiltonian.generator units (Energy.data y) (Energy.potentials a) (1 + a.2.1) a.2.2 v).metric p q) k) l x

/-- Readout of the native physical generator on ordered spatial derivatives. -/
def NativeADMRows {m : ℕ} (F : RadialEnergySlot m → SpatialL2) (y : Amp) (a : Aux) : Prop :=
  ∀ l : Σ j : Fin (m+1), Fin j.val → Axis,
    (∀ k, ⇑(F ((l,sc),k)) =ᵐ[volume] spatialDerivative
      (scalarADMRow units y a k) (List.ofFn l.2)) ∧
    (let V := tensorMomentumADMWord y a (List.ofFn l.2)
     ∃ hV : ∀ p q, MemLp (fun x => V x p q) 2 volume,
       ∀ p q, F ((l,tt p q),none) = spatialTT.starProjection (spatialTensorL2 V hV) (p,q)) ∧
    (∀ k,
      let V := tensorMetricADMWord y a k (List.ofFn l.2)
      ∃ hV : ∀ p q, MemLp (fun x => V x p q) 2 volume,
        ∀ p q, F ((l,tt p q),some k) = spatialTT.starProjection (spatialTensorL2 V hV) (p,q))

/-- The same spatial word included into a higher energy slot. -/
def radialEnergySlotInclude {m n : ℕ} (h : m ≤ n) (i : RadialEnergySlot m) : RadialEnergySlot n :=
  ((⟨i.1.1.1.castLE (Nat.succ_le_succ h),i.1.1.2⟩,i.1.2),i.2)

/-- Restrict the native readout to the lower ordered words. -/
theorem NativeADMRows.restrict {m n : ℕ} {F : RadialEnergySlot n → SpatialL2} {y : Amp} {b : Aux}
    (hF : NativeADMRows F y b) (h : m ≤ n) :
    NativeADMRows (F ∘ radialEnergySlotInclude h) y b := by
  intro l
  exact hF ⟨l.1.castLE (Nat.succ_le_succ h),l.2⟩

theorem NativeADMRows.unique {m : ℕ} {F G : RadialEnergySlot m → SpatialL2} {y : Amp} {b : Aux}
    (hF : NativeADMRows F y b) (hG : NativeADMRows G y b) : F = G := by
  funext i
  rcases i with ⟨⟨l,⟨i,j⟩ | ⟨⟩⟩,k⟩
  · cases k with
    | none =>
      obtain ⟨_,hV⟩ := (hF l).2.1
      obtain ⟨_,hW⟩ := (hG l).2.1
      exact (hV i j).trans (hW i j).symm
    | some k =>
      obtain ⟨_,hV⟩ := (hF l).2.2 k
      obtain ⟨_,hW⟩ := (hG l).2.2 k
      exact (hV i j).trans (hW i j).symm
  · exact Lp.ext (((hF l).1 k).trans ((hG l).1 k).symm)

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

/-- Assemble the physical energy slots from the scalar and unprojected tensor representatives. -/
theorem native_adm_rows_uniform
    {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n m : ℕ} {r : ℝ}
    {S : ι → Set X} {Y : ι → X → Amp} {A : ι → X → Aux}
    (hScalar : ∀ k : Option Axis, ∀ l : List Axis, l.length ≤ m →
      HasUniformLpRepresentative n (ball 0 r) S 2
        (fun t z => spatialDerivative (scalarADMRow units (Y t z) (A t z) k) l))
    (hMomentum : ∀ l : List Axis, l.length ≤ m → ∀ p q,
      HasUniformLpRepresentative n (ball 0 r) S 2
        (fun t z x => tensorMomentumADMWord (Y t z) (A t z) l x p q))
    (hMetric : ∀ k : Axis, ∀ l : List Axis, l.length ≤ m → ∀ p q,
      HasUniformLpRepresentative n (ball 0 r) S 2
        (fun t z x => tensorMetricADMWord (Y t z) (A t z) k l x p q)) :
    ∃ F : ι → X → RadialEnergySlot m → SpatialL2,
      UniformFrechetBounds n (ball 0 r) F ∧
      ∀ t z, z ∈ S t → NativeADMRows (F t z) (Y t z) (A t z) := by
  let Word := Σ j : Fin (m+1), Fin j.val → Axis
  have hLen (l : Word) : (List.ofFn l.2).length ≤ m := by
    simpa only [List.length_ofFn] using Nat.le_of_lt_succ l.1.isLt
  have hSc (k : Option Axis) (l : Word) := hScalar k _ (hLen l)
  have hMt (l : Word) := uniform_spatialTT_projection isOpen_ball.uniqueDiffOn (hMomentum _ (hLen l))
  have hGr (k : Axis) (l : Word) :=
    uniform_spatialTT_projection isOpen_ball.uniqueDiffOn (hMetric k _ (hLen l))
  choose Fsc hScB hScE using hSc
  choose Fmt hMtB hMtE using hMt
  choose Fgr hGrB hGrE using hGr
  let F (t : ι) (z : X) (i : RadialEnergySlot m) : SpatialL2 :=
    match i.1.2, i.2 with
    | .inr _,k => Fsc k i.1.1 t z
    | .inl (p,q),none => Fmt i.1.1 t z (p,q)
    | .inl (p,q),some k => Fgr k i.1.1 t z (p,q)
  refine ⟨F, ?_, fun t z hz l => ?_⟩
  · apply UniformFrechetBounds.pi (hU := isOpen_ball.uniqueDiffOn)
    intro i
    rcases i with ⟨⟨l,⟨p,q⟩ | ⟨⟩⟩,k⟩
    · cases k with
      | none =>
        exact (hMtB l).clm isOpen_ball.uniqueDiffOn (PiLp.proj 2 _ (p,q))
      | some k =>
        exact (hGrB k l).clm isOpen_ball.uniqueDiffOn (PiLp.proj 2 _ (p,q))
    · exact hScB k l
  · refine ⟨fun k => hScE k l t z hz, ?_, fun k => ?_⟩
    · obtain ⟨hX,hF⟩ := hMtE l t z hz
      exact ⟨hX,fun p q => congrArg (fun f : TensorL2 => f (p,q)) hF⟩
    · obtain ⟨hX,hF⟩ := hGrE k l t z hz
      exact ⟨hX,fun p q => congrArg (fun f : TensorL2 => f (p,q)) hF⟩

/-- The scalar and configuration-gradient rows and the spatial TT
projections assemble into the physical ordered row space once an ambient
tensor momentum representative is available. All maps are defined on the
order-four completed ball. The physical readouts hold on the comparison
set, with the same spatial Lebesgue law and compact-date bounds. -/
theorem continuation_phaseFour_projectedADM_uniform_of_momentum
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {Y : K → StrongPhaseFourParameter → Amp} {S : K → Set StrongPhaseFourParameter}
    (hy : ∀ t z, z ∈ S t → SmoothEnergy (Y t z))
    (he : ∀ t z, z ∈ S t → coordinates 4 (A.y t) + z.1 = coordinates 4 (Y t z))
    (hb : ∀ t z, z ∈ S t → PhaseFourSmoothAuxiliary z) (n : ℕ) (r : ℝ)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hDet : ∀ t z, z ∈ S t → ∀ x,
      m ≤ (baseDensityValues units (Y t z) (phaseFourAuxiliary (A.a t) z) x).metric.det ∧
      (baseDensityValues units (Y t z) (phaseFourAuxiliary (A.a t) z) x).metric.det ≤ M)
    (hMom : ∀ (l : List Axis), l.length ≤ 3 → ∀ p q,
      HasUniformLpRepresentative n (ball 0 r) S 2 (fun t z x =>
        tensorMomentumADMWord (Y t z) (phaseFourAuxiliary (A.a t) z) l x p q)) :
    ∃ F : K → StrongPhaseFourParameter → RadialEnergySlot 3 → SpatialL2,
      UniformFrechetBounds n (ball 0 r) F ∧
      ∀ t z, z ∈ S t → NativeADMRows (F t z) (Y t z) (phaseFourAuxiliary (A.a t) z) := by
  let _ : Fact (UniqueDiffOn ℝ (ball (0 : StrongPhaseFourParameter) r)) := ⟨isOpen_ball.uniqueDiffOn⟩
  apply native_adm_rows_uniform
    (continuation_phaseFour_scalarADM_uniform A hK hy he hb n r hm hM hDet) hMom
  intro k l hl p q
  have h := continuation_phaseFour_metricADM_uniform A hK hy he hb n r hm hM hDet p q k l hl
  exact (h.const_smul units.kappa⁻¹).congr_on (fun _ _ _ => rfl)

end QG.Scalar.Geometry.Dirichlet
