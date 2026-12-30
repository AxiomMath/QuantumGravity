import QG.ScalarModel.Newton
import QG.Scalar.Geometry.Spacetime.ShortSignedEntrance

/-! A single short entrance for the seven scalar and tensor Newton trials. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Scalar.Geometry (ShortSignedEntrance shortSignedEntrance energyData_smul xNorm_smul)

variable {c : Constants} {x : Realized c}

/-- The four signed scalar loads, the two scalar references and the tensor
trial, with each probe kept at its prescribed label. -/
def NewtonTrial (p q f : Test) (E : TT) (z h : Label) : Prop :=
  (∃ i j : Bool,
    z = fairSign i • momentumPulse p + fairSign j • momentumPulse q ∧ h = momentumPulse q) ∨
  (∃ j : Bool, z = fairSign j • momentumPulse q ∧ h = momentumPulse q) ∨
  (z = configPulse f ∧ h = ((-E,0),0))

/-- The covariance shear leaves each literal Newton sensor on its ordinary
Weyl line. The tensor label retains the prescribed minus sign. -/
theorem NewtonTrial.commuting {p q f : Test} {E : TT} {z h : Label}
    (hh : NewtonTrial p q f E z h) : commutingShift h = 0 := by
  have hzero (k : Space3) : transform (0 : Space3 → ℝ) k = 0 := by
    have hcoe : (⇑(0 : Test)) = (0 : Space3 → ℝ) := by funext y; simp
    rw [← hcoe, ← Labels.transformSchwartz_apply, map_zero, zero_apply]
  have hMomentum : commutingShift (momentumPulse q) = 0 := by
    funext k a
    rcases a with ij | u
    · simp [momentumPulse, commutingShift, sc, fourierSlice, hzero]
    · cases u
      simp [momentumPulse, commutingShift, sc, fourierSlice, hzero]
  rcases hh with ⟨_,_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,rfl⟩
  · exact hMomentum
  · exact hMomentum
  · funext k a
    rcases a with ij | u
    · simp [commutingShift, sc, fourierSlice, hzero]
    · cases u
      simp [commutingShift, sc, fourierSlice, hzero]

/-- Fix the short signed entrance radius before choosing the common
strength and time neighborhood. The same canonical flow and tangent serve
all seven trials at each setting in the neighborhood. -/
theorem newton_rays_entrance (e : Canonical.Background x) {S : History → Tangent}
    (hTan : Canonical.Linearizes e S) (p q f : Test) (E : TT)
    {δ : ℝ} (hδ : δ ∈ Ioo 0 e.small) :
    ∀ᶠ y : ℝ × ℝ in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
      0 < y.1 ∧ 0 < y.2 ∧ ∀ z h, NewtonTrial p q f E z h →
        ShortSignedEntrance e S (y.1 • z) δ y.2 := by
  let pair (i j : Bool) := fairSign i • momentumPulse p + fairSign j • momentumPulse q
  let ref (j : Bool) := fairSign j • momentumPulse q
  let ChartSmall (v : Label) := smallData x.Q.cutoff.chart.radius v ∧ xNorm 6 (energyData c v) ≤ δ
  have hNear (v : Label) : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), ChartSmall (a • v) := by
    have hLabel : Tendsto (fun a : ℝ => a • v) (𝓝 0) (𝓝 0) :=
      (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ v)
    have hChart := hLabel.eventually (QG.Geometry.smallData_nhds x.Q.cutoff.chart.radii.1)
    have hNorm : ContinuousAt (fun a : ℝ => |a| * xNorm 6 (energyData c v)) 0 :=
      (continuous_abs.mul continuous_const).continuousAt
    have hEnergy := hNorm.eventually_lt_const (show |(0 : ℝ)| * xNorm 6 (energyData c v) < δ by
      simpa only [abs_zero, zero_mul] using hδ.1)
    filter_upwards [hChart,hEnergy] with a hC hE
    refine ⟨hC, ?_⟩
    rw [energyData_smul, xNorm_smul a (Canonical.CarrierLabels.smoothLabels c v 6)]
    exact hE.le
  have hAllPair : ∀ᶠ a : ℝ in 𝓝 0, ∀ i j, ChartSmall (a • pair i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hNear (pair i j)
  have hAllRef : ∀ᶠ a : ℝ in 𝓝 0, ∀ j, ChartSmall (a • ref j) :=
    eventually_all.mpr fun j => hNear (ref j)
  have hStrength : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ ∀ z h, NewtonTrial p q f E z h →
      ChartSmall (a • z) := by
    filter_upwards [self_mem_nhdsWithin, hAllPair.filter_mono nhdsWithin_le_nhds,
      hAllRef.filter_mono nhdsWithin_le_nhds, (hNear (configPulse f)).filter_mono nhdsWithin_le_nhds]
      with a ha hp hq ht
    refine ⟨ha, ?_⟩
    intro z h hz
    rcases hz with ⟨i,j,rfl,_⟩ | ⟨j,rfl,_⟩ | ⟨rfl,_⟩
    · exact hp i j
    · exact hq j
    · exact ht
  have hTime : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t * δ < e.time := by
    have hC : ContinuousAt (fun t : ℝ => t * δ) 0 := (continuous_id.mul continuous_const).continuousAt
    have ht := hC.eventually_lt_const (by simpa only [zero_mul] using e.positive.2.2.1)
    have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    exact hPos.and (ht.filter_mono nhdsWithin_le_nhds)
  filter_upwards [hStrength.prod_mk hTime] with y hy
  refine ⟨hy.1.1, hy.2.1, ?_⟩
  intro z h hTrial
  obtain ⟨hChart, hSize⟩ := hy.1.2 z h hTrial
  exact shortSignedEntrance e hTan hChart hδ.1 hSize hδ.2 hy.2.1.le hy.2.2

end QG.Scalar.Fields
