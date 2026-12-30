import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthCut
import QG.Scalar.Measurements.Stations.AngularModes.StationDegreeList
import QG.Scalar.Measurements.Stations.AngularModes.StationOddSlots

/-! One retained angular vector per port and a smooth radial pair on the
original layer. Passive selection mixes only the radial functions. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations QG.Canonical.StationSources QG.Canonical.StationRows
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private stationMix_inside from QG.Scalar.Measurements.Stations.AngularModes.StationOddSlots

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b C η : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z} {H : Harmonics}
  {I : Band} {q : Finset ℕ} {ι : Type} [Fintype ι] {B : StationAzimuthBasis H}

/-- The retained profiles are fixed before the real coefficients. In
particular every synthesis uses the same inverse on the same columns. -/
def stationAzimuthList (V : Canonical.Null.Inverse H D true C) (I : Band)
    (B : StationAzimuthBasis H) (q : Finset ℕ) (S : ι → Set ℝ) (η : ℝ)
    (f : ι → Bool → Amp) : Prop :=
  ∃ (v : ι → ModeIndex → ℝ) (g : ι → Bool → ℝ → ℝ),
    (∀ i, B.retain (S i) (v i) = v i) ∧
    (∀ i m, m.type ≠ .odd ∨ m.degree ∉ q → v i m = 0) ∧
    (∀ i s, ContDiff ℝ ∞ (g i s) ∧ tsupport (g i s) ⊆ I.range) ∧
    ∀ (a : ι → Bool → ℝ) (h : Amp), (∑ i, ∑ s, a i s • f i s) =ᵐ[volume] h →
      let Y := ∑ i, ∑ s, a i s • stationColumnProfile (v i) (g i s)
      energyDomain true D.B Y ∧ Amplitude (V.f Y) ∧
        axisError b 1 (η * Real.sqrt (∑ i, ∑ s, (a i s)^2)) h (V.f Y)

theorem stationAzimuthList.degree {V : Canonical.Null.Inverse H D true C}
    {S : ι → Set ℝ} {f : ι → Bool → Amp} (h : stationAzimuthList V I B q S η f) :
    stationDegreeList V I q η f := by
  obtain ⟨v,g,_,hodd,hg,hY⟩ := h
  intro a w hw
  let Y := ∑ i, ∑ s, a i s • stationColumnProfile (v i) (g i s)
  obtain ⟨he,ha,hb⟩ := hY a w hw
  refine ⟨Y,he,?_,?_,ha,hb⟩
  · intro m
    have hx := stationMix_inside (fun i => stationMix_inside (hg i) (fun s => a i s * v i m))
      (fun _ => 1)
    have hy : Y m = fun t => ∑ i, (1:ℝ) * ∑ s, (a i s * v i m) * g i s t := by
      funext t
      simp only [Y,stationColumnProfile,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,one_mul,mul_assoc]
    rw [hy]
    exact hx
  · intro m hm
    funext t
    simp [Y,stationColumnProfile,hodd _ m hm]

variable {χ : Test} {P : Prior e χ b H} {N : ℕ} {k : Scale N}

/-- The same angular vectors work on the raw and written lists, even
for an arbitrary orthogonal choice of radial mixing in each band. -/
theorem stationAzimuth_lists (A : Slots P k) (θ : P.box) (S : Fin k.s → Set ℝ)
    (v : Fin k.cols × Fin k.s × Fin 5 → ModeIndex → ℝ) (g : Fin A.layout.rows → Bool → ℝ → ℝ)
    (hv : ∀ i, B.retain (S i.2.1) (v i) = v i)
    (ho : ∀ i m, m.type ≠ .odd ∨ m.degree ∉ q → v i m = 0)
    (hg : ∀ i s, ContDiff ℝ ∞ (g i s) ∧ tsupport (g i s) ⊆ P.layer.range) :
    let V := P.right θ.val θ.property
    let f := fun i s => V.f (A.rowSample θ i s)
    let u := fun i s => V.f (A.sample θ i s)
    let Y := fun (i : A.layout.Ports) s => stationColumnProfile (v (i.1.2,i.2)) (g i.1.1 s)
    (∀ (a : A.layout.Ports → Bool → ℝ) (h : Amp), (∑ i, ∑ s, a i s • f i s) =ᵐ[volume] h →
      let F := ∑ i, ∑ s, a i s • Y i s
      energyDomain true (P.D θ.val).B F ∧ Amplitude (V.f F) ∧
        axisError b 1 (η * Real.sqrt (∑ i, ∑ s, (a i s)^2)) h (V.f F)) →
    stationAzimuthList V P.layer B q (fun i => S i.2.1) η f ∧
      stationAzimuthList V P.layer B q (fun i => S i.2.1) η u := by
  intro V f u Y hY
  refine ⟨⟨fun i => v (i.1.2,i.2),fun i => g i.1.1,fun i => hv (i.1.2,i.2),
    fun i => ho (i.1.2,i.2),fun i => hg i.1.1,hY⟩,?_⟩
  let M (i : k.Ports) (r : Fin A.layout.rows) := A.layout.mixing i.2.1 i.2.2 r (A.layout.select i.1.1)
  let t (i : k.Ports) (s : Bool) (x : ℝ) := ∑ r, M i r * g r s x
  refine ⟨fun i => v (i.1.2,i.2),t,fun i => hv (i.1.2,i.2),fun i => ho (i.1.2,i.2),
    fun i s => stationMix_inside (fun r => hg r s) (M i),?_⟩
  intro a h ha F
  have he (i s) : u i s =ᵐ[volume] ∑ j, stationArrayMixMatrix A.layout j i • f j s := by
    rw [stationArrayMixMatrix_selected]
    exact stationEquatorialSelected_ae A θ i s
  have hm (i : k.Ports) (s : Bool) :
      (∑ j, stationArrayMixMatrix A.layout j i • Y j s) =
        stationColumnProfile (v (i.1.2,i.2)) (t i s) := by
    rw [stationArrayMixMatrix_selected]
    funext m x
    simp only [Layout.selected,Y,t,M,stationColumnProfile,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hMix := hY (stationArrayMixCoefficients A.layout a) h
    ((stationArrayMix_synthesis A.layout he a).symm.trans ha)
  dsimp only at hMix
  rw [← stationArrayMix_sum A.layout Y a,stationArrayMixCoefficients_sq] at hMix
  simp only [hm] at hMix
  exact hMix

end QG.Scalar.Measurements.Stations
