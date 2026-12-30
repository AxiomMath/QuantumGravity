import QG.Scalar.Measurements.Stations.Rays.StationCapForward
import QG.Scalar.Measurements.Stations.Rays.StationCapFlatEnergy
import QG.Scalar.Measurements.Stations.Rays.StationCapOrders
import QG.Scalar.Measurements.Stations.Rays.StationCapDifference
import QG.Scalar.Measurements.Stations.Rays.StationCapForms
import QG.Scalar.Measurements.Stations.Rays.StationCapCanonical
import QG.Scalar.Measurements.Stations.Rays.StationCapEnergy

/-! Regular scalar reference fields on a cone of the prescribed affine length. -/

noncomputable section

open Set QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
open private stationCapScalar_zero from QG.Scalar.Measurements.Stations.Rays.StationCapSolve

/-- The flat reference uses the physical angular degree, including degree zero. -/
structure StationFlatCap (d : ℝ) (G : Profile) where
  field : ModeIndex → QuotientPoint → ℝ
  wave : ∀ j, StationWaveField d 0 0 (fun p => (j.degree:ℝ)*(j.degree+1)/p.2^2)
    (field j) (fun _ r => field j (d-r,r))
  trace : ∀ j, ∀ s ∈ Ioo 0 d, field j (d-s,s) = G j s

namespace StationFlatCap

variable {d : ℝ} {W G : Profile}

/-- Every smooth test vanishing near the tip is realized on the flat cone with the same rim. -/
theorem tests (hd : 0 < d) (G : Profile)
    (hG : ∀ j, ContDiff ℝ ∞ (G j) ∧ ∃ δ > (0:ℝ), ∀ s < δ, G j s = 0) :
    ∃ T : StationFlatCap d G, (∀ j, T.field j (0,d) = G j d) ∧
      ∀ j, G j = 0 → T.field j = 0 := by
  classical
  have one (j : ModeIndex) : ∃ Y : QuotientPoint → ℝ,
      StationWaveField d 0 0 (fun p => (j.degree:ℝ)*(j.degree+1)/p.2^2) Y (fun _ r => Y (d-r,r)) ∧
      (∀ s ∈ Icc 0 d, Y (d-s,s) = G j s) ∧ (G j = 0 → Y = 0) := by
    by_cases h : G j = 0
    · exact ⟨0,stationCapScalar_zero d _,by simp [h]⟩
    obtain ⟨Y,hY,ht⟩ := stationScalarSolve j.degree hd isOpen_univ
      (fun _ _ _ _ => mem_univ _) (contDiffOn_const (c := (0:ℝ)))
      (V := fun p => (j.degree:ℝ)*(j.degree+1)/p.2^2)
      (fun _ _ _ _ => (add_zero _).symm) (hG j).1 (hG j).2
    exact ⟨Y,hY,ht,fun h₀ => (h h₀).elim⟩
  choose Y hY ht hEmpty using one
  refine ⟨⟨Y,hY,fun j s hs => ht j s (Ioo_subset_Icc_self hs)⟩,?_,hEmpty⟩
  intro j
  simpa only [sub_self] using ht j d (right_mem_Icc.mpr hd.le)

/-- The flat Cauchy problem allows unrestricted smooth data at the outer corner. -/
theorem forward (hd : 0 < d) (f v : Profile)
    (h : ∀ j, ContDiff ℝ ∞ (f j) ∧ ContDiff ℝ ∞ (v j) ∧
      ∃ δ > (0:ℝ), ∀ x < δ, f j x = 0 ∧ v j x = 0) :
    ∃ W : Profile, ∃ Y : StationFlatCap d W,
      ∀ j, ∀ x ∈ Ioc 0 d, Y.field j (0,x) = f j x ∧ stationWaveTime (Y.field j) 1 (0,x) = v j x := by
  choose Y hY hData using fun j : ModeIndex => stationCapForward j.degree hd isOpen_univ
    (fun _ _ _ _ => mem_univ _) (contDiffOn_const (c := (0:ℝ)))
    (V := fun p => (j.degree:ℝ)*(j.degree+1)/p.2^2)
    (fun _ _ _ _ => (add_zero _).symm) (h j).1 (h j).2.1 (h j).2.2
  exact ⟨fun j s => Y j (d-s,s),⟨Y,hY,fun _ _ _ => rfl⟩,hData⟩

def diff (Y : StationFlatCap d W) (T : StationFlatCap d G) : StationFlatCap d (W-G) where
  field j := Y.field j - T.field j
  wave j := (Y.wave j).capSub (T.wave j)
  trace j s hs := by simp only [Pi.sub_apply,Y.trace j s hs,T.trace j s hs]

/-- Initial energy of the scalar reference, grouped as on the curved cone. -/
def energy (T : StationFlatCap d G) (S : Finset ModeIndex) (P : Finset StationPolarIndex) : ℝ :=
  let E (j : ModeIndex) := stationCapData d j.degree (fun x => T.field j (0,x))
    (fun x => stationWaveTime (T.field j) 1 (0,x))
  (∑ j ∈ S, E j) + ∑ m ∈ P, ∑ i, E (seedMasterHighPair m.1.property m.2 i)

def form (Y : StationFlatCap d W) (T : StationFlatCap d G)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex) : ℝ :=
  let F (j : ModeIndex) := stationWaveAdvancedForm 0 d (Y.field j) (T.field j)
  (∑ j ∈ S, F j) + ∑ m ∈ P, ∑ i, F (seedMasterHighPair m.1.property m.2 i)

theorem skew (hd : 0 < d) (Y : StationFlatCap d W) (T : StationFlatCap d G)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex) :
    Y.form T S P = stationCapForm d W G S P := by
  have cone : StationWaveCone 0 d d id 0 0 :=
    ⟨hd,strictMono_id.strictMonoOn _,fun _ _ => contDiffAt_id,rfl,(sub_zero _).symm,
      univ,isOpen_univ,fun _ _ _ _ => mem_univ _,contDiffOn_const,contDiffOn_const⟩
  have h (j : ModeIndex) :
      stationWaveAdvancedForm 0 d (Y.field j) (T.field j) = stationCapSkew d (G j) (W j) := by
    rw [stationWaveAdvancedForm,sub_zero]
    exact stationCapSkew_scalar cone hd (T.wave j) (Y.wave j) (T.trace j) (Y.trace j)
  simp only [form,stationCapForm,h]

/-- The only change of order is on the two low slots. No rim condition is involved. -/
theorem energyCompare (hd : 0 < d) (T : StationFlatCap d G)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex) :
    0 ≤ T.energy S P ∧ T.energy S P ≤ stationCapEnergy d G S P ∧
      stationCapEnergy d G S P ≤ 9*T.energy S P := by
  let E (j : ModeIndex) := stationCapData d j.degree (fun x => T.field j (0,x))
    (fun x => stationWaveTime (T.field j) 1 (0,x))
  have one (j : ModeIndex) :
      0 ≤ E j ∧ E j ≤ stationCapMode d (order true j) (G j) ∧
        stationCapMode d (order true j) (G j) ≤ 9 * E j := by
    let F (s : ℝ) := T.field j (d-s,s)
    have hF : EqOn F (G j) (Ioo 0 d) := T.trace j
    have h0 : F 0 = 0 := by
      simpa only [F,sub_zero,stationWaveTime_zero] using (T.wave j).axis d ⟨hd.le,le_rfl⟩ 0 le_rfl |>.2
    have hEnergy : E j = stationCapMode d j.degree F :=
      (stationCapFlatEnergy hd j.degree (T.wave j) (G := F) (fun _ _ => rfl)).2
    rw [hEnergy,← stationCapMode_congr hd (order true j) hF]
    exact stationCapOrders hd j ((T.wave j).capRegular hd) h0
  have pair (m : StationPolarIndex) (i : Fin 2) :
      let j := seedMasterHighPair m.1.property m.2 i
      0 ≤ E j ∧ E j ≤ stationCapMode d m.1.val (G j) ∧
        stationCapMode d m.1.val (G j) ≤ 9 * E j := by
    intro j
    have hj : j.degree = m.1.val := by fin_cases i <;> rfl
    have hm := m.1.property
    have h₀ : m.1.val ≠ 0 := by omega
    have h₁ : m.1.val ≠ 1 := by omega
    simpa [order,hj,h₀,h₁] using one j
  dsimp only [energy,stationCapEnergy]
  refine ⟨add_nonneg (Finset.sum_nonneg fun j _ => (one j).1)
    (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun i _ => (pair m i).1),?_,?_⟩
  · exact add_le_add (Finset.sum_le_sum fun j _ => (one j).2.1)
      (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun i _ => (pair m i).2.1)
  · simp only [mul_add,Finset.mul_sum]
    exact add_le_add (Finset.sum_le_sum fun j _ => (one j).2.2)
      (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun i _ => (pair m i).2.2)

end StationFlatCap
end QG.Scalar.Measurements.Stations
