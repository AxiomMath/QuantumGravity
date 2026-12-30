import QG.Scalar.Fields.Newton.Cubic.NewtonCubicPureCap
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup
import QG.Scalar.Scattering.Collision.Generators.CountAnalytic

/-! The registered local generator maps a dilated joint band to a wider joint band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private joint_slice_zero joint_slice_energy_cap joint_cap_of_marginals
  from QG.Scalar.Fields.Newton.Cubic.NewtonCubicJoint
open private cubic_cap_widen from QG.Scalar.Fields.Newton.Cubic.NewtonCubicPureCap

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ : ℕ} {η : ℝ} {W₀ : Windows}
  {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
  {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

private theorem broad_local_energy_row (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) (b : Bool)
    {n : ℕ} {v : completedHilbert.E} (hn : finiteCount (base c) n v)
    {D : ℝ} (hv : (completedSectors.fock c.hbar).energy.P (Iic D) v = v) :
    (completedSectors.fock c.hbar).energy.P (Iic (D+2*Z.window.C₁)) ((F b).row n v) =
      (F b).row n v := by
  obtain ⟨_, _, U, _, hLim⟩ := hF
  let w := Z.window
  let E := (completedSectors.fock c.hbar).energy
  let A := Iic (D + 2*w.C₁)
  let i : Fin 2 := if b then 1 else 0
  let r (j : ℕ) := (2 : ℝ)^(w.d+j)
  let T (k j : ℕ) := wickVertexDyadic_projectedShell completedSectors c.hbar
    (w.C₁/r j) (w.C₂/(r j)^2) (U i k j + (U i k j).adjoint)
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hC₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le w.square
  have hA : MeasurableSet A := measurableSet_Iic
  have hShell (k j : ℕ) : E.P Aᶜ (T k j v) = 0 := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    have hrPos := zero_lt_one.trans_le hr
    have hWidth : 2*(w.C₁/r j) ≤ 2*w.C₁ :=
      mul_le_mul_of_nonneg_left (div_le_self hC₁.le hr) (by norm_num)
    have hSep (e : ℝ) (he : e ∈ Aᶜ) (x : ℝ) (hx : x ∈ Iic D) :
        2*(w.C₁/r j) ≤ |e-x| := by
      have he' : D+2*w.C₁ < e := lt_of_not_ge he
      exact hWidth.trans ((show 2*w.C₁ ≤ e-x by linarith [mem_Iic.mp hx]).trans (le_abs_self _))
    have hTransfer := (wickVertexShellOrdered_transfer completedSectors c.hbar
      (div_pos hC₁ hrPos) (div_pos hC₂ (sq_pos_of_pos hrPos))
      (wickVertexDyadic_physicalSymmetry completedSectors (U i k j + (U i k j).adjoint))).1
      hA.compl measurableSet_Iic hSep
    have hAt := DFunLike.congr_fun hTransfer v
    change E.P Aᶜ (T k j (E.P (Iic D) v)) = 0 at hAt
    rwa [hv] at hAt
  have hPrefix (M k : ℕ) : E.P Aᶜ (QG.Scalar.Laboratory.newtonLocalPrefix w U i M k v) = 0 := by
    change E.P Aᶜ ((∑ j ∈ wickVertexDyadic_colourBlockPrefix w.d i M, T k j) v) = 0
    rw [sum_apply, map_sum]
    exact Finset.sum_eq_zero fun j _ => hShell k j
  have hClosed : IsClosed {u | E.P Aᶜ u = 0} := isClosed_eq (E.P Aᶜ).continuous continuous_const
  have hZero : E.P Aᶜ ((F b).row n v) = 0 :=
    hClosed.mem_of_tendsto (hLim b n v hn) (Eventually.of_forall fun k => hPrefix k (k+1))
  simpa only [hZero, add_zero] using outer_projection_compl E hA ((F b).row n v)

/-- A column in the laboratory joint band enters the registered generator
after dilation. Its return under inverse dilation is supported below the
original ceiling plus the scaled shell width and two count units. -/
theorem broad_local_joint (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) (b : Bool) {l : ℝ} (hl : 0 < l) :
    let S := completedSectors
    let J := S.jointEnergy c.hbar 1
    let d := l*(2*Z.window.C₁)+2
    1 ≤ d ∧ ∃ K ≥ (0:ℝ), ∀ r : ℝ, 0 ≤ r → ∀ v, J.P (Iic r) v = v →
      ∃ z, Graph (F b).generator.operator (S.scaling l v) z ∧
        J.P (Iic (r+d)) ((S.scaling l).symm z) = (S.scaling l).symm z ∧
        ‖z‖ ≤ K*(1+r)*‖v‖ := by
  classical
  intro S J d
  let Jl := S.jointEnergy (l*c.hbar) 1
  have hC₁ : 0 < Z.window.C₁ := (mul_pos (by norm_num) c.quantum).trans_le Z.window.energy
  have hd : 1 ≤ d := by
    dsimp only [d]
    linarith [mul_nonneg hl.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC₁.le)]
  refine ⟨hd, 2*(F b).C, mul_nonneg (by norm_num) (F b).nonneg, ?_⟩
  intro r hr v hv
  let u := S.scaling l v
  have hu : Jl.P (Iic r) u = u := by
    change (S.jointEnergy (l*c.hbar) 1).P (Iic r) (S.scaling l v) = S.scaling l v
    rw [newton_cubic_joint_cap_dilation S hl, hv]
  let m := ⌈r⌉₊
  have hm : r ≤ (m : ℝ) := Nat.le_ceil r
  have huN : finiteCount (base c) m u :=
    cubic_cap_widen _ hm (newton_cubic_joint_number_cap S c hl.le hu)
  let z := (F b).row m u
  obtain ⟨hz, hzN⟩ := (F b).step m u huN
  refine ⟨z, hz, ?_, ?_⟩
  · let I := (Finset.range (⌊r⌋₊ + 1)).filter fun (n : ℕ) => (n : ℝ) ≤ r
    have hSum : (∑ n ∈ I, orderedCount S n u) = u := by
      apply (hasSum_sum_of_ne_finset_zero (s := I) (f := fun n => orderedCount S n u) ?_).unique
        (wickVertexDyadic_numberSector_sum S u)
      intro n hn
      refine joint_slice_zero S c hl.le hu (lt_of_not_ge ?_)
      intro hLe
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_range_succ_iff.mpr (Nat.le_floor hLe), hLe⟩)
    have hEach (n : ℕ) (hn : n ∈ I) :
        Jl.P (Iic (r+d)) ((F b).row m (orderedCount S n u)) =
          (F b).row m (orderedCount S n u) := by
      let a := orderedCount S n u
      have haN : finiteCount (base c) n a := by
        let A := (S.fock c.hbar).number
        change (A.P (Iic (n : ℝ)) * A.P {(n : ℝ)}) u = A.P {(n : ℝ)} u
        rw [← A.inter _ _ measurableSet_Iic (measurableSet_singleton _),
          inter_eq_right.mpr (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl))]
      have hnm : n ≤ m := by
        exact_mod_cast (Finset.mem_filter.mp hn).2.trans hm
      have hRows : (F b).row m a = (F b).row n a := graphUnique
        ((F b).step m a (finiteCount_mono hnm haN)).1 ((F b).step n a haN).1
      change Jl.P (Iic (r+d)) ((F b).row m a) = (F b).row m a
      rw [hRows]
      have hE := broad_local_energy_row hF b haN (joint_slice_energy_cap S c hl hu n)
      have hN : finiteCount (base c) (n+2) ((F b).row n a) :=
        finiteCount_mono (by omega : n+1 ≤ n+2) ((F b).raises n a haN)
      have hOut := joint_cap_of_marginals S c hl.le hE hN
      have hCancel : l*((r-(n : ℝ))/l) = r-(n : ℝ) := by field_simp
      have hWidth : l*((r-(n : ℝ))/l+2*Z.window.C₁) + ((n+2 : ℕ) : ℝ) = r+d := by
        rw [mul_add, hCancel, Nat.cast_add, Nat.cast_ofNat]
        dsimp only [d]
        ring
      rwa [hWidth] at hOut
    have hOut : Jl.P (Iic (r+d)) z = z := by
      change Jl.P (Iic (r+d)) ((F b).row m u) = (F b).row m u
      rw [← hSum, map_sum, map_sum]
      exact Finset.sum_congr rfl hEach
    apply (S.scaling l).injective
    rw [← newton_cubic_joint_cap_dilation S hl]
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hOut
  · have hm' : (m : ℝ) + 1 ≤ 2*(1+r) := by
      linarith [Nat.ceil_lt_add_one hr]
    calc
      ‖z‖ ≤ (F b).C*((m : ℝ)+1)*‖u‖ := hzN
      _ ≤ (F b).C*(2*(1+r))*‖u‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' (F b).nonneg) (norm_nonneg _)
      _ = (2*(F b).C)*(1+r)*‖v‖ := by
        rw [show ‖u‖ = ‖v‖ from (S.scaling l).norm_map v]
        ring

end QG.Scalar.Dynamics.Radiation
