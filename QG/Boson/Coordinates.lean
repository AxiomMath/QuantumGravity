import QG.Boson.Coherent
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The occupation representatives induce jointly isometric, linear L²
coordinates. Linearity follows from the prescribed inner products. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace QG.Boson
open ScalarModel Recognition

abbrev WaveIndex := Σ n, Spins n
abbrev waveMeasure (i : WaveIndex) := (volume : Measure (Shell i.1))

namespace Sectors
variable {H : Hilbert} (S : Sectors H)

private def coord (i : WaveIndex) (v : H.E) : Lp ℂ 2 (waveMeasure i) :=
  sqRep (waveMeasure i) fun k => S.wave i.1 v k i.2

private theorem coord_sector (v w : H.E) (n : ℕ) :
    HasSum (fun i : Spins n => ⟪S.coord ⟨n,i⟩ v, S.coord ⟨n,i⟩ w⟫_ℂ)
      (sectorInner (S.wave n v) (S.wave n w)) := by
  rw [sectorInner, integral_finsetSum]
  · exact (hasSum_fintype _).congr_fun fun i =>
      sqInner ((S.valid n v).1 i) ((S.valid n w).1 i)
  exact fun i _ => ((S.valid n v).1 i).star.integrable_mul ((S.valid n w).1 i)

private theorem coord_sum (v : H.E) :
    HasSum (fun i => ‖S.coord i v‖ ^ 2) (‖v‖ ^ 2) := by
  have h := Complex.hasSum_re (S.inner v v)
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re] at h
  have h' (n : ℕ) : HasSum (fun i : Spins n => ‖S.coord ⟨n,i⟩ v‖ ^ 2)
      (sectorInner (S.wave n v) (S.wave n v)).re :=
    by
      simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re] using Complex.hasSum_re (S.coord_sector v v n)
  refine HasSum.sigma_of_hasSum h h' ?_
  apply (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mpr
  exact ⟨fun n => (h' n).summable, h.summable.congr fun n => (h' n).tsum_eq.symm⟩

private def allCoords (v : H.E) : lp (fun i => Lp ℂ 2 (waveMeasure i)) 2 :=
  ⟨fun i => S.coord i v, memℓp_gen (by simpa using (S.coord_sum v).summable)⟩

private theorem coords_inner (v w : H.E) :
    ⟪S.allCoords v, S.allCoords w⟫_ℂ = ⟪v, w⟫_ℂ :=
  ((lp.hasSum_inner (𝕜 := ℂ) (S.allCoords v) (S.allCoords w)).sigma
    (S.coord_sector v w)).unique (S.inner v w)

private theorem coords_add (v w : H.E) :
    S.allCoords (v + w) = S.allCoords v + S.allCoords w := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, S.coords_inner]
  ring

private theorem coords_smul (c : ℂ) (v : H.E) :
    S.allCoords (c • v) = c • S.allCoords v := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, S.coords_inner]
  ring

def coordinate (i : WaveIndex) : H.E →ₗ[ℂ] Lp ℂ 2 (waveMeasure i) where
  toFun := S.coord i
  map_add' v w := congrArg (fun u => u.val i) (S.coords_add v w)
  map_smul' c v := congrArg (fun u => u.val i) (S.coords_smul c v)

theorem coordinate_sum (v : H.E) :
    HasSum (fun i => ‖S.coordinate i v‖ ^ 2) (‖v‖ ^ 2) := S.coord_sum v

theorem coordinate_ae (i : WaveIndex) (v : H.E) :
    ⇑(S.coordinate i v) =ᵐ[waveMeasure i] (fun k => S.wave i.1 v k i.2) :=
  sqCoe ((S.valid i.1 v).1 i.2)

theorem wave_add (n : ℕ) (v w : H.E) :
    S.wave n (v + w) =ᵐ[volume] S.wave n v + S.wave n w := by
  refine (ae_all_iff.2 fun i : Spins n => ?_).mono fun k hk => funext hk
  have h := S.coordinate_ae ⟨n,i⟩ (v + w)
  rw [map_add] at h
  exact h.symm.trans ((Lp.coeFn_add _ _).trans
    ((S.coordinate_ae ⟨n,i⟩ v).add (S.coordinate_ae ⟨n,i⟩ w)))

theorem wave_smul (n : ℕ) (c : ℂ) (v : H.E) :
    S.wave n (c • v) =ᵐ[volume] c • S.wave n v := by
  refine (ae_all_iff.2 fun i : Spins n => ?_).mono fun k hk => funext hk
  have h := S.coordinate_ae ⟨n,i⟩ (c • v)
  rw [map_smul] at h
  filter_upwards [h, Lp.coeFn_smul c (S.coordinate ⟨n,i⟩ v), S.coordinate_ae ⟨n,i⟩ v]
    with k hk hc hv
  exact hk.symm.trans (hc.trans (congrArg (c • ·) hv))

end Sectors
end QG.Boson
