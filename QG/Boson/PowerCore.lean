import QG.Boson.PowerCore.Coefficients
import QG.Boson.PowerCore.Multipliers
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace QG.Boson
open ScalarModel

namespace PowerCore

private abbrev GraphSpace (H : Hilbert) := WithLp 2 (H.E × H.E)

private def graphPair {H : Hilbert} (A : PartialOp H) : A.domain →ₗ[ℂ] GraphSpace H :=
  (WithLp.linearEquiv 2 ℂ (H.E × H.E)).symm.toLinearMap.comp (A.domain.subtype.prod A.toFun)

private theorem graphPair_apply {H : Hilbert} (A : PartialOp H) (v : A.domain) :
    graphPair A v = WithLp.toLp 2 ((v : H.E), A v) := rfl

variable {H : Hilbert} {h : ℝ}
    (S : Sectors H) (hh : 0 < h) (A : PartialOp H) (r : ∀ n, Shell n → ℂ)
    (hm : ∀ n, Measurable (r n))
    (hp : ∀ n (σ : Equiv.Perm (Fin n)) k, r n (k ∘ σ) = r n k)
    (hb : ∀ R : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ n (k : Shell n),
      (∀ j, ‖k j‖ ≤ R) → ‖r n k‖ ≤ C ^ (n + 1))
    (hg : ∀ v w, Graph A v w ↔ ∀ n, ∀ᵐ k ∂volume, S.wave n w k = r n k • S.wave n v k)

include hh hm hp hb hg in
theorem expVec_mem_domain {z : Label} (hz : BoundedLabel h z) :
    S.expVec (amplitude h z) ∈ A.domain := by
  obtain ⟨_, ⟨hv, _⟩⟩ := expVec_graph S hh A r hm hp hb hg hz
  exact hv

include hg in
private theorem wave_mul_ae (v : A.domain) (n : ℕ) :
    S.wave n (A v) =ᵐ[volume] mulSector (r n) (S.wave n v) :=
  (hg (v : H.E) (A v)).mp ⟨v.property, rfl⟩ n

include hh in
private theorem real_ray_wave {z : Label} (t : ℝ) (n : ℕ) :
    S.wave n (S.expVec (amplitude h (t • z))) =ᵐ[volume]
      (t : ℂ) ^ n • exponentialSector (amplitude h z) n := by
  refine (S.exponential (amplitude_valid hh _) n).trans (EventuallyEq.of_eq ?_)
  rw [amplitude_smul_label]
  have he : t • amplitude h z = (t : ℂ) • amplitude h z := by
    funext k i
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [he, exponential_scale]

include hh hm hp hb hg in
private theorem orthogonal_annular_coefficients (x y : H.E)
    (ho : ∀ z : Label, BoundedLabel h z → ∀ w,
      Graph A (S.expVec (amplitude h z)) w →
      ⟪S.expVec (amplitude h z), x⟫_ℂ + ⟪w, y⟫_ℂ = 0)
    (n : ℕ) : (S.wave n x + mulSector (fun k => conj (r n k)) (S.wave n y)) =ᵐ[volume] 0 := by
  let q (n : ℕ) := S.wave n x + mulSector (fun k => conj (r n k)) (S.wave n y)
  apply sector_zero_of_annular hh
  · intro R
    obtain ⟨C, hC, hCR⟩ := hb R
    exact weighted_box_valid (S.valid n x) (S.valid n y) R (hm n) (hp n)
      (pow_nonneg (zero_le_one.trans hC) _) (hCR n)
  intro z hz hs
  have hbounded : BoundedLabel h z := ⟨hz, hs⟩
  let f := amplitude h z
  let u (m : ℕ) := exponentialSector f m
  have hu (m : ℕ) : SymmetricSector (u m) := exponential_valid (amplitude_valid hh z) m
  obtain ⟨w, hw⟩ := expVec_graph S hh A r hm hp hb hg hbounded
  have hgraph (m : ℕ) : S.wave m w =ᵐ[volume] mulSector (r m) (u m) := by
    filter_upwards [(hg _ _).mp hw m, S.exponential (amplitude_valid hh z) m] with k hwk huk
    exact hwk.trans (congrArg (r m k • ·) huk)
  have hmem (m : ℕ) (i : Spins m) : MemLp (fun k => mulSector (r m) (u m) k i) 2 volume :=
    (S.valid m w).1 i |>.ae_eq ((hgraph m).mono fun k hk => congrFun hk i)
  let a (m : ℕ) := sectorInner (u m) (q m)
  have hseries (t : ℝ) : HasSum (fun m => a m * (t : ℂ) ^ m) 0 := by
    let e := S.expVec (amplitude h (t • z))
    obtain ⟨w', hw'⟩ := expVec_graph S hh A r hm hp hb hg (hbounded.smul t)
    have hsum := (S.inner e x).add (S.inner w' y)
    rw [ho _ (hbounded.smul t) _ hw'] at hsum
    apply hsum.congr_fun
    intro m
    have he := real_ray_wave S hh (z := z) t m
    have he' : S.wave m w' =ᵐ[volume] (t : ℂ) ^ m • mulSector (r m) (u m) := by
      filter_upwards [(hg _ _).mp hw' m, he] with k hk hk'
      rw [hk, hk', Pi.smul_apply, Pi.smul_apply, mulSector, smul_comm]
    rw [sectorInner_congr he EventuallyEq.rfl, sectorInner_congr he' EventuallyEq.rfl,
      sector_smul_left, sector_smul_left, ← mul_add, map_pow, Complex.conj_ofReal,
      transfer_mulSector (hu m) (S.valid m x) (S.valid m y) (hmem m)]
    exact mul_comm _ _
  have ha := power_coeff_zero_real hseries n
  change sectorInner (exponentialSector f n) (q n) = 0 at ha
  rw [exponential_factor, sector_smul_left, map_inv₀, Complex.conj_ofReal] at ha
  exact (mul_eq_zero.mp ha).resolve_left
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'))

include hh hm hp hb hg in
private theorem graph_orthogonal (x y : H.E)
    (ho : ∀ z : Label, BoundedLabel h z → ∀ w,
      Graph A (S.expVec (amplitude h z)) w →
      ⟪S.expVec (amplitude h z), x⟫_ℂ + ⟪w, y⟫_ℂ = 0)
    (v : A.domain) : ⟪(v : H.E), x⟫_ℂ + ⟪A v, y⟫_ℂ = 0 := by
  have hsum := (S.inner (v : H.E) x).add (S.inner (A v) y)
  refine hsum.unique (hasSum_zero.congr_fun fun n => ?_)
  have he := wave_mul_ae S A r hg v n
  rw [sectorInner_congr he EventuallyEq.rfl, transfer_mulSector (S.valid n (v : H.E))
    (S.valid n x) (S.valid n y) (fun i =>
      ((S.valid n (A v)).1 i).ae_eq (he.mono fun k hk => congrFun hk i))]
  rw [sectorInner_congr EventuallyEq.rfl (orthogonal_annular_coefficients S hh A r hm hp hb hg x y ho n)]
  simp [sectorInner]

include hh hm hp hb hg in
/-- Finite linear combinations of bounded commuting exponential vectors are dense
in the multiplication graph norm. -/
theorem graph_approx (v : A.domain) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : A.domain, (w : H.E) ∈ Submodule.span ℂ
      ((fun z => S.expVec (amplitude h z)) '' {z | BoundedLabel h z}) ∧
      ‖(v : H.E) - w‖ ^ 2 + ‖A v - A w‖ ^ 2 < ε ^ 2 := by
  let D : Set A.domain := {u | ∃ z, BoundedLabel h z ∧ S.expVec (amplitude h z) = (u : H.E)}
  let T := (Submodule.span ℂ D).map (graphPair A)
  have ht : graphPair A v ∈ T.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro p hp'
    apply inner_eq_zero_symm.mp
    have ho (z : Label) (hz : BoundedLabel h z) (w : H.E)
        (hw : Graph A (S.expVec (amplitude h z)) w) :
        ⟪S.expVec (amplitude h z), p.fst⟫_ℂ + ⟪w, p.snd⟫_ℂ = 0 := by
      obtain ⟨hd, heq⟩ := hw
      let u : A.domain := ⟨S.expVec (amplitude h z), hd⟩
      have hu : graphPair A u ∈ T := Submodule.mem_map.2
        ⟨u, Submodule.subset_span ⟨z, hz, rfl⟩, rfl⟩
      have hpair := (Submodule.mem_orthogonal T p).1 hp' _ hu
      simpa [graphPair_apply, u, heq] using hpair
    simpa [graphPair_apply] using graph_orthogonal S hh A r hm hp hb hg p.fst p.snd ho v
  have hcl : graphPair A v ∈ closure (T : Set (GraphSpace H)) := ht
  obtain ⟨p, hp', hdist⟩ := Metric.mem_closure_iff.1 hcl ε hε
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hp'
  refine ⟨w, ?_, ?_⟩
  · have hle : Submodule.span ℂ D ≤ (Submodule.span ℂ
        ((fun z => S.expVec (amplitude h z)) '' {z | BoundedLabel h z})).comap A.domain.subtype :=
      Submodule.span_le.2 (fun u hu => Submodule.subset_span hu)
    exact hle hw
  · rw [dist_eq_norm] at hdist
    have hsq := (sq_lt_sq₀ (norm_nonneg _) hε.le).2 hdist
    simpa only [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd, graphPair_apply,
      WithLp.toLp_fst, WithLp.toLp_snd] using hsq

end PowerCore
end QG.Boson
