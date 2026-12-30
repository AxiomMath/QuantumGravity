import QG.Scalar.Scattering.Trees.Expansion.FastTreeClock
import QG.Scalar.Scattering.Trees.Expansion.FastTreeTranspose
import QG.Scalar.Scattering.DatedPackets.DatedResidueCancel

/-! Passing a finite word from product packets to arbitrary ordered
waves. Duality at fixed cutoffs avoids any common bound on the
operator norms of the individual colour prefixes. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition Fields

open private orderedLp orderedLp_inner from QG.Scalar.Scattering.Products.OrderedExtension
open private sectorInner_swap from QG.Scalar.Scattering.DatedPackets.FieldOpeningTest
open private cartesian_packet_linear from QG.Scalar.Scattering.Products.OrderedPacketLinear
open private sectorInner_add_right_of_memLp from QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra

variable {n m d : ℕ} {c : Constants} {x : Realized c} {S : Sectors x.H}

private theorem test_norm {u : Sector n} (hu : FastTreeL2 u) :
    ‖orderedLp u‖ = normSector u := by
  rw [normSector, ← orderedLp_inner hu hu, show (⟪orderedLp u,orderedLp u⟫_ℂ).re = ‖orderedLp u‖^2 from
    (norm_sq_eq_re_inner (𝕜 := ℂ) (orderedLp u)).symm,
    Real.sqrt_sq (norm_nonneg _)]

private theorem test_ext {u v : Sector m} (hu : FastTreeL2 u) (hv : FastTreeL2 v)
    (h : ∀ y, FastTreeL2 y → sectorInner y u = sectorInner y v) : u =ᵐ[volume] v := by
  have h₁ := h u hu
  have h₂ := h v hv
  rw [← orderedLp_inner hu hu,← orderedLp_inner hu hv] at h₁
  rw [← orderedLp_inner hv hu,← orderedLp_inner hv hv] at h₂
  have he : orderedLp u = orderedLp v := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_left,inner_sub_right,inner_sub_right,h₁,h₂,sub_self,sub_self,sub_zero]
  refine (ae_all_iff.mpr fun i => ?_).mono fun k hk => funext hk
  have hi : sqRep volume (fun k => u k i) = sqRep volume (fun k => v k i) :=
    congrArg (fun z => z i) he
  exact (sqCoe (hu i)).symm.trans (hi ▸ sqCoe (hv i))

/-- A bounded physical column agreeing with a Cartesian test on the
ordered products agrees with it everywhere. -/
private theorem test_dense (hF : x.F = S.fock c.hbar)
    (Y : Sector n → x.H.E) {B : ℝ}
    (hb : ∀ u, Ordered (cartesian c u) → ‖Y u‖ ≤ B * normSector (cartesian c u))
    (hl : ∀ u v, Ordered (cartesian c u) → Ordered (cartesian c v) →
      ∀ a : ℂ, Y (a • u + v) = a • Y u + Y v)
    {v : Sector m} {w : Sector n} (hv : FastTreeL2 v) (hw : FastTreeL2 w)
    (hp : ∀ g : Fin n → Amp, (∀ i, Amplitude (g i)) →
      sectorInner v (S.wave m (Y (invariant c (productLabel g)))) = sectorInner w (productLabel g))
    {u : Sector n} (hu : Ordered (cartesian c u)) :
    sectorInner v (S.wave m (Y u)) = sectorInner w (cartesian c u) := by
  refine sub_eq_zero.mp (datedFlight_vanish (fun b =>
    sectorInner v (S.wave m (Y b)) - sectorInner w (cartesian c b))
    (B := normSector v * B + normSector w) ?_ ?_ ?_ hu)
  · intro b hb'
    rw [add_mul,mul_assoc]
    apply (norm_sub_le _ _).trans
    rw [← orderedLp_inner hv (S.valid m (Y b)).1, ← orderedLp_inner hw hb'.1]
    have hnorm : normSector (S.wave m (Y b)) ≤ ‖Y b‖ := by
      have h := sectorInner_le_norm x m (Y b)
      rw [show x.F.wave = S.wave by rw [hF]; rfl] at h
      exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _,h⟩
    refine add_le_add ((norm_inner_le_norm _ _).trans ?_) ((norm_inner_le_norm _ _).trans ?_)
    · rw [test_norm hv,test_norm (S.valid m (Y b)).1]
      exact mul_le_mul_of_nonneg_left (hnorm.trans (hb b hb')) (Real.sqrt_nonneg _)
    · rw [test_norm hw,test_norm hb'.1]
  · intro b q hb' hq a
    have hWave := (S.wave_add m (a • Y b) (Y q)).trans
      ((S.wave_smul m a (Y b)).add (ae_eq_refl _))
    rw [hl b q hb' hq a,sectorInner_congr (ae_eq_refl v) hWave,cartesian_packet_linear,
      sectorInner_add_right_of_memLp (v := a • S.wave m (Y b)) hv (fun i => ((S.valid m (Y b)).1 i).const_mul a)
        (S.valid m (Y q)).1,
      sectorInner_add_right_of_memLp (v := a • cartesian c b) hw (fun i => (hb'.1 i).const_mul a) hq.1,
      sectorInner_const_smul_right,sectorInner_const_smul_right,smul_eq_mul]
    ring
  · intro g hg
    rw [hp g hg,sectorInner_congr (ae_eq_refl w) (ae_cartesian_invariant c _),sub_self]

/-- An entire family of ordered products, before rescaling. -/
abbrev FastTreeSamples (n : ℕ) := {g : Fin n → Amp // ∀ i, Amplitude (g i)}

theorem FastTreeWalk.extend {ι : Type} {D : RareGapCut} (hF : x.F = S.fock c.hbar)
    (t : ℕ → ℝ) (Y : ℕ → Sector n → x.H.E) {B : ℕ → ℝ}
    (hb : ∀ j u, Ordered (cartesian c u) → ‖Y j u‖ ≤ B j * normSector (cartesian c u))
    (hl : ∀ j u v, Ordered (cartesian c u) → Ordered (cartesian c v) →
      ∀ a : ℂ, Y j (a • u + v) = a • Y j u + Y j v)
    (h : FastTreeWalk c D (fun j (g : FastTreeSamples n) => labTimedSector (t j) (productLabel g.val))
      d (fun j g => S.wave m (Y j (invariant c (productLabel g.val)))))
    {u : ℕ → ι → Sector n} (hu : ∀ j a, Ordered (cartesian c (u j a))) :
    FastTreeWalk c D (fun j a => labTimedSector (t j) (cartesian c (u j a)))
      d (fun j a => S.wave m (Y j (u j a))) := by
  let V := fun (_ : ℕ) (v : {y : Sector m // FastTreeL2 y}) => v.val
  have hV : ∀ j a, FastTreeL2 (V j a) := fun _ a => a.property
  obtain ⟨W,hW,eW⟩ := h.transpose
    (fun j g => fastTreeClock_l2 _ (product_mem g.property)) hV FastTreeWalk.start
  have hU := fun j a => fastTreeClock_l2 (t j) (hu j a).1
  obtain ⟨Z,hZ,eZ⟩ := hW.transpose hV hU FastTreeWalk.start
  rw [zero_add,zero_add] at hZ
  refine hZ.congr fun j a => test_ext (hZ.l2 hU j a) (S.valid _ _).1 fun v hv => ?_
  let b : {y : Sector m // FastTreeL2 y} := ⟨v,hv⟩
  have hdual (f : Sector n) :
      sectorInner (W j b) (labTimedSector (t j) f) = sectorInner (labTimedSector (-(t j)) (W j b)) f := by
    simpa [labTimedSector,cis,sectorInner] using (fastTreeClock_dual 0 (t j) f (W j b)).symm
  have e := congrArg conj (eZ j b a)
  rw [sectorInner_swap,sectorInner_swap,hdual] at e
  refine e.symm.trans (test_dense hF (Y j) (hb j) (hl j) hv
    (fastTreeClock_l2 _ (hW.l2 hV j b)) ?_ (hu j a)).symm
  exact fun g hg => (eW j ⟨g,hg⟩ b).trans (hdual _)

end QG.Scalar.Scattering
