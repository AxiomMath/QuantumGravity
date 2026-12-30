import QG.Canonical.BlackHoles.ClockChart
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitHilbert
import QG.Boson.Vacuum
import Mathlib.Data.Nat.Pairing

/-! Assemble the vacuum, the two-tensor levels and the occupied large levels
on the same selected opening. Orthogonality across the three branches follows
from the actual Fock sectors. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open QG.Boson
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalBodyAxes

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}

private theorem threshold_pos (s : QG.ScalarModel.BH.IdleLaw.Setting) : 0 < threshold s := by
  unfold threshold r
  positivity

theorem singlet_of_rotation (hf : Assigned x f) {v : x.H.E}
    (hv : BodyPlacement.RotationSinglet x v) : Body.singlet x v := by
  intro A hA
  have hc (u : x.H.E) : f.particle (x.F.boost A u) = x.F.boost A (f.particle u) :=
    (f.symmetries _ (by simp)).2.2.2.2 A hA u
  have hr (u : x.H.E) : f.radial (x.F.boost A u) = x.F.boost A (f.radial u) :=
    (f.symmetries _ (by simp)).2.2.2.2 A hA u
  have hi (u : x.H.E) :
      f.particle.symm (x.F.boost A u) = x.F.boost A (f.particle.symm u) := by
    apply f.particle.injective
    rw [f.particle.apply_symm_apply, hc, f.particle.apply_symm_apply]
  have hE : x.energyMap (x.F.boost A v) = x.F.boost A (x.energyMap v) := by
    rw [hf.1]
    simp only [LinearIsometryEquiv.trans_apply, hi, hr]
  rw [x.Q.action, ← hE, x.energyMap.symm_apply_apply]
  exact hv A hA

private theorem vacuum_rotation (A : Lorentz) : x.F.boost A x.o = x.o := by
  rw [show x.o = x.F.o from x.Q.vacuum, Fock.o, x.F.helicity A 0 zero_amplitude]
  congr 1
  funext k a
  cases a with
  | inl a => obtain ⟨i, j⟩ := a; simp [transformAmp]
  | inr a => simp [transformAmp]

private theorem orthogonal_sectors {u v : x.H.E}
    (h : ∀ n, x.F.wave n u =ᵐ[volume] 0 ∨ x.F.wave n v =ᵐ[volume] 0) :
    ⟪u,v⟫_ℂ = 0 := by
  rw [← (x.F.inner u v).tsum_eq]
  have hz (n : ℕ) : sectorInner (x.F.wave n u) (x.F.wave n v) = 0 := by
    rcases h n with hu | hv
    · rw [sectorInner_congr hu EventuallyEq.rfl]
      simp [sectorInner]
    · rw [sectorInner_congr EventuallyEq.rfl hv]
      simp [sectorInner]
  simp [hz]

private theorem vacuum_orthogonal {v : x.H.E} (hv : x.F.wave 0 v =ᵐ[volume] 0) :
    ⟪x.o,v⟫_ℂ = 0 := by
  rw [show x.o = x.F.o from x.Q.vacuum]
  exact orthogonal_sectors fun n => by
    by_cases hn : n = 0
    · subst n
      exact Or.inr hv
    · exact Or.inl (vacuum_positive x.F hn)

private theorem incoming_below_eight {b : Radius} {p : Body.Calibration b}
    {m τ C : ℝ} {n : ℕ} {v : x.H.E} (hn : n < 8)
    (h : BodyPlacement.Supported x v
      (fun n k σ => incomingShell (c := c) p s m τ C n k σ)) :
    x.F.wave n v =ᵐ[volume] 0 := by
  filter_upwards [h n] with k hk
  funext σ
  by_contra hne
  have h8 := (hk σ hne).1
  have hcard : (Finset.univ.filter fun j : Fin n =>
      frequency c (k j) ∈ Body.hardBand m).card ≤ n := by
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  omega

variable (P : QG.Canonical.BH.IdleLaw.Opening B s)

/-- The common large axes retain their full level counts and physical data. -/
structure LargeAxes {b : Radius} (p : Body.Calibration b) (τ C : ℝ) where
  axis : ∀ m, threshold s < IdleLaw.mass s m → Fin (dimension P.d m) → x.H.E
  basis : ∀ m n hm hn j k, ⟪axis m hm j, axis n hn k⟫_ℂ =
    if (m,j.val) = (n,k.val) then 1 else 0
  support : ∀ m hm j, BodyPlacement.Supported x (axis m hm j)
    (fun n k σ => incomingShell (c := c) p s (IdleLaw.mass s m) τ C n k σ)
  large : ∀ m hm, BodyPlacement.Large x p s P.d.partner (IdleLaw.mass s m) τ C (axis m hm)

/-- An orthonormal family of Fock singlets in precisely the two low bands. -/
structure LowAxes (x : Realized c) (s : QG.ScalarModel.BH.IdleLaw.Setting) where
  vector : ℕ → x.H.E
  orthonormal : Orthonormal ℂ vector
  low : ∀ i, BodyPlacement.Low x s (vector i)

variable {P} {b : Radius} {p : Body.Calibration b} {τ C : ℝ}
variable (L : LowAxes x s) (U : LargeAxes P p τ C)

private def axis (m : ℕ) (j : Fin (dimension P.d m)) : x.H.E :=
  if m = 0 then x.o
  else if h : threshold s < IdleLaw.mass s m then U.axis m h j
  else L.vector (Nat.pair m j.val)

private theorem high_ne_zero {m : ℕ} (hm : threshold s < IdleLaw.mass s m) : m ≠ 0 := by
  rintro rfl
  exact (not_lt_of_gt (threshold_pos s)) (by simpa [IdleLaw.mass] using hm)

private theorem zero_fin_val (j : Fin (dimension P.d 0)) : j.val = 0 := by
  have hj : j.val < 1 := j.isLt.trans_eq (visit_dimension_zero P.d)
  omega

private theorem low_high_orthogonal (m : ℕ) (hm : threshold s < IdleLaw.mass s m)
    (j : Fin (dimension P.d m)) (i : ℕ) : ⟪L.vector i, U.axis m hm j⟫_ℂ = 0 :=
  orthogonal_sectors fun n => by
    by_cases hn : n = 2
    · subst n
      exact Or.inr (incoming_below_eight (by decide) (U.support m hm j))
    · exact Or.inl ((L.low i).two n hn)

private theorem axis_basis (m n : ℕ) (j : Fin (dimension P.d m)) (k : Fin (dimension P.d n)) :
    ⟪axis L U m j, axis L U n k⟫_ℂ = if (m,j.val) = (n,k.val) then 1 else 0 := by
  by_cases h0 : m = 0
  · subst m
    by_cases h1 : n = 0
    · subst n
      simp only [axis, ite_true, zero_fin_val j, zero_fin_val k,
        show x.o = x.F.o from x.Q.vacuum, vacuum_unit]
    · by_cases hn : threshold s < IdleLaw.mass s n
      · have hz := vacuum_orthogonal (incoming_below_eight (by decide) (U.support n hn k))
        simp [axis, h1, hn, Ne.symm h1, hz]
      · have hz := vacuum_orthogonal ((L.low (Nat.pair n k.val)).two 0 (by decide))
        simp [axis, h1, hn, Ne.symm h1, hz]
  · by_cases h1 : n = 0
    · subst n
      by_cases hm : threshold s < IdleLaw.mass s m
      · have hz := vacuum_orthogonal (incoming_below_eight (by decide) (U.support m hm j))
        have hz' : ⟪U.axis m hm j,x.o⟫_ℂ = 0 := by
          rw [← inner_conj_symm, hz, map_zero]
        simp [axis, h0, hm, hz']
      · have hz := vacuum_orthogonal ((L.low (Nat.pair m j.val)).two 0 (by decide))
        have hz' : ⟪L.vector (Nat.pair m j.val),x.o⟫_ℂ = 0 := by
          rw [← inner_conj_symm, hz, map_zero]
        simp [axis, h0, hm, hz']
    · by_cases hm : threshold s < IdleLaw.mass s m <;> by_cases hn : threshold s < IdleLaw.mass s n
      · simpa [axis, h0, h1, hm, hn] using U.basis m n hm hn j k
      · have hmn : m ≠ n := fun h => hn (h ▸ hm)
        have hz : ⟪U.axis m hm j,L.vector (Nat.pair n k.val)⟫_ℂ = 0 := by
          rw [← inner_conj_symm, low_high_orthogonal L U m hm j, map_zero]
        simp [axis, h0, h1, hm, hn, hmn, hz]
      · have hmn : m ≠ n := fun h => hm (h.symm ▸ hn)
        simp [axis, h0, h1, hm, hn, hmn, low_high_orthogonal L U n hn k]
      · have hh := orthonormal_iff_ite.mp L.orthonormal (Nat.pair m j.val) (Nat.pair n k.val)
        simpa [axis, h0, h1, hm, hn, Nat.pair_eq_pair, Prod.mk.injEq] using hh

/-- Supply the physical low family and the large branch on the original
opening. The zero axis, mixed inner products and both low singlet tests
are then determined without a change of spectral coordinates. -/
def assemble (hf : Assigned x f) (hr : 1 < C ∧ τ ∈ Set.Ioc 0 (1/2048)) : QG.Canonical.BH.IdleLaw.Bodies p P where
  C := C
  τ := τ
  range := hr
  axis := axis L U
  basis := axis_basis L U
  empty j := by simp [axis]
  support m hm j n := by
    by_cases h : threshold s < IdleLaw.mass s m
    · simpa [axis, hm.ne', h] using U.support m h j n
    · simpa [axis, hm.ne', h] using (L.low (Nat.pair m j.val)).2.2 n
  singlet m j hm := by
    by_cases h : m = 0
    · have hfixed : BodyPlacement.RotationSinglet x x.o := fun A _ => vacuum_rotation A
      simpa [axis, h] using singlet_of_rotation hf hfixed
    · simpa [axis, h, not_lt_of_ge hm] using singlet_of_rotation hf (L.low (Nat.pair m j.val)).1
  large m _ h := by
    have he : axis L U m = U.axis m h := by
      funext j
      rw [axis, ite_eq_right (high_ne_zero h), dite_eq_left h]
    rw [he]
    exact U.large m h
  low m hm h j := by
    simpa [axis, hm.ne', not_lt_of_ge h] using L.low (Nat.pair m j.val)

end QG.Scalar.Microscopic.PhysicalBodyAxes
