import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateDoubleMarker
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingComplement
import QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead

/-! Measurable physical representatives of the marked Bose filling digits. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct QG.Canonical.ReserveFibre QG.Boson
open scoped Classical

namespace QG.Scalar.Binding.PrivatePhysicalFill

open private ae_occupation_iff measurable_sigmaBranch coord coord_measurable coord_ae
  from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
open private constraints_congr from QG.Boson.Completion

variable {c : Constants} {radius : Radius} (x : Realized c) (p : Body.Calibration radius)
  (a : Cell) {C τ : ℝ} {n l d : ℕ}

private theorem exists_representative (v : x.H.E)
    (hv : PrivateDoubleMarker.Marked x p a C τ n l v) :
    ∃ f : Occupation → ℂ, Measurable f ∧
      (f =ᵐ[occupationMeasure] fun q => x.F.wave q.1 v q.2.1 q.2.2) ∧
      ∀ q, f q ≠ 0 →
        q.1 = n + l + 3 ∧ PrivateMarkedShell.conclusions p c a C τ q.2.1 q.2.2 := by
  have hraw : ∀ᵐ q ∂occupationMeasure, x.F.wave q.1 v q.2.1 q.2.2 ≠ 0 →
      q.1 = n + l + 3 ∧ PrivateMarkedShell.conclusions p c a C τ q.2.1 q.2.2 := by
    apply ae_occupation_iff.mpr
    rintro ⟨j, σ⟩
    by_cases hj : j = n + l + 3
    · exact (hv.2.2.1 j).mono fun k hk hne => ⟨hj, hk σ hne⟩
    · exact (hv.2.1 j hj).mono fun k hk hne => (hne (congrFun hk σ)).elim
  have hgood : ∀ᵐ q ∂occupationMeasure, coord x v q ≠ 0 →
      q.1 = n + l + 3 ∧ PrivateMarkedShell.conclusions p c a C τ q.2.1 q.2.2 := by
    filter_upwards [hraw, coord_ae x v] with q hq hcoord hne
    change coord x v q = x.F.wave q.1 v q.2.1 q.2.2 at hcoord
    exact hq (hcoord ▸ hne)
  obtain ⟨N, hsub, hN, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  have hout : ∀ᵐ q ∂occupationMeasure, q ∈ Nᶜ :=
    ae_iff.mpr (by simpa using hnull)
  let f := Nᶜ.indicator (coord x v)
  have hf : f =ᵐ[occupationMeasure] coord x v :=
    hout.mono fun q hq => indicator_of_mem hq _
  refine ⟨f, (coord_measurable x v).indicator hN.compl, hf.trans (coord_ae x v), ?_⟩
  intro q hne
  have hq : q ∈ Nᶜ := by
    by_contra hn
    exact hne (indicator_of_notMem hn _)
  have hs : coord x v q ≠ 0 →
      q.1 = n + l + 3 ∧ PrivateMarkedShell.conclusions p c a C τ q.2.1 q.2.2 :=
    not_not.mp fun hn => hq (hsub hn)
  exact hs (ne_of_eq_of_ne (indicator_of_mem hq _).symm hne)

variable (V : Iso (Dits d) x.H) (hV : ∀ v, PrivateDoubleMarker.Marked x p a C τ n l (V v))

/-- The physical filling, extended by zero to all unused digit indices. -/
def fill (j i : ℕ) : Sector j := fun k σ =>
  if hi : i < d then (exists_representative x p a (V (ket ⟨i, hi⟩)) (hV _)).choose ⟨j, k, σ⟩
  else 0

theorem fill_zero (j i : ℕ) (hi : d ≤ i) : fill x p a V hV j i = 0 := by
  funext k σ
  simp [fill, hi.not_gt]

private theorem fillingWave_eq (i : Fin d) :
    MovingComplement.fillingWave (fill x p a V hV) i =
      (exists_representative x p a (V (ket i)) (hV _)).choose := by
  funext q
  rcases q with ⟨j, k, σ⟩
  change fill x p a V hV j i k σ = _
  rw [fill, dite_eq_left i.isLt]

theorem fillingWave_measurable (i : ℕ) :
    Measurable (MovingComplement.fillingWave (fill x p a V hV) i) := by
  by_cases hi : i < d
  · rw [show i = ((⟨i, hi⟩ : Fin d) : ℕ) from rfl, fillingWave_eq x p a V hV]
    exact (exists_representative x p a (V (ket ⟨i, hi⟩)) (hV _)).choose_spec.1
  · have hzero : MovingComplement.fillingWave (fill x p a V hV) i = 0 := by
      funext q
      change fill x p a V hV q.1 i q.2.1 q.2.2 = 0
      rw [fill_zero x p a V hV q.1 i (Nat.le_of_not_gt hi)]
      rfl
    rw [hzero]
    exact measurable_const

theorem fill_measurable (j i : ℕ) :
    Measurable (fun z : Shell j × Spins j => fill x p a V hV j i z.1 z.2) :=
  (fillingWave_measurable x p a V hV i).comp (measurable_sigmaBranch j)

theorem fillingWave_ae (i : Fin d) :
    MovingComplement.fillingWave (fill x p a V hV) i =ᵐ[occupationMeasure]
      fun q => x.F.wave q.1 (V (ket i)) q.2.1 q.2.2 := by
  rw [fillingWave_eq x p a V hV]
  exact (exists_representative x p a (V (ket i)) (hV _)).choose_spec.2.1

theorem fill_ae (i : Fin d) (j : ℕ) :
    fill x p a V hV j i =ᵐ[volume] x.F.wave j (V (ket i)) := by
  have hσ (σ : Spins j) : ∀ᵐ k ∂(volume : Measure (Shell j)),
      fill x p a V hV j i k σ = x.F.wave j (V (ket i)) k σ :=
    ae_occupation_iff.mp (fillingWave_ae x p a V hV i) ⟨j, σ⟩
  exact (ae_all_iff.mpr hσ).mono fun _ hk => funext hk

theorem fill_support {j i : ℕ} {k : Shell j} {σ : Spins j}
    (hne : fill x p a V hV j i k σ ≠ 0) :
    j = n + l + 3 ∧ PrivateMarkedShell.conclusions p c a C τ k σ := by
  by_cases hi : i < d
  · rw [fill, dite_eq_left hi] at hne
    exact (exists_representative x p a (V (ket ⟨i, hi⟩)) (hV _)).choose_spec.2.2 _ hne
  · exact (hne (congrFun (congrFun (fill_zero x p a V hV j i (Nat.le_of_not_gt hi)) k) σ)).elim

theorem fill_valid (j i : ℕ) : SymmetricSector (fill x p a V hV j i) := by
  by_cases hi : i < d
  · let u := V (ket (⟨i, hi⟩ : Fin d))
    have he : fill x p a V hV j i =ᵐ[volume] x.F.wave j u :=
      fill_ae x p a V hV ⟨i, hi⟩ j
    exact ⟨fun σ => ((x.F.valid j u).1 σ).ae_eq (he.symm.mono fun k hk => congrFun hk σ),
      constraints_congr he.symm (x.F.valid j u).2⟩
  · rw [fill_zero x p a V hV j i (Nat.le_of_not_gt hi)]
    exact ⟨fun _ => MemLp.zero, fun _ => ae_of_all _ fun _ _ => rfl,
      ae_of_all _ fun k _ j => screen_zero (k j)⟩

theorem fill_memLp (i : Fin d) :
    MemLp (MovingComplement.fillingWave (fill x p a V hV) i) 2 occupationMeasure :=
  (Lp.memLp (OccupationRead.read x (V (ket i)))).ae_eq
    ((OccupationRead.read_ae x (V (ket i))).trans (fillingWave_ae x p a V hV i).symm)

theorem toLp_eq_read (i : Fin d) :
    (fill_memLp x p a V hV i).toLp _ = OccupationRead.read x (V (ket i)) :=
  Lp.ext ((fill_memLp x p a V hV i).coeFn_toLp.trans
    ((fillingWave_ae x p a V hV i).trans (OccupationRead.read_ae x (V (ket i))).symm))

theorem filling : MovingComplement.Filling d (fill x p a V hV) where
  memLp := fill_memLp x p a V hV
  orthonormal := by
    simp only [toLp_eq_read]
    exact ((EuclideanSpace.basisFun (Fin d) ℂ).orthonormal.comp_linearIsometry V).comp_linearIsometry
      (OccupationRead.read x)

theorem fillingSupported {first : ℕ} {E : ℝ} {P : Space3}
    (hz : a.fibreDomain first E P)
    (hmargin : C * a.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.dyad / 2000) :
    MovingComplement.FillingSupported c E P d (fill x p a V hV) := by
  intro i q hne
  have hs := (fill_support x p a V hV hne).2
  have hm : ‖HardFibreProduct.remainderMomentum c q‖ ≤ C * a.scale ^ (-1 + 2 * τ : ℝ) :=
    hs.1.2.2.2.2.1
  exact HardFibreProduct.recoilCut_of_fibreDomain hz (hm.trans hmargin)


end QG.Scalar.Binding.PrivatePhysicalFill
