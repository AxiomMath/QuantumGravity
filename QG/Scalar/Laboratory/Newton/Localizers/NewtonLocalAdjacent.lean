import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicCutoffOscillation
import QG.Scalar.Scattering.Products.OrderedFinite
import QG.Scalar.Scattering.RadialRegistration
import QG.Spectral.Translations

/-! A clipped number commutator bounds a row supported on adjacent occupations. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private orderedCount_wave_same from QG.Scalar.Scattering.Products.OrderedPower
open private boundedSmul from QG.Spectral.Continuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem bounded_on_number_atom (N : Spectrum completedHilbert)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) (m : ℕ) (u : completedHilbert.E) :
    N.bounded f (N.P {(m : ℝ)} u) = f m • N.P {(m : ℝ)} u := by
  let J : Set ℝ := {(m : ℝ)}
  have hJ : MeasurableSet J := measurableSet_singleton _
  have hSymbol : f * ind J = f m • ind J := by
    funext e
    by_cases he : e ∈ J
    · have he' : e = (m : ℝ) := he
      simp only [he', J, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    · simp [ind, he]
  change N.bounded f (N.P J u) = f m • N.P J u
  rw [← boundedInd N hJ, boundedMul N hf (indBB hJ), hSymbol, boundedSmul N _ (indBB hJ)]

private theorem number_atom_bounded (N : Spectrum completedHilbert)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) (m : ℕ) (u : completedHilbert.E) :
    N.P {(m : ℝ)} (N.bounded f u) = f m • N.P {(m : ℝ)} u := by
  have hJ : MeasurableSet ({(m : ℝ)} : Set ℝ) := measurableSet_singleton _
  calc
    _ = N.bounded f (N.P {(m : ℝ)} u) := by
      rw [← boundedInd N hJ, boundedMul N (indBB hJ) hf, boundedMul N hf (indBB hJ), mul_comm]
    _ = _ := bounded_on_number_atom N hf m u

private theorem quarter_number_wave_succ (k : ℕ) :
    wave (Real.pi/2) ((k+1 : ℕ) : ℝ) = Complex.I * wave (Real.pi/2) (k : ℝ) := by
  unfold wave
  rw [show Complex.I * (↑(Real.pi/2 * ((k+1 : ℕ) : ℝ)) : ℂ) =
      (Real.pi : ℂ)/2 * Complex.I + Complex.I * ↑(Real.pi/2 * (k : ℝ)) by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_div_two_mul_I]

/-- A bounded operator supported on adjacent native number sectors raises a
finite count ceiling by at most one. Its clipped commutators give one
linear count price for all input columns. -/
theorem newton_local_adjacent (c : Constants) (A : Op completedHilbert) {C : ℝ} (hC : 0 ≤ C)
    (hBand : ∀ m n : ℕ, ¬(m+1 = n ∨ n+1 = m) →
      (countNumberSector completedSectors m).comp (A.comp (countNumberSector completedSectors n)) = 0)
    (hComm : ∀ L : ℝ, 0 < L → ∀ v : completedHilbert.E,
      let F := (completedSectors.fock c.hbar).number.bounded
        (fun z => wickVertexDyadic_homogeneousCut 1 L (1+|z|))
      ‖F (A v) - A (F v)‖ ≤ C * ‖F v‖) :
    ∀ (n : ℕ) (v : completedHilbert.E), finiteCount (base c) n v →
      finiteCount (base c) (n+1) (A v) ∧ ‖A v‖ ≤ (2*C)*((n : ℝ)+1)*‖v‖ := by
  intro n v hv
  let S := completedSectors
  let N := (S.fock c.hbar).number
  let P := countNumberSector S
  have hBlock (m k : ℕ) (h : ¬(m+1 = k ∨ k+1 = m)) : P m (A (P k v)) = 0 :=
    DFunLike.congr_fun (hBand m k h) v
  have hLow : v ∈ orderedLow S n := by
    intro m hm
    have hvP : N.P (Iic (n : ℝ)) v = v := hv
    have hEmpty : ({(m : ℝ)} : Set ℝ) ∩ Iic (n : ℝ) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨hz₁,hz₂⟩
      have hle : (m : ℝ) ≤ (n : ℝ) := (Set.mem_singleton_iff.mp hz₁) ▸ hz₂
      exact (not_le_of_gt hm) (Nat.cast_le.mp hle)
    change N.P {(m : ℝ)} v = 0
    rw [← hvP, ← mul_apply_eq_comp, ← N.inter _ _ (measurableSet_singleton _) measurableSet_Iic,
      hEmpty]
    exact (lawZero N MeasurableSet.empty v).mp measure_empty
  have hSum : ∑ k ∈ Finset.range (n+1), P k v = v := orderedLow_sum S hLow
  have hOutput : finiteCount (base c) (n+1) (A v) := by
    apply (finiteCount_iff (x := base c) (n+1) (A v)).mpr
    intro m hm
    have hOff : P m (A v) = 0 := by
      rw [← hSum, map_sum, map_sum]
      exact Finset.sum_eq_zero fun k hk => hBlock m k (by
        have hk' := Finset.mem_range.mp hk
        omega)
    have hWave := orderedCount_wave_same S m (A v)
    change S.wave m (P m (A v)) =ᵐ[volume] S.wave m (A v) at hWave
    rw [hOff] at hWave
    exact hWave.symm.trans (wave_zero S m)
  refine ⟨hOutput, ?_⟩
  let L : ℝ := (n : ℝ)+2
  have hL : 0 < L := by unfold L; positivity
  let f : ℝ → ℂ := fun z => wickVertexDyadic_homogeneousCut 1 L (1+|z|)
  let F := N.bounded f
  let B := F.comp A - A.comp F
  let w := wave (Real.pi/2)
  have hf : IsBoundedBorel f := by
    obtain ⟨hMeas, M, hM⟩ := wickVertexDyadic_homogeneousCut_borel (p := 1) zero_le_one L
    rw [max_eq_right hL.le] at hMeas hM
    exact ⟨hMeas.comp (by fun_prop), M, fun z => hM (1+|z|)⟩
  let U := unitaryPhase N (waveBB (Real.pi/2)) (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hFAt (k : ℕ) (hk : k ≤ n+1) : f (k : ℝ) = (1 : ℂ) + (k : ℂ) := by
    have hk' : (k : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast hk
    have hClip : (1 : ℝ)+(k : ℝ) ≤ L := by unfold L; linarith
    simp only [f, wickVertexDyadic_homogeneousCut, Real.rpow_one,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), abs_of_nonneg (by positivity : 0 ≤ 1+(k : ℝ)),
      min_eq_left hClip, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast]
  have hFIn (k : ℕ) (u : completedHilbert.E) : F (P k u) = f k • P k u :=
    bounded_on_number_atom N hf k u
  have hFOut (m : ℕ) (u : completedHilbert.E) : P m (F u) = f m • P m u :=
    number_atom_bounded N hf m u
  have hUIn (k : ℕ) (u : completedHilbert.E) : U (P k u) = w k • P k u :=
    bounded_on_number_atom N (waveBB (Real.pi/2)) k u
  have hUOut (m : ℕ) (u : completedHilbert.E) : P m (U u) = w m • P m u :=
    number_atom_bounded N (waveBB (Real.pi/2)) m u
  have hColumn (k : ℕ) (hk : k ≤ n) :
      B (U (P k v)) = (-Complex.I) • U (A (P k v)) := by
    suffices h : ∀ m : ℕ, P m (B (U (P k v))) = P m ((-Complex.I) • U (A (P k v))) from
      ((wickVertexDyadic_numberSector_sum S (B (U (P k v)))).congr_fun (fun m => (h m).symm)).unique
        (wickVertexDyadic_numberSector_sum S ((-Complex.I) • U (A (P k v))))
    intro m
    let z := P m (A (P k v))
    have hLhs : P m (B (U (P k v))) = (w k * (f m - f k)) • z := by
      rw [hUIn, map_smul, map_smul]
      change w k • P m (F (A (P k v)) - A (F (P k v))) = _
      rw [map_sub, hFOut, hFIn, map_smul, map_smul, ← sub_smul, smul_smul]
    rw [hLhs, map_smul, hUOut, smul_smul]
    change (w k * (f m - f k)) • z = (-Complex.I * w m) • z
    by_cases h : m+1 = k ∨ k+1 = m
    · have hm : m ≤ n+1 := by omega
      congr 1
      rw [hFAt m hm, hFAt k (by omega)]
      rcases h with h | h
      · subst k
        rw [show w ((m+1 : ℕ) : ℝ) = Complex.I * w m from quarter_number_wave_succ m]
        push_cast
        ring
      · subst m
        rw [show w ((k+1 : ℕ) : ℝ) = Complex.I * w k from quarter_number_wave_succ k]
        push_cast
        rw [show (1 : ℂ) + ((k : ℂ)+1) - (1+(k : ℂ)) = 1 by ring, mul_one,
          ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    · rw [show z = 0 from hBlock m k h, smul_zero, smul_zero]
  have hIdentity : B (U v) = (-Complex.I) • U (A v) := by
    rw [← hSum, map_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k hk => hColumn k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  have hFNorm : ‖F‖ ≤ L := by
    refine boundedNorm N hf hL.le fun z => ?_
    unfold f
    rw [wickVertexDyadic_homogeneousCut, Complex.norm_real,
      Real.norm_of_nonneg (le_min (Real.rpow_nonneg (abs_nonneg _) _) hL.le)]
    exact min_le_right _ _
  calc
    ‖A v‖ = ‖B (U v)‖ := by rw [hIdentity, norm_smul, norm_neg, Complex.norm_I, one_mul, U.norm_map]
    _ ≤ C * ‖F (U v)‖ := hComm L hL (U v)
    _ ≤ C * (L * ‖v‖) := by
      apply mul_le_mul_of_nonneg_left _ hC
      rw [← U.norm_map v]
      exact F.le_of_opNorm_le hFNorm (U v)
    _ ≤ (2*C)*((n : ℝ)+1)*‖v‖ := by
      unfold L
      nlinarith only [mul_nonneg (mul_nonneg hC (Nat.cast_nonneg (α := ℝ) n)) (norm_nonneg v)]

end QG.Scalar.Laboratory
