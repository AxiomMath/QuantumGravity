import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftChargeTransport
import QG.Scalar.Dynamics.Radiation.Counting.LargeRawMoments

/-! Upper RMS graph transport through the actual normalized charge word. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral
open private graphBound_add_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry
open private upper_raw_normalized from QG.Scalar.Dynamics.Radiation.Counting.LargeRawMoments

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
    {e : Canonical.Background x} {d : History} {L b : ℕ → ℝ}
    {y grad : ℕ → Amp} {r : Amp} {F : ℝ → Amp → ℝ}

private theorem softUpperSuffix_raw_bound {l δ : ℝ} (hl : 1 ≤ l) (hδ : δ ≤ 1/16) :
    l^(-1+1/16:ℝ)*l^δ ≤ l^(-(7/8:ℝ)) := by
  rw [← Real.rpow_add (zero_lt_one.trans_le hl)]
  exact Real.rpow_le_rpow_of_exponent_le hl (by linarith)

private theorem softUpperSuffix_normalized_bound {l t : ℝ} (hl : 1 ≤ l)
    (ht : l^(-(1/8:ℝ)) < |t|) : (t^2)⁻¹ * l^(-(7/8:ℝ)) ≤ 2 := by
  calc
    _ ≤ (l*t^2)⁻¹ + (t^2)⁻¹ * l^(-(7/8:ℝ)) :=
      le_add_of_nonneg_left (inv_nonneg.mpr (mul_nonneg (zero_le_one.trans hl) (sq_nonneg _)))
    _ ≤ 2 * l^(-(1/16:ℝ)) := upper_raw_normalized hl ht
    _ ≤ 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos hl (show -(1/16:ℝ) ≤ 0 by norm_num))
        (show (0:ℝ) ≤ 2 by norm_num)

set_option maxHeartbeats 1200000 in
/-- Upper RMS time insertion at every reached suffix. Higher initial energy
orders allow an arbitrarily small positive exponent in the tangent graph bound. -/
theorem softUpperSuffix_clockReachedTime (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hEnd : FittedEndpoint e d L b y grad F) (hsmall : SmallSignal L b)
    (hr : Canonical.ReturnWave e d r) (hs : Tendsto (countScale L b) atTop atTop)
    (v : ℕ → x.H.E) (V : ℕ → Unitary x.H x.H) :
    let E := (S.fock c.hbar).energy
    let l : Filter ℕ := atTop ⊓ 𝓟 {n | |b n| ≤ L n ^ (-(1/8:ℝ))}ᶜ
    (∀ k : ℕ, ∀ᶠ n in l, E.graphBound k (V n S.vac) (L n ^ (1/(32*((k:ℝ)+1))))) →
    (∀ k : ℕ, ∀ᶠ n in l,
      E.graphBound k ((fittedFrame f S (L n) (b n) (y n)).symm (v n) - V n S.vac)
        (L n ^ (-(1/16:ℝ)))) →
    (∀ m : ℕ, ∃ k : ℕ, ∀ᶠ n in l, ∀ (u : x.H.E) (H : ℝ), E.graphBound k u H →
      ClockRawTimeComparison f S (L n) (b n) (y n) (grad n) (F (L n) (y n))
        u m (L n ^ (-1+1/16:ℝ)*H)) →
    ∀ k : ℕ, ∀ᶠ n in l,
      ClockReachedTime f S (L n) (b n) (y n) (grad n) (F (L n) (y n)) (v n) k
        (L n ^ (-(7/8:ℝ))) := by
  intro E l hTangent hInitial hRaw
  let Jf (n : ℕ) := fittedFrame f S (L n) (b n) (y n)
  let C (n : ℕ) : Four := L n • (F (L n) (y n), flux (y n))
  let A (n : ℕ) := chargeCoordinateSpectrum x.C.charge
    (T := fun p : Four => (b n ^ 2)⁻¹ • (p - C n)) (by fun_prop)
  have hl : l ≤ atTop := inf_le_left
  have hL := (hsmall.1.eventually_ge_atTop 1).filter_mono hl
  have hb := (hsmall.2.eventually self_mem_nhdsWithin).filter_mono hl
  have hCount := (hs.eventually_ge_atTop 1).filter_mono hl
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  have hUpper : ∀ᶠ n in l, L n ^ (-(1/8:ℝ)) < |b n| := by
    dsimp only [l]
    rw [eventually_inf_principal]
    exact Eventually.of_forall fun _ h => lt_of_not_ge h
  have hAbsorb : ∀ {δ : ℝ}, 0 < δ → ∀ K : ℝ, ∀ᶠ n in l, K ≤ L n ^ δ := by
    intro δ hδ K
    exact (((tendsto_rpow_atTop hδ).comp hsmall.1).eventually_ge_atTop K).filter_mono hl
  choose D hD hVert using fittedClock_vertical_price (c := c) S
  choose B hB hWeights using fun m => hEnd.weights hr hsmall.2 m
  have hFull : ∀ length m : ℕ, ∀ δ > (0 : ℝ), ∀ᶠ n in l,
      ∀ (ys : List Index) {u : x.H.E}, ys.length ≤ length →
        fieldGraphs (A n) (v n) ys (Jf n u) → E.graphBound m u (L n ^ δ) := by
    intro length
    induction length with
    | zero =>
      intro m δ hδ
      obtain ⟨p₀,hp₀⟩ := exists_nat_ge (2/δ)
      let p := max m p₀
      have hp : (m:ℝ) ≤ p := Nat.cast_le.mpr (le_max_left _ _)
      have hδp : 2 ≤ δ*(p:ℝ) := by
        rw [mul_comm]
        exact (div_le_iff₀ hδ).mp (hp₀.trans (Nat.cast_le.mpr (le_max_right _ _)))
      have hExp : 1/(32*((p:ℝ)+1)) ≤ δ/2 := by
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith only [hδp,hδ.le]
      filter_upwards [hTangent p,hInitial m,hL,hAbsorb (half_pos hδ) 2]
        with n hTangent hInitial hLn hTwo
      intro ys u hLen hG
      cases ys with
      | nil =>
        have hEq : Jf n u = v n := hG
        have hu : u = (Jf n).symm (v n) := by rw [← hEq, LinearIsometryEquiv.symm_apply_apply]
        obtain ⟨z,hz,hzN⟩ := hTangent
        obtain ⟨w,hw,hwN⟩ := powerMono hE hp hz
        have hTV : E.graphBound m (V n S.vac) (L n ^ (δ/2)) := by
          exact ⟨w,hw,hwN.trans (hzN.trans (Real.rpow_le_rpow_of_exponent_le hLn hExp))⟩
        have hSum := graphBound_add_rare hInitial hTV
        rw [sub_add_cancel,← hu] at hSum
        apply graphBound_mono_carry E hSum
        calc
          _ ≤ L n ^ (δ/2) + L n ^ (δ/2) := add_le_add
            (Real.rpow_le_rpow_of_exponent_le hLn (by linarith)) le_rfl
          _ = 2 * L n ^ (δ/2) := by ring
          _ ≤ L n ^ (δ/2) * L n ^ (δ/2) := mul_le_mul_of_nonneg_right hTwo
            (Real.rpow_nonneg (zero_le_one.trans hLn) _)
          _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hLn),add_halves]
      | cons i ys => simp at hLen
    | succ length ih =>
      intro m δ hδ
      let θ := min (δ/2) (1/16)
      have hθ : 0 < θ := lt_min (half_pos hδ) (by norm_num)
      obtain ⟨k,hGetRaw⟩ := hRaw m
      let K := D m * B m + 3
      filter_upwards [ih k θ hθ,ih (m+1) θ hθ,hGetRaw,hL,hb,hCount,hUpper,
        hAbsorb (half_pos hδ) K,(hWeights m).filter_mono hl,(hWeights 0).filter_mono hl]
        with n hP₀ hP₁ hGetRaw hLn hbₙ hCount hUp hK hW hW₁
      intro ys u hLen hG
      have hL₀ := zero_lt_one.trans_le hLn
      have hRate : L n ^ θ ≤ L n ^ (δ/2) :=
        Real.rpow_le_rpow_of_exponent_le hLn (min_le_left _ _)
      cases ys with
      | nil =>
        obtain ⟨z,hz,hN⟩ := hP₁ [] (by simp) hG
        obtain ⟨w,hw,hwN⟩ := powerMono hE
          (show (m:ℝ) ≤ ((m+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ m) hz
        exact ⟨w,hw,hwN.trans (hN.trans (hRate.trans
          (Real.rpow_le_rpow_of_exponent_le hLn (by linarith))))⟩
      | cons i ys =>
        have hLen' : ys.length ≤ length := by simpa only [List.length_cons,Nat.succ_le_succ_iff] using hLen
        obtain ⟨u',hTail,hLast⟩ := hG
        let a := (Jf n).symm u'
        have ha : Jf n a = u' := (Jf n).apply_symm_apply u'
        have hTail' : fieldGraphs (A n) (v n) ys (Jf n a) := by rwa [ha]
        obtain ⟨z,hz,hzN⟩ := hP₁ ys hLen' hTail'
        have hCompare := softCharge_raw_mono (softUpperSuffix_raw_bound hLn (min_le_right (δ/2) _))
          (hGetRaw a (L n ^ θ) (hP₀ ys hLen' hTail'))
        have hb₀ : b n ≠ 0 := hbₙ
        have hR₀ : 0 ≤ L n ^ (-(7/8:ℝ)) := Real.rpow_nonneg hL₀.le _
        obtain ⟨q,g,hq,hg,hError⟩ := fittedClock_pointwise_step f S hF m hL₀ hb₀
          (y n) (grad n) (F (L n) (y n)) (hEnd.1.1 n) hW.1 hW.2.1
          (fun j => (hW₁.2.2.2 j).1) (fun j => (hW.2.2.2 j).1) hR₀ hz hCompare i
        obtain ⟨g',w,hg',hw,hwN⟩ := hVert m (b n) (y n) (grad n) hW.2.1 hW.2.2.1
          (fun j => (hW₁.2.2.2 j).1) hW.2.2.2 i hz
        have hG' : g' = g := graphUnique hg' hg
        rw [hG'] at hw
        have hDB : 0 ≤ D m * B m := mul_nonneg (hD m).le (hB m)
        have hVertical : E.graphBound m g (D m * B m * L n ^ θ) :=
          ⟨w,hw,hwN.trans (mul_le_mul_of_nonneg_left hzN hDB)⟩
        have hu : q = u := by
          apply (Jf n).injective
          have hLast' : Graph (A n i).operator (Jf n a) (Jf n u) := by rwa [ha]
          exact graphUnique hq hLast'
        have hInv : (L n * b n^2)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr hCount
        have hError' : E.graphBound m (q-g) (L n ^ θ + 2) := graphBound_mono_carry E hError
          (add_le_add ((mul_le_mul hInv hzN (norm_nonneg z) (by norm_num)).trans_eq (one_mul _))
            (softUpperSuffix_normalized_bound hLn hUp))
        have hAdd := graphBound_add_rare hError' hVertical
        rw [sub_add_cancel,hu] at hAdd
        apply graphBound_mono_carry E hAdd
        have hθ₁ := Real.one_le_rpow hLn hθ.le
        have hK₀ : 0 ≤ K := by dsimp only [K]; linarith
        calc
          _ ≤ K * L n ^ θ := by dsimp only [K]; nlinarith only [hθ₁]
          _ ≤ K * L n ^ (δ/2) := mul_le_mul_of_nonneg_left hRate hK₀
          _ ≤ L n ^ (δ/2) * L n ^ (δ/2) := mul_le_mul_of_nonneg_right hK
            (Real.rpow_nonneg hL₀.le _)
          _ = _ := by rw [← Real.rpow_add hL₀,add_halves]
  intro k
  have hOne : ∀ m < k, ∀ᶠ n in l, ∀ (ys : List Index) {u : x.H.E}, m + ys.length < k →
      fieldGraphs (A n) (v n) ys (Jf n u) →
      ClockRawTimeComparison f S (L n) (b n) (y n) (grad n) (F (L n) (y n))
        u m (L n ^ (-(7/8:ℝ))) := by
    intro m _
    obtain ⟨k',hGetRaw⟩ := hRaw m
    filter_upwards [hFull k k' (1/16) (by norm_num),hGetRaw,hL] with n hBound hGetRaw hLn
    intro ys u hLen hG
    exact softCharge_raw_mono (softUpperSuffix_raw_bound hLn le_rfl)
      (hGetRaw u _ (hBound ys (by omega) hG))
  have hAll := (Finset.range k).eventually_all.mpr (fun m hm => hOne m (Finset.mem_range.mp hm))
  filter_upwards [hAll] with n hAll
  intro m ys u hLen hG
  exact hAll m (Finset.mem_range.mpr (by omega)) ys hLen hG

end QG.Scalar.Dynamics.Radiation
