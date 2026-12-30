import QG.Scalar.Scattering.Reserves.FittedFibreSum
import QG.Scalar.Scattering.Reserves.FittedFibreDefectPolar
import QG.Scalar.Scattering.Delay.DelayQuarticFree
import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceDecay

/-! Parseval in the physical axial and parity classes transfers the
uniform splice error to the ambient Fock space and both free ends. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre MomentumBundle)
open private FibreClass fibreClass fibreClass_projection fibreClass_apart from QG.Scalar.Scattering.Reserves.FittedFibreSumPointwise
open private fixedSubspace mem_fixedSubspace fixedSubspaces_orthogonal projection_norm_sq_summable
  from QG.Scalar.Scattering.Delay.DelayOrthogonalPieces
open private positiveDrop positiveProjection_eq from QG.Scalar.Scattering.Reserves.FittedFibreSum
open private delay_number_free_commute from QG.Scalar.Scattering.Delay.DelayQuarticFree
open private momentumBundle_norm_sq from QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceDecay

local notation "K" => internalFibreHilbert

private theorem physicalClass_normSq_hasSum (P : Space3) (v : InternalFibre) :
    HasSum (fun i => ‖fibreClass P i v‖ ^ 2) (‖v‖ ^ 2) := by
  let D := fibreClass P
  have hA (i : FibreClass) : (D i).adjoint = D i := (fibreClass_projection P i).2.star_eq
  have hI (i : FibreClass) (v : InternalFibre) : D i (D i v) = D i v :=
    DFunLike.congr_fun (fibreClass_projection P i).1.eq v
  have hD ⦃i j : FibreClass⦄ (h : i ≠ j) (v : InternalFibre) : D i (D j v) = 0 :=
    DFunLike.congr_fun (fibreClass_apart P i j h) v
  let w (i : FibreClass) : fixedSubspace (D i) := ⟨D i v, (mem_fixedSubspace _ _).mpr (hI i v)⟩
  have hOrtho := fixedSubspaces_orthogonal D hA hD
  have hSum := (projection_norm_sq_summable D hA hI hD v).hasSum
  have hNorm : ‖v‖ ^ 2 = ∑' i, ‖D i v‖ ^ 2 :=
    tendsto_nhds_unique_of_forall ((physicalAxialClass_hasSum P v).norm.pow 2) hSum
      (fun s => hOrtho.norm_sum w s)
  exact hNorm.symm ▸ hSum

/-- A common bound on the class errors gives a squared norm bound on the
whole fibre. The third vector is any common reserve envelope. -/
theorem physicalClass_sum_defect_bound (P : Space3) {C : ℝ}
    (u v w : InternalFibre)
    (h : ∀ i : ℤ × Bool, ‖fibreClass P i u‖ ≤ C * (‖fibreClass P i v‖ + ‖fibreClass P i w‖)) :
    ‖u‖ ^ 2 ≤ 2 * C ^ 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have hu := physicalClass_normSq_hasSum P u
  have hv := physicalClass_normSq_hasSum P v
  have hw := physicalClass_normSq_hasSum P w
  have hsum := (hv.add hw).mul_left (2 * C ^ 2)
  have hi (i : FibreClass) : ‖fibreClass P i u‖ ^ 2 ≤
      2 * C ^ 2 * (‖fibreClass P i v‖ ^ 2 + ‖fibreClass P i w‖ ^ 2) := by
    calc
      _ ≤ (C * (‖fibreClass P i v‖ + ‖fibreClass P i w‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (h i) 2
      _ ≤ _ := by
        have h₂ : (‖fibreClass P i v‖ + ‖fibreClass P i w‖) ^ 2 ≤
            2 * (‖fibreClass P i v‖ ^ 2 + ‖fibreClass P i w‖ ^ 2) :=
          by nlinarith [sq_nonneg (‖fibreClass P i v‖ - ‖fibreClass P i w‖)]
        rw [mul_pow, mul_comm (2 : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg C)
  have hs := hu.summable.tsum_le_tsum hi hsum.summable
  rwa [hu.tsum_eq, hsum.tsum_eq] at hs

private theorem bundle_defect_bound {d : ℝ} (f g r : MomentumBundle)
    (h : ∀ᵐ P ∂volume, ‖f P‖ ^ 2 ≤ d * (‖g P‖ ^ 2 + ‖r P‖ ^ 2)) :
    ‖f‖ ^ 2 ≤ d * (‖g‖ ^ 2 + ‖r‖ ^ 2) := by
  have integrable_sq (w : MomentumBundle) : Integrable (fun P => ‖w P‖ ^ 2) volume :=
    (Lp.memLp w).integrable_norm_pow (by norm_num)
  have hi := integral_mono_ae (integrable_sq f) (((integrable_sq g).add (integrable_sq r)).const_mul d) h
  change (∫ P, ‖f P‖ ^ 2) ≤ ∫ P, d * (‖g P‖ ^ 2 + ‖r P‖ ^ 2) at hi
  rwa [integral_const_mul, integral_add (integrable_sq g) (integrable_sq r),
    ← momentumBundle_norm_sq, ← momentumBundle_norm_sq, ← momentumBundle_norm_sq] at hi

private theorem fibreClass_adjoint_defect (P : Space3) (i : FibreClass) (A Z L : Op K)
    (h : A * fibreClass P i = L) (v : InternalFibre) :
    fibreClass P i ((A.adjoint - Z) v) = (L.adjoint - fibreClass P i * Z) v := by
  have hK : star (fibreClass P i) = fibreClass P i := (fibreClass_projection P i).2.star_eq
  have hA : fibreClass P i * A.adjoint = L.adjoint := by
    simpa only [star_mul, hK, ContinuousLinearMap.star_eq_adjoint] using congrArg star h
  rw [sub_apply, sub_apply, map_sub, ← hA]
  rfl

private theorem fibreClass_defect_from_estimates {C : ℝ} (hC : 0 ≤ C)
    (P : Space3) (X Z A Y : Op K) (L R : FibreClass → Op K)
    (hA : ∀ i, A * fibreClass P i = L i)
    (hR : ∀ i v, ‖R i v‖ ≤ ‖fibreClass P i (Y v)‖)
    (hL : ∀ i v, ‖((L i).adjoint - fibreClass P i * Z) v‖ ≤
      C * (‖((fibreClass P i * X) - (fibreClass P i * Z)) v‖ + ‖R i v‖))
    (v : InternalFibre) :
    ‖(A.adjoint - Z) v‖ ^ 2 ≤ 2 * C ^ 2 * (‖(X - Z) v‖ ^ 2 + ‖Y v‖ ^ 2) := by
  apply physicalClass_sum_defect_bound P
  intro i
  rw [fibreClass_adjoint_defect P i A Z (L i) (hA i)]
  refine (hL i v).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (hR i v)) hC)
  rw [sub_apply, sub_apply, map_sub]
  exact le_rfl

set_option maxHeartbeats 950000 in
/-- Transfer the classwise norm comparisons to the original x.H. The
reserve input can be the sum itself or a physical reserve projection
whose class restrictions dominate the local reserve fields. -/
theorem fittedFibreAdjoint_decaysOnFree_of_classBounds
    {c : Constants} (x : Realized c) (F T U S : Op x.H)
    (hFVac : F * x.F.number.P {(0 : ℝ)} = 0)
    (hUVac : U * x.F.number.P {(0 : ℝ)} = 0)
    (hAdj : Commute F.adjoint (x.F.number.P {(0 : ℝ)}))
    (hTN : Commute T (x.F.number.P {(0 : ℝ)}))
    (hUN : Commute U (x.F.number.P {(0 : ℝ)}))
    (hSN : Commute S (x.F.number.P {(0 : ℝ)}))
    (A X Z Y : Space3 → Op K) (L R : ℤ → Bool → Space3 → Op K)
    (hArep : ∀ v, trialPositiveBundle x (trialPositiveRestrict x F.adjoint hAdj v) =ᵐ[volume]
      fun P => (A P).adjoint (trialPositiveBundle x v P))
    (hXrep : ∀ v, trialBundleLift x (trialPositiveRestrict x T hTN) v =ᵐ[volume] fun P => X P (v P))
    (hZrep : ∀ v, trialBundleLift x (trialPositiveRestrict x U hUN) v =ᵐ[volume] fun P => Z P (v P))
    (hYrep : ∀ v, trialBundleLift x (trialPositiveRestrict x S hSN) v =ᵐ[volume] fun P => Y P (v P))
    (hA : ∀ᵐ P ∂volume, ∀ s odd, A P * fibreClass P (s, odd) = L s odd P)
    {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ᵐ P ∂volume, ∀ s odd v, ‖R s odd P v‖ ≤ ‖fibreClass P (s, odd) (Y P v)‖)
    (hL : ∀ᵐ P ∂volume, ∀ s odd v, let D := fibreClass P (s, odd)
      ‖((L s odd P).adjoint - D * Z P) v‖ ≤ C * (‖((D * X P) - (D * Z P)) v‖ + ‖R s odd P v‖))
    (hTrialDiff : CellFrame.decaysOnFree x (T - U)) (hReserve : CellFrame.decaysOnFree x S) :
    CellFrame.decaysOnFree x (F.adjoint - U) := by
  let J := trialPositiveBundle x
  let Tp := trialPositiveRestrict x T hTN
  let Up := trialPositiveRestrict x U hUN
  let Sp := trialPositiveRestrict x S hSN
  let Ap := trialPositiveRestrict x F.adjoint hAdj
  let N := x.F.number.P {(0 : ℝ)}
  have hNStar : IsSelfAdjoint N := x.F.number.symm _ (measurableSet_singleton _)
  change F * N = 0 at hFVac
  change U * N = 0 at hUVac
  have hF0 : F.adjoint * N = 0 := by
    change Commute F.adjoint N at hAdj
    rw [hAdj.eq]
    simpa only [star_mul, hNStar.star_eq, ContinuousLinearMap.star_eq_adjoint, star_zero] using congrArg star hFVac
  have hE : (F.adjoint - U) * N = 0 := by rw [sub_mul, hF0, hUVac, sub_zero]
  have hBound (v : trialPositive x) :
      ‖(F.adjoint - U) (v : x.H.E)‖ ^ 2 ≤
        2 * C ^ 2 * (‖(T - U) (v : x.H.E)‖ ^ 2 + ‖S (v : x.H.E)‖ ^ 2) := by
    let f := J (Ap v) - J (Up v)
    let g := J (Tp v) - J (Up v)
    let r := J (Sp v)
    have hX : J (Tp v) =ᵐ[volume] fun P => X P (J v P) := by
      rw [← trialBundleLift_apply x Tp]
      exact hXrep (J v)
    have hZ : J (Up v) =ᵐ[volume] fun P => Z P (J v P) := by
      rw [← trialBundleLift_apply x Up]
      exact hZrep (J v)
    have hY : J (Sp v) =ᵐ[volume] fun P => Y P (J v P) := by
      rw [← trialBundleLift_apply x Sp]
      exact hYrep (J v)
    have hh : ∀ᵐ P ∂volume, ‖f P‖ ^ 2 ≤ 2 * C ^ 2 * (‖g P‖ ^ 2 + ‖r P‖ ^ 2) := by
      filter_upwards [Lp.coeFn_sub (J (Ap v)) (J (Up v)), Lp.coeFn_sub (J (Tp v)) (J (Up v)),
        hArep v, hX, hZ, hY, hA, hR, hL] with P hf hg ha hx hz hy hA' hR' hL'
      change f P = J (Ap v) P - J (Up v) P at hf
      change g P = J (Tp v) P - J (Up v) P at hg
      change J (Ap v) P = (A P).adjoint (J v P) at ha
      rw [hf, hg, ha, hx, hz, show r P = Y P (J v P) from hy]
      exact fibreClass_defect_from_estimates hC P (X P) (Z P) (A P) (Y P)
        (fun i => L i.1 i.2 P) (fun i => R i.1 i.2 P)
        (fun i => hA' i.1 i.2) (fun i => hR' i.1 i.2) (fun i => hL' i.1 i.2) (J v P)
    have h := bundle_defect_bound f g r hh
    change ‖J (Ap v) - J (Up v)‖ ^ 2 ≤
      2 * C ^ 2 * (‖J (Tp v) - J (Up v)‖ ^ 2 + ‖J (Sp v)‖ ^ 2) at h
    rw [← J.map_sub, ← J.map_sub, J.norm_map, J.norm_map, J.norm_map] at h
    exact h
  intro out v
  let u := positiveDrop x v
  have hFree (t : ℝ) : N (x.F.free t (u : x.H.E)) = 0 := by
    rw [delay_number_free_commute {(0 : ℝ)} (measurableSet_singleton _) t, show N (u : x.H.E) = 0 from u.property, map_zero]
  have hDiff t : (F.adjoint - U) (x.F.free t (u : x.H.E)) = (F.adjoint - U) (x.F.free t v) := by
    rw [positiveProjection_eq, map_sub, map_sub,
      ← delay_number_free_commute (N := {(0 : ℝ)}) (measurableSet_singleton _) t v,
      show (F.adjoint - U) (N (x.F.free t v)) = 0 from DFunLike.congr_fun hE _, sub_zero]
  have hlim := (((hTrialDiff out (u : x.H.E)).norm.pow 2).add
    ((hReserve out (u : x.H.E)).norm.pow 2)).const_mul (2 * C ^ 2)
  simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_zero] at hlim
  have hlim₂ : Tendsto (fun t => ‖(F.adjoint - U) (x.F.free t v)‖ ^ 2)
      (if out then atTop else atBot) (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun t => by
      rw [← hDiff t]
      exact hBound ⟨x.F.free t (u : x.H.E), hFree t⟩) hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hlim₂.sqrt

/-- On the positive momentum bundle, one threshold controls every
axial/parity splice. The ambient adjoint then decays at both free ends
whenever the projected trial-minus-target and reserve envelope do. -/
theorem fittedFibreAdjoint_decaysOnFree_of_splices
    {c : Constants} (x : Realized c) (F T U S : Op x.H)
    (hFVac : F * x.F.number.P {(0 : ℝ)} = 0)
    (hUVac : U * x.F.number.P {(0 : ℝ)} = 0)
    (hAdj : Commute F.adjoint (x.F.number.P {(0 : ℝ)}))
    (hTN : Commute T (x.F.number.P {(0 : ℝ)}))
    (hUN : Commute U (x.F.number.P {(0 : ℝ)}))
    (hSN : Commute S (x.F.number.P {(0 : ℝ)}))
    (A X Z Y : Space3 → Op K) (L R Q B : ℤ → Bool → Space3 → Op K)
    (hArep : ∀ v, trialPositiveBundle x (trialPositiveRestrict x F.adjoint hAdj v) =ᵐ[volume]
      fun P => (A P).adjoint (trialPositiveBundle x v P))
    (hXrep : ∀ v, trialBundleLift x (trialPositiveRestrict x T hTN) v =ᵐ[volume] fun P => X P (v P))
    (hZrep : ∀ v, trialBundleLift x (trialPositiveRestrict x U hUN) v =ᵐ[volume] fun P => Z P (v P))
    (hYrep : ∀ v, trialBundleLift x (trialPositiveRestrict x S hSN) v =ᵐ[volume] fun P => Y P (v P))
    (hA : ∀ᵐ P ∂volume, ∀ s odd, A P * (physicalAxialAction P).classProjection (-s) odd = L s odd P)
    (hR : ∀ᵐ P ∂volume, ∀ s odd v,
      ‖R s odd P v‖ ≤ ‖(physicalAxialAction P).classProjection (-s) odd (Y P v)‖)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hSplice : ∀ᵐ P ∂volume, ∀ s odd,
      let D := (physicalAxialAction P).classProjection (-s) odd
      FourReserveCellPolar (D * X P) (D * Z P) (R s odd P) (Q s odd P) (B s odd P) a ∧
        (L s odd P).adjoint * L s odd P = D * X P ∧
        L s odd P * (L s odd P).adjoint = D * Z P ∧
        L s odd P * Q s odd P = B s odd P)
    (hTrialDiff : CellFrame.decaysOnFree x (T - U)) (hReserve : CellFrame.decaysOnFree x S) :
    CellFrame.decaysOnFree x (F.adjoint - U) := by
  obtain ⟨C, hC, hEstimate⟩ := fittedFibreSplice_adjoint_error ha
  refine fittedFibreAdjoint_decaysOnFree_of_classBounds x F T U S hFVac hUVac hAdj hTN hUN hSN
    A X Z Y L R hArep hXrep hZrep hYrep hA hC hR ?_ hTrialDiff hReserve
  filter_upwards [hSplice] with P hP
  intro s odd v
  obtain ⟨hp, hi, hf, hq⟩ := hP s odd
  exact hEstimate _ _ _ _ _ _ hp hi hf hq v

end QG.Scalar.Scattering
