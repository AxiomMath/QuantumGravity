import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSpectralBlock
import QG.Scalar.Scattering.LowerClock.LowerGainShift
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseTails

/-! A commutator bound from finite propagation across free-energy intervals. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Recognition QG.Scalar.Fields

open private boundedSmul boundedSub bbSub from QG.Spectral.Continuous
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
open private trialEnergyClamp trialEnergyClamp_bounded from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private freeEnergyCap_commutes from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseTails
open private rareReturn_energy_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftSupport

variable {c : Constants} {x : Realized c}

private theorem lowerGain_clamp_center {b : ℝ} (hb : 0 < b) {S : Set ℝ}
    (hS : MeasurableSet S) {d L : ℝ} (hL : 0 ≤ L)
    (h : ∀ e ∈ S, |e-d| ≤ L) {v : x.H.E} (hv : x.F.energy.P S v = v) :
    ‖coarseFreeEnergy x b v - (trialEnergyClamp b d : ℂ) • v‖ ≤ L * ‖v‖ := by
  let f : ℝ → ℂ := fun e => (trialEnergyClamp b e : ℂ)
  let z : ℂ := (trialEnergyClamp b d : ℂ)
  have hf : IsBoundedBorel f := trialEnergyClamp_bounded hb
  have hz : IsBoundedBorel (fun _ : ℝ => z) := bbConst z
  have he : x.F.energy.bounded (f - fun _ => z) v = coarseFreeEnergy x b v - z • v := by
    rw [boundedSub _ hf hz, show (fun _ : ℝ => z) = z • (1 : ℝ → ℂ) by ext; simp,
      boundedSmul _ _ bbOne, boundedOne]
    rfl
  rw [← he]
  refine wickVertexDyadic_norm_on_event _ hS (bbSub hf hz) hL (fun e he => ?_) hv
  change ‖(trialEnergyClamp b e : ℂ) - (trialEnergyClamp b d : ℂ)‖ ≤ L
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ (h e he)
  unfold trialEnergyClamp
  calc
    _ ≤ |min e (32*b) - min d (32*b)| := by
      simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (min e (32*b) - min d (32*b)))] using
        abs_max_sub_max_le_max (0 : ℝ) (min e (32*b)) 0 (min d (32*b))
    _ ≤ |e-d| := by
      simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (e-d))] using
        abs_min_sub_min_le_max e (32*b) d (32*b)

private theorem lowerGain_bin_mono (A : Spectrum x.H) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : S ⊆ T) {v : x.H.E}
    (hv : A.P S v = v) : A.P T v = v := by
  calc
    _ = (A.P T * A.P S) v := congrArg (A.P T) hv.symm
    _ = v := by rw [← A.inter _ _ hT hS, inter_eq_right.mpr hST, hv]

private theorem lowerGain_bin_inner_zero (A : Spectrum x.H) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : Disjoint S T)
    {u v : x.H.E} (hu : A.P S u = u) (hv : A.P T v = v) : ⟪u,v⟫_ℂ = 0 := by
  have hz : A.P S v = 0 := by
    calc
      _ = (A.P S * A.P T) v := congrArg (A.P S) hv.symm
      _ = 0 := by
        rw [← A.inter _ _ hS hT, disjoint_iff_inter_eq_empty.mp hST]
        exact (lawZero A MeasurableSet.empty v).mp measure_empty
  calc
    _ = ⟪A.P S u,v⟫_ℂ := by rw [hu]
    _ = 0 := by
      rw [← (A.P S).adjoint_inner_right, (A.symm S hS).adjoint_eq, hz, inner_zero_right]

private theorem lowerGain_bin_norm_sum_sq {ι : Type*} (f : ι → x.H.E) (s : Finset ι)
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i,f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖^2 = ∑ i ∈ s, ‖f i‖^2 := by
  simp only [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner, inner_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi =>
    Finset.sum_eq_single_of_mem i hi fun j hj hji => by rw [hf j hj i hi hji, map_zero]

set_option maxHeartbeats 900000 in
/-- An operator that enlarges energy intervals by at most a fixed width
has a coarse free-energy commutator bounded by that width on clipped inputs. -/
theorem lowerGain_bins_commutator {b h w : ℝ} (hb : 0 < b) (hh : 0 < h) (hw : 0 < w)
    (J : Op x.H)
    (hJ : ∀ a d : ℝ, d ≤ h → ∀ v : x.H.E, x.F.energy.P (Icc a d) v = v →
      x.F.energy.P (Icc (a-w) (d+w)) (J v) = J v)
    {u : x.H.E} (hu : boundedEnergy x h u) :
    let T := coarseFreeEnergy x b
    ‖T (J u) - J (T u)‖ ≤ 12*w*‖J‖*‖u‖ := by
  intro T
  let A := x.F.energy
  let l (j : ℕ) := (j : ℝ)*w
  let r (j : ℕ) := ((j : ℝ)+1)*w
  let S (j : ℕ) := Ico (l j) (r j) ∩ Iic h
  let D (j : ℕ) := Icc (l j-w) (r j+w)
  let N := ⌊h/w⌋₊
  let F := Finset.range (N+1)
  let v (j : ℕ) := A.P (S j) u
  let z (j : ℕ) := T (J (v j)) - J (T (v j))
  have hS (j : ℕ) : MeasurableSet (S j) := measurableSet_Ico.inter measurableSet_Iic
  have hD (j : ℕ) : MeasurableSet (D j) := measurableSet_Icc
  have hr (j : ℕ) : r j = l j + w := by dsimp [l, r]; ring
  have hstep {i j : ℕ} (hij : i < j) : r i ≤ l j :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show i+1 ≤ j by omega)) hw.le
  have hApart : Pairwise fun i j => Disjoint (S i) (S j) := by
    have hp {i j} (hij : i < j) : Disjoint (S i) (S j) :=
      disjoint_left.mpr fun _ hi hj => hi.1.2.not_ge (le_trans (hstep hij) hj.1.1)
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hp hlt
    · exact (hp hgt).symm
  have hCover : (⋃ j, S j) = Icc 0 h := by
    ext e
    constructor
    · intro he
      obtain ⟨j, hj⟩ := mem_iUnion.mp he
      exact ⟨(mul_nonneg (Nat.cast_nonneg j) hw.le).trans hj.1.1, hj.2⟩
    · intro he
      refine mem_iUnion.mpr ⟨⌊e/w⌋₊, ⟨⟨?_, ?_⟩, he.2⟩⟩
      · exact (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg he.1 hw.le))
      · exact (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (e/w))
  have hNonneg : A.P (Ici 0) u = u := by
    have hzero : A.P (Ici 0)ᶜ u = 0 := (lawZero A measurableSet_Ici.compl u).mp
      (ae_iff.mp (positiveAE (fockEnergy_nonnegative x.F) u))
    rw [rareReturn_energy_compl measurableSet_Ici, sub_eq_zero] at hzero
    exact hzero.symm
  have hClip : A.P (Icc 0 h) u = u := by
    change A.P (Ici 0 ∩ Iic h) u = u
    rw [A.inter _ _ measurableSet_Ici measurableSet_Iic]
    change A.P (Ici 0) (A.P (Iic h) u) = u
    rw [show A.P (Iic h) u = u from hu, hNonneg]
  have hSum : (∑ j ∈ F, v j) = u := by
    have hs := A.add S hS hApart u
    rw [hCover, hClip] at hs
    rw [← hs.tsum_eq, tsum_eq_sum (s := F)]
    intro j hj
    have hj' : N+1 ≤ j := by
      simpa only [F, Finset.mem_range, not_lt] using hj
    have hOut : h < l j := (div_lt_iff₀ hw).mp
      ((Nat.floor_lt (div_nonneg hh.le hw.le)).mp (Nat.lt_of_succ_le hj'))
    have he : S j = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hx =>
      hOut.not_ge (hx.1.1.trans hx.2)
    rw [he]
    exact (lawZero A MeasurableSet.empty u).mp measure_empty
  have hSupport (j : ℕ) : A.P (S j) (v j) = v j := by
    change (A.P (S j) * A.P (S j)) u = _
    rw [← A.inter _ _ (hS j) (hS j), inter_self]
  have hSquare : ∑ j ∈ F, ‖v j‖^2 = ‖u‖^2 := by
    rw [← hSum]
    exact (lowerGain_bin_norm_sum_sq v F fun i _ j _ hij =>
      lowerGain_bin_inner_zero A (hS i) (hS j) (hApart hij) (hSupport i) (hSupport j)).symm
  have hComm {E : Set ℝ} (hE : MeasurableSet E) (y : x.H.E) :
      A.P E (T y) = T (A.P E y) :=
    DFunLike.congr_fun (freeEnergyCap_commutes x hb hE).eq y
  have hOutput (j : ℕ) {y : x.H.E} (hy : A.P (S j) y = y) :
      A.P (D j) (J y) = J y := by
    have hInput : A.P (Icc (l j) (min (r j) h)) y = y :=
      lowerGain_bin_mono A (hS j) measurableSet_Icc
        (fun _ he => ⟨he.1.1, le_min he.1.2.le he.2⟩) hy
    have hShift := hJ (l j) (min (r j) h) (min_le_right _ _) y hInput
    exact lowerGain_bin_mono A measurableSet_Icc (hD j)
      (fun _ he => ⟨he.1, he.2.trans (add_le_add (min_le_left _ _) le_rfl)⟩) hShift
  have hZ (j : ℕ) : A.P (D j) (z j) = z j := by
    have hy : A.P (S j) (T (v j)) = T (v j) := by rw [hComm (hS j), hSupport]
    dsimp only [z]
    rw [map_sub, hComm (hD j), hOutput j (hSupport j), hOutput j hy]
  let K := 3*w*‖J‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hLocal (j : ℕ) : ‖z j‖ ≤ K*‖v j‖ := by
    let τ : ℂ := (trialEnergyClamp b (l j) : ℂ)
    have hIn : ‖T (v j) - τ • v j‖ ≤ w*‖v j‖ :=
      lowerGain_clamp_center hb (hS j) hw.le
        (fun e he => abs_le.mpr ⟨by linarith only [he.1.1, hw], by linarith only [he.1.2, hr j]⟩)
        (hSupport j)
    have hOut : ‖T (J (v j)) - τ • J (v j)‖ ≤ (2*w)*‖J (v j)‖ :=
      lowerGain_clamp_center hb (hD j) (by positivity)
        (fun e he => abs_le.mpr ⟨by linarith only [he.1, hw], by linarith only [he.2, hr j]⟩)
        (hOutput j (hSupport j))
    have hE : z j = (T (J (v j)) - τ • J (v j)) - J (T (v j) - τ • v j) := by
      dsimp only [z]
      rw [map_sub, map_smul]
      abel
    calc
      _ ≤ ‖T (J (v j)) - τ • J (v j)‖ + ‖J (T (v j) - τ • v j)‖ := by
        rw [hE]; exact norm_sub_le _ _
      _ ≤ (2*w)*‖J (v j)‖ + ‖J‖*(w*‖v j‖) :=
        add_le_add hOut ((J.le_opNorm _).trans (mul_le_mul_of_nonneg_left hIn (norm_nonneg _)))
      _ ≤ (2*w)*(‖J‖*‖v j‖) + ‖J‖*(w*‖v j‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (J.le_opNorm _) (by positivity)) le_rfl
      _ = _ := by dsimp only [K]; ring
  have hGap {i j : ℕ} (hij : i+4 ≤ j) : Disjoint (D i) (D j) := by
    have hle : ((i : ℝ)+4)*w ≤ l j :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hw.le
    apply disjoint_left.mpr
    intro e hi hj
    have hi' : e ≤ ((i : ℝ)+1)*w + w := hi.2
    have hj' : (j : ℝ)*w - w ≤ e := hj.1
    change ((i : ℝ)+4)*w ≤ (j : ℝ)*w at hle
    linarith only [hi', hj', hle, hw, add_mul (i : ℝ) 1 w, add_mul (i : ℝ) 4 w]
  let G (m : ℕ) := F.filter (fun j => j % 4 = m)
  have hClass (m : ℕ) : ‖∑ j ∈ G m, z j‖ ≤ K*‖u‖ := by
    have hOrth (i : ℕ) (hi : i ∈ G m) (j : ℕ) (hj : j ∈ G m) (hij : i ≠ j) :
        ⟪z i,z j⟫_ℂ = 0 := by
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      have hd : Disjoint (D i) (D j) := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hGap (by omega)
        · exact (hGap (by omega : j+4 ≤ i)).symm
      exact lowerGain_bin_inner_zero A (hD i) (hD j) hd (hZ i) (hZ j)
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))]
    calc
      _ = ∑ j ∈ G m, ‖z j‖^2 := lowerGain_bin_norm_sum_sq z (G m) hOrth
      _ ≤ ∑ j ∈ G m, (K*‖v j‖)^2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hLocal j) 2
      _ = K^2 * (∑ j ∈ G m, ‖v j‖^2) := by simp only [mul_pow, Finset.mul_sum]
      _ ≤ K^2 * (∑ j ∈ F, ‖v j‖^2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)) (sq_nonneg _)
      _ = _ := by rw [hSquare]; exact (mul_pow K ‖u‖ 2).symm
  have hTag (j : ℕ) (_ : j ∈ F) : j % 4 ∈ Finset.range 4 :=
    Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  calc
    _ = ‖∑ j ∈ F, z j‖ := by
      rw [← hSum]
      simp only [z, map_sum, Finset.sum_sub_distrib]
    _ = ‖∑ m ∈ Finset.range 4, ∑ j ∈ G m, z j‖ := by
      rw [show (∑ m ∈ Finset.range 4, ∑ j ∈ G m, z j) = ∑ j ∈ F, z j from
        Finset.sum_fiberwise_of_maps_to hTag z]
    _ ≤ ∑ m ∈ Finset.range 4, ‖∑ j ∈ G m, z j‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.range 4, K*‖u‖ := Finset.sum_le_sum (fun m _ => hClass m)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]; dsimp [K]; ring

/-- The physical gated skew inherits the coarse commutator price of order
five in the energy ceiling. -/
theorem lowerGain_shift_commutator {B b h : ℝ} (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (hb : 0 < b) (hh : 0 < h) {u : x.H.E} (hu : boundedEnergy x h u) :
    let J := hardShiftGatedSkew (x := x) hB hsmall
    let T := coarseFreeEnergy x b
    ‖T (J u) - J (T u)‖ ≤ 960 * h^5 / c.mass^4 * ‖J‖ * ‖u‖ := by
  intro J T
  let w := 80 * h^5 / c.mass^4
  have hw : 0 < w := by dsimp [w]; positivity [planck_pos c]
  calc
    _ ≤ 12*w*‖J‖*‖u‖ :=
      lowerGain_bins_commutator hb hh hw J
        (fun _ _ hd _ hv => lowerGain_shift_range hB hsmall hh hd hv) hu
    _ = _ := by dsimp only [w]; ring

end QG.Scalar.Scattering
