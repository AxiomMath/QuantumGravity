import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalRetainedClockLaw

/-! The installed orbit pays a single norm error on the omitted key slices. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.BH.IdleLaw (Chart Link Live Placement Sorted Table)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open private sumProjection projectBorn from QG.Scalar.BlackHoles.Evaporation.Observations.CoupledPower

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}
  {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T}
  {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first} {L : Chart D} {N : Link D L}

local notation "lateInput" => QG.ScalarModel.BH.IdleLaw.lateInput
local notation "actualAt" => QG.Canonical.BH.IdleLaw.actualAt

/-- Apply the original positive projection and the same-key slice after
the late dyad projection. -/
def visitPositiveSlice (L : Chart D) (a : Live B) (u : x.H.E) : x.H.E :=
  (D.sigma a.val.1).P (visitKeyEvent a) (L.positive a.val.1 (D.Q a.val.1 u))

private theorem sum_projection_norm_sq_le {ι : Type*} {H : Hilbert}
    (P : ι → Op H) (hP : ∀ j, Body.project (P j))
    (hapart : Pairwise (fun j k => P j * P k = 0)) (S : Finset ι) (u : H.E) :
    (∑ j ∈ S, ‖P j u‖ ^ 2) ≤ ‖u‖ ^ 2 := by
  let Q := ∑ j ∈ S, P j
  have hQ := sumProjection P hP hapart S
  have he : (∑ j ∈ S, ‖P j u‖ ^ 2) = ‖Q u‖ ^ 2 := by
    simp_rw [← projectBorn _ (hP _) u]
    rw [← Complex.re_sum]
    change (∑ j ∈ S, ⟪u, P j u⟫_ℂ).re = _
    rw [← inner_sum, ← sum_apply]
    exact projectBorn Q ⟨hQ.isSelfAdjoint, hQ.isIdempotentElem⟩ u
  rw [he]
  exact pow_le_pow_left₀ (norm_nonneg _) (by
    simpa only [one_mul] using Q.le_of_opNorm_le hQ.norm_le u) 2

/-- All omitted slices together are a contraction in squared-sum norm.
This bound uses orthogonality of the late dyads and the exact spectral
law within each dyad. -/
theorem visitPositiveSlice_sum_le (L : Chart D) (K : Finset (Live B)) (u : x.H.E) :
    (∑ a ∈ K, ‖visitPositiveSlice L a u‖ ^ 2) ≤ ‖u‖ ^ 2 := by
  let dyad (a : Live B) := a.val.1
  have hc (j : ℕ) : (∑ a ∈ K.filter (fun a => dyad a = j), ‖visitPositiveSlice L a u‖ ^ 2) ≤
      ‖D.Q j u‖ ^ 2 := by
    let b := L.positive j (D.Q j u)
    let μ := (D.sigma j).law b
    let : IsFiniteMeasure μ := (D.sigma j).finite b
    let G := K.filter (fun a => dyad a = j)
    let P := L.positive j
    have hp₀ := (L.halves j).1
    have hp : IsStarProjection P := ⟨hp₀.2, hp₀.1⟩
    calc
      _ = ∑ a ∈ G, μ.real (visitKeyEvent a) := by
        apply Finset.sum_congr rfl
        intro a ha
        have haj : a.val.1 = j := (Finset.mem_filter.mp ha).2
        rw [show visitPositiveSlice L a u = (D.sigma j).P (visitKeyEvent a) b by
          simp only [visitPositiveSlice, haj, b]]
        exact ((D.sigma j).mass _ _ (visitKeyEvent_measurable a)).symm
      _ = μ.real (⋃ a ∈ G, visitKeyEvent a) := by
        symm
        apply measureReal_biUnion_finset
        · intro a _ b _ hab
          apply Set.disjoint_left.mpr
          intro q hqa hqb
          have ha : q.1 = a.val := hqa.1
          have hb : q.1 = b.val := hqb.1
          exact hab (Subtype.ext (ha.symm.trans hb))
        · exact fun a _ => visitKeyEvent_measurable a
        · exact fun a _ => measure_ne_top μ (visitKeyEvent a)
      _ ≤ μ.real univ := measureReal_mono (subset_univ _)
      _ = ‖b‖ ^ 2 := lawMass _ _
      _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (by
        simpa only [b, P, one_mul] using P.le_of_opNorm_le hp.norm_le (D.Q j u)) 2
  calc
    _ = ∑ j ∈ K.image dyad, ∑ a ∈ K.filter (fun a => dyad a = j), ‖visitPositiveSlice L a u‖ ^ 2 :=
      (Finset.sum_fiberwise_of_maps_to (fun _ ha => Finset.mem_image_of_mem dyad ha) _).symm
    _ ≤ ∑ j ∈ K.image dyad, ‖D.Q j u‖ ^ 2 := Finset.sum_le_sum fun j _ => hc j
    _ ≤ _ := sum_projection_norm_sq_le D.Q D.late D.apart _ u

/-- In the stopped clock coordinates the installed orbit error is the
same single field norm. The sum in these coordinates carries each
translated column's original late projection. -/
theorem visit_clockColumn_of_translatedOrbit (t e : ℝ) (u : Letters.E)
    (hOrbit : QG.Canonical.BH.IdleLaw.translatedOrbit D Occ i h t e 0 u) :
    ∃ a : x.H.E,
      ‖lateInput f (actualAt Occ i h t u) - a‖ ≤ e ∧
      ∀ j, D.Q j a = D.Q j (QG.Canonical.BH.IdleLaw.translated Occ i h j t u) := by
  let E := f.occupied.symm.trans f.stopped
  let w := fun j => QG.Canonical.BH.IdleLaw.translated Occ i h j t u
  obtain ⟨⟨z, hsum, zGraph⟩, _⟩ := hOrbit
  let a := E.symm (x.J z)
  have hsum' : HasSum (fun j => D.Q j (w j)) a := by
    refine (hsum.mapL ((x.J.trans E.symm).toContinuousLinearEquiv.toContinuousLinearMap)).congr_fun
      fun j => ?_
    change D.Q j (w j) =
      E.symm (x.J (f.occupied.symm (D.cosine j (w j)) + D.second j (D.sine j (w j))))
    rw [← D.assigned j (w j), LinearIsometryEquiv.apply_symm_apply]
    exact (E.symm_apply_apply _).symm
  have hsmall : ‖actualAt Occ i h t u - x.J z‖ ≤ e := by
    obtain ⟨w', _, he⟩ := zGraph
    exact le_trans (le_add_of_nonneg_right (div_nonneg (norm_nonneg w') (Real.sqrt_nonneg _))) he
  refine ⟨a, ?_, ?_⟩
  · have he : lateInput f (actualAt Occ i h t u) = E.symm (actualAt Occ i h t u) :=
      E.eq_symm_apply.mpr (stopped_occupied_inverse _)
    rw [he, show a = E.symm (x.J z) from rfl, ← map_sub, E.symm.norm_map]
    exact hsmall
  · intro j
    have hj := (hsum'.mapL (D.Q j)).tsum_eq.symm
    change D.Q j a = ∑' k, D.Q j (D.Q k (w k)) at hj
    rw [hj, tsum_eq_single j]
    · exact DFunLike.congr_fun (D.late j).2 (w j)
    · intro k hkj
      exact (DFunLike.congr_fun (D.apart (Ne.symm hkj)) (w k)).trans (zero_apply _)

private theorem sum_norm_add_sq_le {ι : Type*} (K : Finset ι) (a b : ι → ℝ)
    {loss err : ℝ}
    (hloss : (∑ k ∈ K, a k ^ 2) ≤ loss) (herr : (∑ k ∈ K, b k ^ 2) ≤ err ^ 2)
    (he : 0 ≤ err) :
    (∑ k ∈ K, (a k + b k) ^ 2) ≤ (Real.sqrt loss + err) ^ 2 := by
  have hpos : 0 ≤ loss := (Finset.sum_nonneg fun k _ => sq_nonneg (a k)).trans hloss
  have hcross := Real.sum_mul_le_sqrt_mul_sqrt K a b
  have hcross' : (∑ k ∈ K, a k * b k) ≤ Real.sqrt loss * err := by
    refine hcross.trans (mul_le_mul (Real.sqrt_le_sqrt hloss) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    simpa only [Real.sqrt_sq he] using Real.sqrt_le_sqrt herr
  simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith only [hloss, herr, hcross', Real.sq_sqrt hpos]

/-- The installed orbit transports the omitted opened-column bound from
the translated comparison. Its one graph error contributes one norm
budget, independent of the number of settings. -/
theorem visit_opened_sum_le_of_translatedOrbit (Z : Sorted N Occ i h)
    (K : Finset (Live B)) {loss err : ℝ} (he : 0 ≤ err)
    (hOrbit : QG.Canonical.BH.IdleLaw.translatedOrbit D Occ i h Z.col err 0 (ket 0))
    (htranslated : (∑ a ∈ K, ‖visitPositiveSlice L a
      (QG.Canonical.BH.IdleLaw.translated Occ i h a.val.1 Z.col (ket 0))‖ ^ 2) ≤ loss) :
    (∑ a ∈ K, ‖QG.Canonical.BH.IdleLaw.opened N Occ i h a Z.col (ket 0)‖ ^ 2) ≤
      (Real.sqrt loss + err) ^ 2 := by
  obtain ⟨a, hnorm, hproj⟩ := visit_clockColumn_of_translatedOrbit Z.col err (ket 0) hOrbit
  let u := lateInput f (actualAt Occ i h Z.col (ket 0))
  have hnear : (∑ k ∈ K, ‖visitPositiveSlice L k (u - a)‖ ^ 2) ≤ err ^ 2 :=
    (visitPositiveSlice_sum_le L K (u - a)).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
  calc
    _ ≤ ∑ k ∈ K, (‖visitPositiveSlice L k (QG.Canonical.BH.IdleLaw.translated Occ i h
                  k.val.1 Z.col (ket 0))‖ + ‖visitPositiveSlice L k (u - a)‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      have he' : visitPositiveSlice L k u = visitPositiveSlice L k
          (QG.Canonical.BH.IdleLaw.translated Occ i h k.val.1 Z.col (ket 0)) +
          visitPositiveSlice L k (u - a) := by
        unfold visitPositiveSlice
        rw [map_sub, hproj k.val.1, map_sub, map_sub, add_sub_cancel]
      refine (visit_opened_norm_le k Z.col (ket 0)).trans ?_
      change ‖visitPositiveSlice L k u‖ ≤ _
      rw [he']
      exact norm_add_le _ _
    _ ≤ _ := sum_norm_add_sq_le K _ _
      htranslated hnear he

end QG.Scalar.Microscopic.PhysicalCutCenter
