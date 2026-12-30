import QG.Scalar.Geometry.Spacetime.NormalGeodesic

/-! The marked spatial identification determines the full differential of a
future Lorentz isometry on the slice. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields

private theorem adm_future_normal_unique {h : Mat3} (hh : h.PosDef) {N : ℝ} (hN : 0 < N)
    (V : Space3) {v : Four} (hv : 0 < v.1)
    (hunit : metricPair (assemble h N (fun j => V j)) v v = -1)
    (horth : ∀ u : Space3, metricPair (assemble h N (fun j => V j)) v (0,u) = 0) :
    v = admUnitNormal N V := by
  have hs := Matrix.isHermitian_iff_isSymm.mp hh.1
  let w : Axis → ℝ := (fun j => v.2 j) + v.1 • (fun j => V j)
  have hz : w = 0 := by
    have he := horth (WithLp.toLp 2 w)
    rw [adm_metricPair _ _ _ hs] at he
    have hw : admSpatialPair h w w = 0 := by
      simpa only [w, Prod.fst, zero_smul, add_zero, mul_zero, zero_add,
        PiLp.toLp_apply] using he
    by_contra hn
    have hpos : 0 < admSpatialPair h w w := by
      simpa only [star_trivial, admSpatialPair] using hh.dotProduct_mulVec_pos hn
    linarith
  rw [adm_metricPair _ _ _ hs, show (fun j => v.2 j) + v.1 • (fun j => V j) = 0 from hz] at hunit
  simp only [admSpatialPair, zero_dotProduct, add_zero] at hunit
  have hsq : (N * v.1) ^ 2 = 1 := by nlinarith only [hunit]
  have htime : v.1 = N⁻¹ := by
    have hpos := mul_pos hN hv
    have hmul : N * v.1 = 1 := by nlinarith only [hsq, hpos, sq_nonneg (N * v.1 - 1)]
    apply (mul_left_cancel₀ hN.ne')
    rw [hmul, mul_inv_cancel₀ hN.ne']
  apply Prod.ext htime
  apply PiLp.ext
  intro j
  have he := congrFun hz j
  change v.2 j + v.1 * V j = 0 at he
  change v.2 j = -(N⁻¹ * V j)
  rw [htime] at he
  linarith only [he]

/-- A marked-slice extension has the spatial differential of the given slice map. -/
theorem Identification.tangent_at_slice {A B : Wait} {O O' : Set Space3}
    {σ : SliceIdentification O O'} (F : Identification A B σ) (hO : IsOpen O)
    {r : Space3} (hr : r ∈ O) (u : Space3) :
    fderiv ℝ F.toFun (A.time,r) (0,u) = (0, fderiv ℝ σ.toFun r u) := by
  let J : Space3 →L[ℝ] Four := (0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)
  have hinc (t : ℝ) (s : Space3) : HasFDerivAt (fun q : Space3 => (t,q)) J s := by
    exact (hasFDerivAt_const t s).prodMk (hasFDerivAt_id s)
  have hF := (((F.smooth 1).1 (A.time,r) (F.source_domain.slice r hr)).contDiffAt
    (F.source_domain.isOpen.mem_nhds (F.source_domain.slice r hr))).differentiableAt one_ne_zero
  have hσ := (((σ.smooth 1).1 r hr).contDiffAt (hO.mem_nhds hr)).differentiableAt one_ne_zero
  have he : F.toFun ∘ (fun q : Space3 => (A.time,q)) =ᶠ[𝓝 r]
      (fun q : Space3 => (B.time,q)) ∘ σ.toFun :=
    Filter.mem_of_superset (hO.mem_nhds hr) fun q hq => F.onSlice q hq
  have hleft := (hF.hasFDerivAt.comp r (hinc A.time r)).fderiv
  have hright := ((hinc B.time (σ.toFun r)).comp r hσ.hasFDerivAt).fderiv
  have hd := hleft.symm.trans (he.fderiv_eq.trans hright)
  exact DFunLike.congr_fun hd u

private theorem sliceDerivative_surjective {O O' : Set Space3} {σ : SliceIdentification O O'}
    (hO : IsOpen O) (hO' : IsOpen O') {r : Space3} (hr : r ∈ O) :
    Function.Surjective (fderiv ℝ σ.toFun r) := by
  let s := σ.toFun r
  have hs : s ∈ O' := σ.maps hr
  have hσ := (((σ.smooth 1).1 r hr).contDiffAt (hO.mem_nhds hr)).differentiableAt one_ne_zero
  have hσ' := (((σ.smooth 1).2 s hs).contDiffAt (hO'.mem_nhds hs)).differentiableAt one_ne_zero
  have hEq : σ.toFun ∘ σ.invFun =ᶠ[𝓝 s] id :=
    Filter.mem_of_superset (hO'.mem_nhds hs) fun t ht => σ.rightInv ht
  have hinv : σ.invFun s = r := σ.leftInv hr
  have he := fderiv_comp s (hinv ▸ hσ) hσ'
  rw [hinv, hEq.fderiv_eq, fderiv_id] at he
  exact fun v => ⟨fderiv ℝ σ.invFun s v, DFunLike.congr_fun he.symm v⟩

/-- Slice comparison sends the future ADM unit normal to the future ADM unit normal. -/
theorem Identification.normal_at_slice {A B : Wait} {O O' : Set Space3}
    {σ : SliceIdentification O O'} (F : Identification A B σ) (hO : IsOpen O) (hO' : IsOpen O')
    {r : Space3} (hr : r ∈ O) {h k : Mat3} {N P : ℝ} {V W : Space3}
    (hh : h.IsSymm) (hk : k.PosDef) (hN : 0 < N) (hP : 0 < P)
    (hA : A.metric (A.time,r) = assemble h N (fun j => V j))
    (hB : B.metric (B.time,σ.toFun r) = assemble k P (fun j => W j)) :
    fderiv ℝ F.toFun (A.time,r) (admUnitNormal N V) = admUnitNormal P W := by
  let p : Four := (A.time,r)
  let n := admUnitNormal N V
  have hp := F.source_domain.slice r hr
  have hunit : metricPair (A.metric p) n n = -1 := by
    rw [hA]
    exact admUnitNormal_unit hh hN V
  have hneg : metricPair (A.metric p) n n < 0 := hunit.trans_lt (by norm_num)
  have ht := (F.future p hp n hneg).mp (inv_pos.mpr hN)
  apply adm_future_normal_unique hk hP W ht
  · rw [← hB, ← F.onSlice r hr, ← F.isometry p hp]
    exact hunit
  · intro u
    obtain ⟨v, hv⟩ := sliceDerivative_surjective hO hO' hr u
    have htan := Identification.tangent_at_slice F hO hr v
    rw [hv] at htan
    rw [← hB, ← F.onSlice r hr, ← htan, ← F.isometry p hp, hA,
      admUnitNormal_pair hh hN]
    simp

/-- Two future-oriented spacetime identifications extending the same spatial
identification have equal differentials at each marked point. -/
theorem Identification.fderiv_eq_at_slice {A B : Wait} {O O' : Set Space3}
    {σ : SliceIdentification O O'} (F G : Identification A B σ) (hO : IsOpen O) (hO' : IsOpen O')
    {r : Space3} (hr : r ∈ O) {h k : Mat3} {N P : ℝ} {V W : Space3}
    (hh : h.IsSymm) (hk : k.PosDef) (hN : 0 < N) (hP : 0 < P)
    (hA : A.metric (A.time,r) = assemble h N (fun j => V j))
    (hB : B.metric (B.time,σ.toFun r) = assemble k P (fun j => W j)) :
    fderiv ℝ F.toFun (A.time,r) = fderiv ℝ G.toFun (A.time,r) := by
  apply ContinuousLinearMap.ext
  intro u
  let n := admUnitNormal N V
  let a := N * u.1
  let v := u - a • n
  have hv : v = (0,v.2) := by
    apply Prod.ext
    · change u.1 - a * N⁻¹ = 0
      dsimp [a]
      rw [mul_comm N u.1, mul_assoc, mul_inv_cancel₀ hN.ne', mul_one, sub_self]
    · rfl
  have hu : u = a • n + (0,v.2) := by
    rw [← hv]
    dsimp [v]
    abel
  calc
    _ = fderiv ℝ F.toFun (A.time,r) (a • n + (0,v.2)) := congrArg _ hu
    _ = fderiv ℝ G.toFun (A.time,r) (a • n + (0,v.2)) := by
      rw [map_add, map_add, map_smul, map_smul,
        Identification.normal_at_slice F hO hO' hr hh hk hN hP hA hB,
        Identification.normal_at_slice G hO hO' hr hh hk hN hP hA hB,
        Identification.tangent_at_slice F hO hr, Identification.tangent_at_slice G hO hr]
    _ = _ := congrArg _ hu.symm

end QG.Scalar.Geometry
