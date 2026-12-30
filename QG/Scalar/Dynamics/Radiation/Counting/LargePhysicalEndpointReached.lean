import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalMomentConvergence

/-! Ordered graph comparison along the controlled suffixes of a fixed word. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Geometry (amplitudeSpace amplitudePoint amplitudePoint_inner)
open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Laboratory

private theorem fieldGraphs_unique {H : Hilbert} {ι : Type*} {A : ι → Spectrum H}
    {v : H.E} (xs : List ι) {a b : H.E} (ha : fieldGraphs A v xs a) (hb : fieldGraphs A v xs b) :
    a = b := by
  induction xs generalizing a b with
  | nil => exact ha.trans hb.symm
  | cons i rest ih =>
    obtain ⟨x,hx,hxa⟩ := ha
    obtain ⟨y,hy,hyb⟩ := hb
    obtain rfl := ih hx hy
    exact graphUnique hxa hyb

/-- Only one physical insertion is tested, at a reached suffix of length
less than k. The other estimate is the ordinary vertical field on the
graph used to carry a difference. -/
def ClockInsertions {H : Hilbert} (E : Spectrum H) (J : Unitary H H)
    (A Y : Index → Spectrum H) (u : H.E) (k : ℕ) (K ε : ℝ) : Prop :=
  (∀ m : ℕ, m < k → ∀ i {v z : H.E}, Graph (E.power ((m+1:ℕ):ℝ)) v z →
    ∃ f w, Graph (Y i).operator v f ∧ Graph (E.power m) f w ∧ ‖w‖ ≤ K * ‖z‖) ∧
  ∀ (m : ℕ) i (ys : List Index), m+ys.length < k → ∀ {v z : H.E},
    fieldGraphs A (J u) ys (J v) → Graph (E.power ((m+1:ℕ):ℝ)) v z →
    ∃ a f, Graph (A i).operator (J v) (J a) ∧ Graph (Y i).operator v f ∧
      E.graphBound m (a-f) (ε * (1+‖z‖))

private theorem clock_step_error {K ε R a d : ℝ} (hK : 0 ≤ K) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (hR : 1 ≤ R) (ha : a ≤ R) (hd : d ≤ ε*R) :
    ε * (1+(a+d)) + K*d ≤ ε * (R * (K+3)) := by
  calc
    _ ≤ ε * (1+(R+R)) + K*(ε*R) := by
      have hd' := hd.trans (mul_le_of_le_one_left (zero_le_one.trans hR) hε.2)
      have hε₀ := hε.1
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hε₀) (mul_le_mul_of_nonneg_left hd hK)
    _ ≤ ε * (R+(R+R)) + K*(ε*R) :=
      add_le_add (mul_le_mul_of_nonneg_left (by linarith) hε.1) le_rfl
    _ = _ := by ring

/-- Each newly inserted physical operator is applied to the actual
suffix. Only the vertical field is applied to its difference from the
tangent vacuum word. The error is propagated to the empty remaining prefix. -/
theorem tangentClock_physical_word_of_reached_suffixes {H : Hilbert} (S : Sectors H)
    (E : Spectrum H) (hE : E.nonnegative)
    (J V : Unitary H H) (g p : Index → ValidAmp)
    (Lg : ∀ i, OneDateLadder S (g i).val) (Lp : ∀ i, OneDateLadder S (p i).val)
    (hW : ∀ i (t : ℝ) v, S.displacement (t • (Complex.I • (g i).val)) (V v) =
      V (S.displacement (t • (Complex.I • (p i).val)) v))
    (A : Index → Spectrum H) (xs : List Index)
    {u : H.E} (hu : ‖u‖ = 1) {K ε : ℝ} (hK : 0 ≤ K) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (hV : E.graphBound xs.length (V S.vac) (K+3))
    (hD : E.graphBound xs.length (u - V S.vac) ε)
    (hStep : ClockInsertions E J A (fun i => (Lg i).Y) u xs.length K ε) :
    ∃ y, fieldGraphs A (J u) xs y ∧
      ‖⟪J u,y⟫_ℂ - wickSum (fun i j => pairAmp (p i).val (p j).val) xs‖ ≤
        2 * (ε * (K+3)^(xs.length+1)) := by
  let R (j : ℕ) := (K+3)^(j+1)
  have hBase : 1 ≤ K+3 := by linarith
  have hR (j : ℕ) : 1 ≤ R j := one_le_pow₀ hBase
  have hSuffix (ys : List Index) : ∀ m : ℕ, m + ys.length = xs.length →
      ∃ a r : H.E, fieldGraphs A (J u) ys (J a) ∧
        fieldGraphs (fun i => (Lg i).Y) (V S.vac) ys r ∧
        E.graphBound m r (R ys.length) ∧ E.graphBound m (a-r) (ε * R ys.length) := by
    induction ys with
    | nil =>
      intro m hm
      rw [List.length_nil, Nat.add_zero] at hm
      subst m
      obtain ⟨d,hd,hdN⟩ := hD
      exact ⟨u,V S.vac,rfl,rfl,by simpa only [List.length_nil,R,Nat.zero_add,pow_one] using hV,
        d,hd,hdN.trans (le_mul_of_one_le_right hε.1 (hR _))⟩
    | cons i ys ih =>
      intro m hLen
      rw [List.length_cons] at hLen
      obtain ⟨a,r,ha,hr,⟨z,hz,hzN⟩,⟨d,hd,hdN⟩⟩ := ih (m+1) (by omega)
      have hz' : Graph (E.power ((m+1:ℕ):ℝ)) a (z+d) := by
        have h := graphMem.mpr ((E.power ((m+1:ℕ):ℝ)).graph.add_mem (graphMem.mp hz) (graphMem.mp hd))
        rwa [show r+(a-r) = a by abel] at h
      obtain ⟨a',f,hA,hf,e,he,heN⟩ := hStep.2 m i ys (by omega) ha hz'
      obtain ⟨r',w,hr',hw,hwN⟩ := hStep.1 m (by omega) i hz
      obtain ⟨d',w',hd',hw',hwN'⟩ := hStep.1 m (by omega) i hd
      have hf' : f = r' + d' := by
        apply graphUnique hf
        have h := graphMem.mpr ((Lg i).Y.operator.graph.add_mem (graphMem.mp hr') (graphMem.mp hd'))
        rwa [show r+(a-r) = a by abel] at h
      have hRec : R (i :: ys).length = R ys.length * (K+3) := pow_succ (K+3) (ys.length+1)
      refine ⟨a',r',⟨J a,ha,hA⟩,⟨r,hr,hr'⟩,⟨w,hw,?_⟩,e+w',?_,?_⟩
      · rw [hRec, mul_comm]
        exact hwN.trans (mul_le_mul (by linarith) hzN (norm_nonneg _) (by positivity))
      · have h := graphMem.mpr ((E.power m).graph.add_mem (graphMem.mp he) (graphMem.mp hw'))
        rwa [show a'-f+d' = a'-r' by rw [hf']; abel] at h
      · rw [hRec]
        exact (norm_add_le ..).trans ((add_le_add
          (heN.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (norm_add_le ..)) hε.1))
          hwN').trans (clock_step_error hK hε (hR _) hzN hdN))
  obtain ⟨a,r,ha,hr,⟨zr,hzr,hzrN⟩,⟨zd,hzd,hzdN⟩⟩ := hSuffix xs 0 (Nat.zero_add _)
  obtain ⟨y,hy,hWick⟩ := fockVacuum_wick S p Lp xs
  have hr' := fieldGraphs_unique xs hr (fockFieldGraphs_of_weyl S V g p Lg Lp hW xs hy)
  have hVacWick : ⟪V S.vac,r⟫_ℂ = wickSum (fun i j => pairAmp (p i).val (p j).val) xs := by
    rw [hr',V.inner_map_map,hWick]
  have hzR : r = zr := (powerZero E _ _).mp (by simpa only [Nat.cast_zero] using hzr)
  have hzD : a-r = zd := (powerZero E _ _).mp (by simpa only [Nat.cast_zero] using hzd)
  obtain ⟨d,hd,hdN⟩ := hD
  have huV := (powerExpansive hE (Nat.cast_nonneg _) hd).trans hdN
  refine ⟨J a,ha,?_⟩
  rw [J.inner_map_map,← hVacWick,show ⟪u,a⟫_ℂ - ⟪V S.vac,r⟫_ℂ =
    ⟪u,a-r⟫_ℂ + ⟪u - V S.vac,r⟫_ℂ by rw [inner_sub_right,inner_sub_left]; abel]
  calc
    _ ≤ ‖⟪u,a-r⟫_ℂ‖ + ‖⟪u - V S.vac,r⟫_ℂ‖ := norm_add_le ..
    _ ≤ ε * R xs.length + ε * R xs.length := by
      apply add_le_add
      · rw [hzD]
        exact (norm_inner_le_norm (𝕜 := ℂ) u zd).trans (by rw [hu, one_mul]; exact hzdN)
      · rw [hzR]
        exact (norm_inner_le_norm ..).trans
          (mul_le_mul huV hzrN (norm_nonneg _) ((norm_nonneg d).trans hdN))
    _ = _ := by rw [two_mul]

/-- Bounds for the moving vacuum and one insertion on a reached column.
The same price accommodates bounded field coefficients with error o(1)
and subpower coefficients with a strict power saving. -/
def FittedClockPrices {c : Constants} {x : Realized c} (S : Sectors x.H)
    (J V : ℕ → Unitary x.H x.H) (Y : ℕ → Index → Spectrum x.H)
    (b : ℕ → ℝ) (C : ℕ → Four) (ψ : ℕ → x.H.E) (l : Filter ℕ) : Prop :=
  let A (n : ℕ) := chargeCoordinateSpectrum x.C.charge
    (T := fun q : Four => (b n ^ 2)⁻¹ • (q - C n)) (by fun_prop)
  let u (n : ℕ) := (J n).symm (ψ n)
  ∀ k : ℕ, ∃ E : Spectrum x.H, E.nonnegative ∧ ∃ K ε : ℕ → ℝ,
    Tendsto (fun n => ε n * (K n+3)^(k+1)) l (𝓝 0) ∧ ∀ᶠ n in l,
      0 ≤ K n ∧ ε n ∈ Set.Icc (0:ℝ) 1 ∧ E.graphBound k (V n S.vac) (K n+3) ∧
      E.graphBound k (u n - V n S.vac) (ε n) ∧
      ClockInsertions E (J n) (A n) (Y n) (u n) k (K n) (ε n)

/-- The reached word comparison supplies the moments in either clock
range. The lower clock uses the identity for V and for the limiting
isometry on one-particle labels. -/
theorem fittedClock_wick_of_reached_suffixes {c : Constants} {x : Realized c}
    (S : Sectors x.H) {r : Amp} (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r))
    {b : ℕ → ℝ} {C : ℕ → Four} {ψ : ℕ → x.H.E} {l : Filter ℕ} (hψ : ∀ᶠ n in l, ‖ψ n‖ = 1)
    (J V : ℕ → Unitary x.H x.H) (g p : ℕ → Index → ValidAmp)
    (Lg : ∀ n i, OneDateLadder S (g n i).val) (Lp : ∀ n i, OneDateLadder S (p n i).val)
    (hW : ∀ᶠ n in l, ∀ i (t : ℝ) v, S.displacement (t • (Complex.I • (g n i).val)) (V n v) =
      V n (S.displacement (t • (Complex.I • (p n i).val)) v))
    (U : amplitudeSpace ≃ₗᵢ[ℂ] amplitudeSpace)
    (hLabel : ∀ i, Tendsto (fun n => amplitudePoint (p n i).property) l
      (𝓝 (U (amplitudePoint (chargeGaussian_coordinate_valid hr he i))))) :
    FittedClockPrices S J V (fun n i => (Lg n i).Y) b C ψ l →
    FittedClockWickComparison r b C ψ l := by
  intro hWord
  let A (n : ℕ) := chargeCoordinateSpectrum x.C.charge
    (T := fun q : Four => (b n ^ 2)⁻¹ • (q - C n)) (by fun_prop)
  let u (n : ℕ) := (J n).symm (ψ n)
  refine ⟨fun n i j => pairAmp (p n i).val (p n j).val, ?_, ?_⟩
  · intro i j
    simpa only [U.inner_map_map, amplitudePoint_inner (p _ i).property (p _ j).property,
      amplitudePoint_inner (chargeGaussian_coordinate_valid hr he i) (chargeGaussian_coordinate_valid hr he j)] using
      (hLabel i).inner (𝕜 := ℂ) (hLabel j)
  intro xs
  obtain ⟨E,hE,K,ε,he₀,hWord⟩ := hWord xs.length
  refine ⟨_,(show Tendsto (fun n => 2 * (ε n * (K n+3)^(xs.length+1))) l (𝓝 0) by
    simpa only [mul_zero] using he₀.const_mul 2),?_⟩
  filter_upwards [hWord,hW,hψ] with n ⟨hK,hε,hV,hD,hStep⟩ hW hψ
  have hu : ‖u n‖ = 1 := ((J n).symm.norm_map _).trans hψ
  obtain ⟨y,hy,hPrice⟩ := tangentClock_physical_word_of_reached_suffixes S E hE
    (J n) (V n) (g n) (p n) (Lg n) (Lp n) hW (A n) xs hu hK hε hV hD hStep
  have hOut : J n (u n) = ψ n := (J n).apply_symm_apply _
  rw [hOut] at hy hPrice
  exact ⟨y,hy,hPrice⟩

end QG.Scalar.Dynamics.Radiation
