import QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetrySpin

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set QG.ScalarModel QG.Recognition QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
namespace FittedCartesianSymmetry

open QG.Scalar.Binding
open BindingSourceRotation (spinWeight spinMix wave_boost_rest)
open BindingInternalRotation (spatial)
open private spectatorOutgoing spectatorOutgoing_preserving from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
open private trialCartesianAnnularRow trialCartesianAnnularRow_bound trialUnchangedEnergy_measurable
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries
open private spatialTrialActiveSpinIntegrand_integrable from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpinKernelAverage

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)

set_option maxHeartbeats 1200000 in
theorem changedLegInput_rotation_ae (g : VacancySO3) (hInv : PreservesAnnulus V (spatial g))
    (s d j : ℕ) (v : x.H.E) :
    ∀ᵐ z ∂(spectatorMeasure V s d).prod (volume : Measure (Shell j)), ∀ a,
      trialAnnularFockChangedLegInput x.F hV s d j (x.F.boost (physicalRotationLorentz g) v)
          (carrierMotion (spatial g) s d j z) a =
        ∑ i, ∑ b, (wLabel (spatial g) (label z.1) i * spinWeight (spatial g) a b) *
          trialAnnularFockChangedLegInput x.F hV s d j v (relabel z.1 i,z.2) b := by
  let A := trialAnnularFockChangedLegInput x.F hV s d j
  let U := x.F.boost (physicalRotationLorentz g)
  let R := spatial g
  have hWave := wave_boost_rest x.F (physicalRotationLorentz g) (physicalRotationLorentz_rest g) (s+j+d) v
  rw [physicalRotationLorentz_spatial] at hWave
  let he := (carrierMotion_preserving hV hInv s d j).quasiMeasurePreserving
  filter_upwards [he.ae (changedLegInput_ae x.F hV s d j (U v)),
    carrier_relabel_ae (changedLegInput_ae x.F hV s d j v),
    he.ae (shellTuple_pull_ae hV s d j hWave)] with z hz hv hs a
  have hw (i : Labels s d) (b : Spins j) : A v (relabel z.1 i,z.2) b =
      inputWave x.F V v (relabel z.1 i,z.2) b := hv i b
  rw [hz a]
  change inputWave x.F V (U v) (carrierMotion R s d j z) a =
    ∑ i, ∑ b, (wLabel R (label z.1) i * spinWeight R a b) * A v (relabel z.1 i,z.2) b
  simp_rw [hw]
  simp only [inputWave]
  rw [carrierMotion_active (R := R) hInv z]
  by_cases ha : Fin.append z.1.1.2 z.2 ∈ trialLegSet V (s+j)
  · have hs₁ := hs ((carrierMotion_active hInv z).mpr ha) (spinTuple z.1 a)
    rw [shellTuple_motion] at hs₁
    have hP : vacancyShellIsometry R.symm (s+j+d) (ShellMotion R (s+j+d) (shellTuple z)) =
        shellTuple z := by funext t; exact R.symm_apply_apply (shellTuple z t)
    rw [hP] at hs₁
    have hs₂ : x.F.wave (s+j+d) (U v) (shellTuple (carrierMotion R s d j z))
          (spinTuple (carrierMotion R s d j z).1 a) =
        spinMix R (x.F.wave (s+j+d) v (shellTuple z)) (spinTuple z.1 a) := by
      rw [shellTuple_motion]
      exact hs₁
    simp only [ite_eq_left ha, hs₂, spinMix_labels, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    change _ * (_ * x.F.wave (s+j+d) v (shellTuple z) (spinTuple (relabel z.1 i) b)) =
      _ * (_ * x.F.wave (s+j+d) v (shellTuple z) (spinTuple (relabel z.1 i) b))
    ring
  · simp only [ite_eq_right ha, mul_zero, Finset.sum_const_zero]

section Integral

variable {Z A B I : Type*} [MeasurableSpace Z] [Fintype A] [Fintype B] [Fintype I]
variable {μ : Measure Z}

private theorem integral_matrix_intertwine
    (K' K : A → B → Z → ℂ) (Sₒ : A → A → ℂ) (Sᵢ : B → B → ℂ)
    (W : I → ℂ) (u : I → B → Z → ℂ)
    (hI' : ∀ a b i e, Integrable (fun z => K' a b z * u i e z) μ)
    (hI : ∀ a b i, Integrable (fun z => K a b z * u i b z) μ)
    (hK : ∀ a e z, (∑ b, K' a b z * Sᵢ b e) = ∑ b, Sₒ a b * K b e z)
    (a : A) :
    (∑ b, ∫ z, K' a b z * (∑ i, ∑ e, (W i * Sᵢ b e) * u i e z) ∂μ) =
      ∑ i, ∑ b, (W i * Sₒ a b) * (∑ e, ∫ z, K b e z * u i e z ∂μ) := by
  classical
  have hsc (a b i e) : Integrable (fun z => (W i * Sᵢ b e) * (K' a b z * u i e z)) μ :=
    (hI' a b i e).const_mul _
  have hso (a b i e) : Integrable (fun z => (W i * Sₒ a b) * (K b e z * u i e z)) μ :=
    (hI b e i).const_mul _
  calc
    _ = ∑ b, ∫ z, ∑ i, ∑ e, (W i * Sᵢ b e) * (K' a b z * u i e z) ∂μ := by
      apply Finset.sum_congr rfl
      intro b _
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => by ring
    _ = ∫ z, ∑ b, ∑ i, ∑ e, (W i * Sᵢ b e) * (K' a b z * u i e z) ∂μ :=
      (integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun e _ => hsc a b i e)).symm
    _ = ∫ z, ∑ i, ∑ b, ∑ e, (W i * Sₒ a b) * (K b e z * u i e z) ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      have he := congrArg (fun q => W i * u i e z * q) (hK a e z)
      simpa only [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using he
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun b _ =>
        integrable_finsetSum _ fun e _ => hso a b i e)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun e _ => hso a b i e)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_finsetSum _ (fun e _ => hso a b i e), Finset.mul_sum]
      simp only [integral_const_mul]

end Integral

abbrev rowRelabel {s d m : ℕ} (y : RowOutput s d m) (i : Labels s d) : RowOutput s d m :=
  ((relabel y.1.1 i,y.1.2),y.2)

private theorem row_relabel_ae {V : Set Space3} {s d m : ℕ} {P : RowOutput s d m → Prop}
    (h : ∀ᵐ y ∂rowMeasure c V s d m, P y) :
    ∀ᵐ y ∂rowMeasure c V s d m, ∀ i, P (rowRelabel y i) := by
  let e := rowLabelsChart s d m
  let he := rowLabelsChart_preserving c V s d m
  have hh := ae_ae_of_ae_prod ((he.symm e).quasiMeasurePreserving.ae h)
  have hi := hh.mono (fun _ hx => ae_count_iff.mp hx)
  exact he.quasiMeasurePreserving.ae (quasiMeasurePreserving_fst.ae hi)

variable {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
variable (hR : 0 ≤ R) (hmK : ∀ a b, Measurable (K a b)) (hC : ∀ a b z, ‖K a b z‖ ≤ C)
variable (hK : ∀ a b {z}, K a b z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

set_option maxHeartbeats 1800000 in
private theorem row_input_rotation_ae (g : VacancySO3) (hInv : PreservesAnnulus V (spatial g))
    (hk : RotationLaw c K) (s d : ℕ) (v : x.H.E) :
    ∀ᵐ y ∂rowMeasure c V s d m, ∀ a,
      totalRow (c := c) (V := V) hR hmK hC hK s d
        (trialAnnularFockChangedLegInput x.F hV s d (n+2) (x.F.boost (physicalRotationLorentz g) v))
        (rowOut c (outputMotion (spatial g) s d m y)) a =
      ∑ i, ∑ b, (wLabel (spatial g) (label y.1.1) i * spinWeight (spatial g) a b) *
        totalRow (c := c) (V := V) hR hmK hC hK s d
          (trialAnnularFockChangedLegInput x.F hV s d (n+2) v) (rowOut c (rowRelabel y i)) b := by
  let Q := spatial g
  let A := trialAnnularFockChangedLegInput x.F hV s d (n+2)
  let v' := A (x.F.boost (physicalRotationLorentz g) v)
  let K' (a : Spins (m+2)) (b : Spins (n+2)) (z : Shell (m+2) × Shell (n+2)) :=
    K a b (ShellMotion Q (m+2) z.1, ShellMotion Q (n+2) z.2)
  let he := outputMotion_preserving c hV hInv s d m
  have hInt : ∀ᵐ y ∂rowMeasure c V s d m, ∀ a b e,
      Integrable (fun z => K' a b ((rowOut c y).2,(rowIn c y z).2) * A v (rowIn c y z) e)
        (incomingMeasure n) := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr fun e => ?_
    have hM : Measurable (K' a b) :=
      (hmK a b).comp ((ShellMotion Q (m+2)).prodCongr (ShellMotion Q (n+2))).measurable
    have hB (z : Shell (m+2) × Shell (n+2)) : ‖K' a b z‖ ≤ C := hC a b _
    have hS {z : Shell (m+2) × Shell (n+2)} (hz : K' a b z ≠ 0) :
        (∀ i, ‖z.1 i‖ ≤ R) ∧ ∀ i, ‖z.2 i‖ ≤ R := by
      obtain ⟨h₁,h₂⟩ := hK a b hz
      exact ⟨fun i => by simpa only [show ShellMotion Q (m+2) z.1 i = Q (z.1 i) from rfl,
          LinearIsometryEquiv.norm_map] using h₁ i,
        fun i => by simpa only [show ShellMotion Q (n+2) z.2 i = Q (z.2 i) from rfl,
          LinearIsometryEquiv.norm_map] using h₂ i⟩
    exact spatialTrialActiveSpinIntegrand_integrable c (spectatorMeasure V s d)
      (trialUnchangedEnergy_measurable s d) hR (fun _ _ => hM) (fun _ _ => hB)
      (fun _ _ => @hS) (A v) a e
  have hInt₀ : ∀ᵐ y ∂rowMeasure c V s d m, ∀ a b,
      Integrable (fun z => K a b ((rowOut c y).2,(rowIn c y z).2) * A v (rowIn c y z) b)
        (incomingMeasure n) :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b =>
      spatialTrialActiveSpinIntegrand_integrable c (spectatorMeasure V s d)
        (trialUnchangedEnergy_measurable s d) hR hmK hC hK (A v) a b
  filter_upwards [row_relabel_ae (row_ae hR hmK hC hK s d (A v)),
    he.quasiMeasurePreserving.ae (row_ae hR hmK hC hK s d v'),
    incoming_ae c s d m n (changedLegInput_rotation_ae x hV g hInv s d (n+2) v),
    row_relabel_ae hInt, row_relabel_ae hInt₀] with y hy hy' hIn hI hI₀ a
  rw [hy' a]
  have hRow (i b) : totalRow (c := c) (V := V) hR hmK hC hK s d (A v)
        (rowOut c (rowRelabel y i)) b =
      ∑ e, ∫ z, K b e ((rowOut c y).2,(rowIn c y z).2) * A v (rowIn c (rowRelabel y i) z) e
        ∂incomingMeasure n := hy i b
  let G' a b (z : Shell n × Space3) := K' a b ((rowOut c y).2,(rowIn c y z).2)
  let G a b (z : Shell n × Space3) := K a b ((rowOut c y).2,(rowIn c y z).2)
  let u (i : Labels s d) (e : Spins (n+2)) (z : Shell n × Space3) :=
    A v (rowIn c (rowRelabel y i) z) e
  have hKE a e z : (∑ b, G' a b z * spinWeight Q b e) = ∑ b, spinWeight Q a b * G b e z :=
    hk g _ _ (row_on_conservation s d m n y z) a e
  refine Eq.trans (Eq.trans ?_ (integral_matrix_intertwine G' G (spinWeight Q) (spinWeight Q)
    (wLabel Q (label y.1.1)) u (fun a b i e => hI i a b e)
    (fun a b i => hI₀ i a b) hKE a)) ?_
  · apply Finset.sum_congr rfl
    intro b _
    rw [← (incomingMotion_preserving Q n).integral_comp (incomingMotion Q n).measurableEmbedding]
    apply integral_congr_ae
    filter_upwards [hIn] with z hz
    change K a b ((rowOut c (outputMotion Q s d m y)).2,
      (rowIn c (outputMotion Q s d m y) (incomingMotion Q n z)).2) *
        v' (rowIn c (outputMotion Q s d m y) (incomingMotion Q n z)) b = _
    rw [rowOut_motion, rowIn_motion]
    have hx : v' (carrierMotion Q s d (n+2) (rowIn c y z)) b =
        ∑ i, ∑ e, (wLabel Q (label y.1.1) i * spinWeight Q b e) * u i e z := hz b
    rw [hx]
    rfl
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
      congrArg (fun t => (wLabel Q (label y.1.1) i * spinWeight Q a b) * t) (hRow i b).symm

private theorem integral_labels {V : Set Space3} {s d m : ℕ} (f : RowOutput s d m → ℂ)
    (hf : Integrable f (rowMeasure c V s d m)) :
    (∫ y, f y ∂rowMeasure c V s d m) =
      ∫ k : (Shell d × Shell s) × (Space3 × Shell (m+1)),
        ∑ i : Labels s d, f ((labelled k.1 i,k.2.1),k.2.2)
        ∂(spectatorMomentumMeasure V s d).prod ((trialSpatialMeasure c).prod volume) := by
  let e := rowLabelsChart s d m
  have he := (rowLabelsChart_preserving c V s d m).symm e
  rw [← he.integral_comp e.symm.measurableEmbedding f]
  change (∫ z, (f ∘ e.symm) z ∂_) = _
  rw [integral_prod _ (he.integrable_comp_of_integrable hf)]
  simp_rw [integral_count]
  rfl

private def rowMix (g : VacancySO3) {s d m : ℕ}
    (u : RowOutput s d m → Spins (m+2) → ℂ) (y : RowOutput s d m) (a : Spins (m+2)) : ℂ :=
  ∑ i, ∑ b, (wLabel (spatial g) (label y.1.1) i * spinWeight (spatial g) a b) * u (rowRelabel y i) b

set_option maxHeartbeats 1500000 in
private theorem row_pairing_spin (g : VacancySO3) {s d m : ℕ}
    (u v u' v' : RowOutput s d m → EuclideanSpace ℂ (Spins (m+2)))
    (hf : Integrable (fun y => ⟪u y, v y⟫_ℂ) (rowMeasure c V s d m))
    (hf' : Integrable (fun y => ⟪u' y, v' y⟫_ℂ) (rowMeasure c V s d m))
    (hu : ∀ᵐ y ∂rowMeasure c V s d m, ∀ a, u' y a = rowMix g (fun y i => u y i) y a)
    (hv : ∀ᵐ y ∂rowMeasure c V s d m, ∀ a, v' y a = rowMix g (fun y i => v y i) y a) :
    (∫ y, ⟪u' y, v' y⟫_ℂ ∂rowMeasure c V s d m) =
      ∫ y, ⟪u y, v y⟫_ℂ ∂rowMeasure c V s d m := by
  rw [integral_labels _ hf', integral_labels _ hf]
  apply integral_congr_ae
  let ec := rowLabelsChart s d m
  have hc := (rowLabelsChart_preserving c V s d m).symm ec
  have hP := ae_ae_of_ae_prod (hc.quasiMeasurePreserving.ae (hu.and hv))
  filter_upwards [hP] with k hk'
  have hk := ae_count_iff.mp hk'
  let y (i : Labels s d) : RowOutput s d m := ((labelled k.1 i,k.2.1),k.2.2)
  have hL (i : Labels s d) : ⟪u' (y i), v' (y i)⟫_ℂ =
      ∑ a, conj (rowMix g (fun y i => u y i) (y i) a) * rowMix g (fun y i => v y i) (y i) a := by
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    apply Finset.sum_congr rfl
    intro a _
    have h₁ : u' (y i) a = rowMix g (fun y i => u y i) (y i) a := (hk i).1 a
    have h₂ : v' (y i) a = rowMix g (fun y i => v y i) (y i) a := (hk i).2 a
    rw [h₁,h₂,mul_comm]
  change (∑ i, ⟪u' (y i), v' (y i)⟫_ℂ) = ∑ i, ⟪u (y i), v (y i)⟫_ℂ
  refine (Finset.sum_congr rfl fun i _ => hL i).trans ?_
  have hl (i : Labels s d) : label (y i).1.1 = i := by rcases i with ⟨_,_⟩; rfl
  have hmix (f : RowOutput s d m → EuclideanSpace ℂ (Spins (m+2))) (i : Labels s d) (a : Spins (m+2)) :
      rowMix g (fun y i => f y i) (y i) a =
        ∑ l, ∑ b, (wLabel (spatial g) i l * spinWeight (spatial g) a b) * f (y l) b := by
    unfold rowMix
    rw [hl]
  calc
    _ = ∑ i, ∑ a, conj (∑ l, ∑ b, (wLabel (spatial g) i l * spinWeight (spatial g) a b) * u (y l) b) *
        (∑ l, ∑ b, (wLabel (spatial g) i l * spinWeight (spatial g) a b) * v (y l) b) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by
        rw [hmix u, hmix v]
    _ = ∑ i, ∑ a, conj (u (y i) a) * v (y i) a :=
      label_spin_inner g (fun i a => u (y i) a) (fun i a => v (y i) a)
    _ = _ := by
      exact Finset.sum_congr rfl fun i _ => by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [RCLike.inner_apply, mul_comm]

set_option maxHeartbeats 1600000 in
include hV in
private theorem row_pairing_rotation (g : VacancySO3) (hInv : PreservesAnnulus V (spatial g))
    {s d m : ℕ} (u v u' v' : TrialActiveSpinL2 (spectatorMeasure V s d) (m+2))
    (hu : ∀ᵐ y ∂rowMeasure c V s d m, ∀ a,
      u' (rowOut c (outputMotion (spatial g) s d m y)) a =
        rowMix g (fun y i => u (rowOut c y) i) y a)
    (hv : ∀ᵐ y ∂rowMeasure c V s d m, ∀ a,
      v' (rowOut c (outputMotion (spatial g) s d m y)) a =
        rowMix g (fun y i => v (rowOut c y) i) y a) :
    ⟪u', v'⟫_ℂ = ⟪u, v⟫_ℂ := by
  let e := spectatorOutgoing c (S := Spectator s d) (m := m+1)
  let he := spectatorOutgoing_preserving c (spectatorMeasure V s d) (m := m+1)
  let q := outputMotion (spatial g) s d m
  let hq := outputMotion_preserving c hV hInv s d m
  rw [L2.inner_def, L2.inner_def, ← he.integral_comp e.measurableEmbedding,
    ← he.integral_comp e.measurableEmbedding, ← hq.integral_comp q.measurableEmbedding]
  exact row_pairing_spin g (fun y => u (rowOut c y)) (fun y => v (rowOut c y))
    (fun y => u' (rowOut c (q y))) (fun y => v' (rowOut c (q y)))
    (he.integrable_comp_of_integrable (L2.integrable_inner u v))
    (hq.integrable_comp_of_integrable (he.integrable_comp_of_integrable (L2.integrable_inner u' v')))
    hu hv

set_option maxHeartbeats 1600000 in
theorem cartesianSlice_rotation (g : VacancySO3) (hInv : PreservesAnnulus V (spatial g))
    (hk : RotationLaw c K) (s d : ℕ) (r : ℝ) :
    Commute (trialAnnularFockSlice x.F hV (m+2) (n+2) s d r
      (trialCartesianAnnularRow hV c hR hmK hC hK 0 s d))
      (unitaryOp (x.F.boost (physicalRotationLorentz g))) := by
  let U := x.F.boost (physicalRotationLorentz g)
  let O := trialAnnularFockChangedLegInput x.F hV s d (m+2)
  let I := trialAnnularFockChangedLegInput x.F hV s d (n+2)
  let T := totalRow (c := c) (V := V) hR hmK hC hK s d
  rw [cartesianSlice_eq]
  apply Commute.smul_left
  ext v : 1
  apply ext_inner_left ℂ
  intro w
  obtain ⟨w, rfl⟩ := U.surjective w
  change ⟪U w, O.adjoint (T (I (U v)))⟫_ℂ = ⟪U w, U (O.adjoint (T (I v)))⟫_ℂ
  rw [U.inner_map_map, O.adjoint_inner_right, O.adjoint_inner_right]
  have he := spectatorOutgoing_preserving c (spectatorMeasure V s d) (m := m+1)
  have ho : ∀ᵐ y ∂rowMeasure c V s d m, ∀ a,
      O (U w) (rowOut c (outputMotion (spatial g) s d m y)) a =
        rowMix g (fun y i => O w (rowOut c y) i) y a := by
    filter_upwards [he.quasiMeasurePreserving.ae (changedLegInput_rotation_ae x hV g hInv s d (m+2) w)]
      with y hy a
    rw [rowOut_motion]
    exact hy a
  have hi : ∀ᵐ y ∂rowMeasure c V s d m, ∀ a,
      T (I (U v)) (rowOut c (outputMotion (spatial g) s d m y)) a =
        rowMix g (fun y i => T (I v) (rowOut c y) i) y a :=
    row_input_rotation_ae x hV hR hmK hC hK g hInv hk s d v
  exact row_pairing_rotation hV g hInv (O w) (T (I v)) (O (U w)) (T (I (U v))) ho hi

variable {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L)

theorem trialCartesianFockSeries_rotation (g : VacancySO3) (hInv : PreservesAnnulus V (spatial g))
    (hk : RotationLaw c K) :
    Commute (trialCartesianFockSeries x.F hV c hR hmK hC hK hr hL 0)
      (unitaryOp (x.F.boost (physicalRotationLorentz g))) := by
  let Q := unitaryOp (x.F.boost (physicalRotationLorentz g))
  let T := trialCartesianAnnularRow hV c hR hmK hC hK 0
  let hT := trialCartesianAnnularRow_bound hV c hR hmK hC hK 0
  let hC₀ := trialCartesianSpinPrice_nonneg m n R C
  ext v : 1
  change trialAnnularSeries x.F hV (m+2) (n+2) hr hL hC₀ T hT (Q v) =
    Q (trialAnnularSeries x.F hV (m+2) (n+2) hr hL hC₀ T hT v)
  refine HasSum.unique (trialAnnularSeries_hasSum x.F hV (m+2) (n+2) hr hL hC₀ T hT (Q v)) ?_
  apply ((trialAnnularSeries_hasSum x.F hV (m+2) (n+2) hr hL hC₀ T hT v).mapL Q).congr_fun
  intro z
  by_cases hz : (z.1 : ℝ) ≤ L*r^2
  · simp only [trialAnnularCutSlice, ite_eq_left hz]
    exact DFunLike.congr_fun (cartesianSlice_rotation x hV hR hmK hC hK g hInv hk z.1 z.2 r).eq v
  · simp only [trialAnnularCutSlice, ite_eq_right hz, zero_apply, map_zero]

end FittedCartesianSymmetry
end QG.Scalar.Scattering
