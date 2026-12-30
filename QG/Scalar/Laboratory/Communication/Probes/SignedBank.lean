import QG.Scalar.Laboratory.Communication.Offers.StageParity
import QG.Scalar.Laboratory.Dials.LabCircleQuantitativeStock

/-! Scalar sign on the sharp capped packet space and simultaneous finite stock selection. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace Topology
open QG.ScalarModel QG.Boson QG.Recognition QG.Canonical.Timing QG.Canonical.InstalledSupply
open QG.ScalarModel.Lab (Frequency Ordinary)
open QG.Scalar.Laboratory QG.Scalar.Microscopic

namespace QG.Scalar.Measurements.Laboratory.SignedBank

open private exponential_sign from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign

variable {c : Constants} {x : Realized c}

private theorem sign_annular {f : Amp} (hf : Annular f) : Annular (signAmp f) := by
  obtain ⟨a, b, ha, hab, hSupport⟩ := hf.2.2
  refine ⟨sign_valid hf.1, ?_, a, b, ha, hab, ?_⟩
  · intro i m
    by_cases hi : i = sc
    · simpa only [signAmp, ite_eq_left hi] using (hf.2.1 i m).neg
    · simpa only [signAmp, ite_eq_right hi] using hf.2.1 i m
  · intro k hk
    funext i
    have he : f k i = 0 := congrFun (hSupport k hk) i
    simp [signAmp, he]

private theorem sign_remainder {ι : Type} {e : ι → Amp} (he : ∀ i, TensorOnly (e i))
    (f : RemainderAmplitude e) (i : ι) :
    pairAmp (e i) (signAmp f.val.val) = 0 := by
  have h : signAmp (e i) =ᵐ[volume] e i := by
    filter_upwards [he i] with k hk
    funext j
    by_cases hj : j = sc <;> simp [signAmp, hj, hk]
  have hPair : pairAmp (signAmp (e i)) (signAmp f.val.val) =
      pairAmp (e i) (signAmp f.val.val) := by
    unfold pairAmp
    apply integral_congr_ae
    filter_upwards [h] with k hk
    rw [hk]
  rw [← hPair, sign_pair, f.property]

private theorem sign_truncated (N : ℕ) {f : Amp} (hf : Amplitude f) :
    x.θ.boundary.symmetry.sign (dialTruncatedCoherent x N f) =
      dialTruncatedCoherent x N (signAmp f) := by
  apply (visitSectors x).ext
  intro n
  change x.F.wave n (x.θ.boundary.symmetry.sign (dialTruncatedCoherent x N f)) =ᵐ[volume]
    x.F.wave n (dialTruncatedCoherent x N (signAmp f))
  filter_upwards [QG.Scalar.Binding.RowSign.wave_sign x.θ.boundary.symmetry n (dialTruncatedCoherent x N f),
    dialTruncatedCoherent_wave x N n hf, dialTruncatedCoherent_wave x N n (sign_valid hf)]
    with k hs h₁ h₂
  funext σ
  rw [hs σ, h₁, h₂]
  by_cases hn : n ≤ N
  · simp only [ite_eq_left hn, exponential_sign]
  · simp only [ite_eq_right hn, Pi.zero_apply, mul_zero]

private theorem sign_packet {ι : Type} (e : ι → Amp) (he : ∀ i, TensorOnly (e i))
    {v : x.H.E} (hv : v ∈ dialPhysicalPacketSpace x e) :
    x.θ.boundary.symmetry.sign v ∈ dialPhysicalPacketSpace x e := by
  let L := x.θ.boundary.symmetry.sign.toLinearEquiv.toLinearMap
  have h : dialPhysicalPacketSpace x e ≤ (dialPhysicalPacketSpace x e).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨N, f, hf, rfl⟩
    change x.θ.boundary.symmetry.sign (dialTruncatedCoherent x N f.val.val) ∈
      dialPhysicalPacketSpace x e
    rw [sign_truncated N hf.1]
    let g : RemainderAmplitude e :=
      ⟨⟨signAmp f.val.val, sign_valid hf.1⟩, sign_remainder he f⟩
    exact Submodule.subset_span ⟨N, g, sign_annular hf, rfl⟩
  exact h hv

/-- The physical scalar sign preserves the annular packet core at the same closed energy cut. -/
theorem sign_capped_packet {ι : Type} [Fintype ι] (e : ι → Amp) (he : ∀ i, TensorOnly (e i))
    (D : ℝ) {v : x.H.E} (hv : v ∈ dialCappedPhysicalPacketSpace x e D) :
    x.θ.boundary.symmetry.sign v ∈ dialCappedPhysicalPacketSpace x e D := by
  refine ⟨sign_packet e he hv.1, ?_⟩
  have hvCut : x.F.energy.P (Iic D) v = v := sub_eq_zero.mp hv.2
  change x.F.energy.P (Iic D) (x.θ.boundary.symmetry.sign v) - x.θ.boundary.symmetry.sign v = 0
  apply sub_eq_zero.mpr
  apply (labEnergyCutoff_iff_wave x D _).mpr
  intro n
  filter_upwards [QG.Scalar.Binding.RowSign.wave_sign x.θ.boundary.symmetry n v,
    (labEnergyCutoff_iff_wave x D v).mp hvCut n] with k hs hv
  intro hD
  funext σ
  rw [hs σ, hv hD, Pi.zero_apply, mul_zero]

variable {r : ℕ} {T : Columns x.H (Clock r → ℕ)} {f : Preset → Frequency r → Amp}

private theorem enlarge_slice (P : DialPacketCore T f) (D : ℝ)
    {V : Submodule ℂ T.rem.E} [Module.Finite ℂ V] (hV : V ≤ P.cappedSpace D)
    (hSign : ∀ v ∈ (P.cappedSpace D).map (T.V 0).toLinearMap,
      x.θ.boundary.symmetry.sign v ∈ (P.cappedSpace D).map (T.V 0).toLinearMap) :
    ∃ (W : Submodule ℂ T.rem.E) (_hWfin : Module.Finite ℂ W) (hW : W ≤ P.cappedSpace D),
      V ≤ W ∧ Function.Commute (P.slice W (hW.trans (P.cappedSpace_le D))).stockProjection
        x.θ.boundary.symmetry.sign := by
  let L := (T.V 0).toLinearMap
  let U := x.θ.boundary.symmetry.sign
  obtain ⟨K, hKfin, hVK, hKG, hComm⟩ :=
    StageParity.enlarge_sign_invariant U (QG.Scalar.Binding.RowSign.involutive x.θ.boundary.symmetry)
      (Submodule.map_mono (f := L) hV) hSign
  let W := K.comap L
  let restr := (L.domRestrict W).codRestrict K (fun v => v.property)
  have hWfin : Module.Finite ℂ W := Module.Finite.of_injective restr
    (fun a b hab => Subtype.ext ((T.V 0).injective (congrArg Subtype.val hab)))
  have hW : W ≤ P.cappedSpace D := by
    intro v hv
    obtain ⟨u, hu, huv⟩ := Submodule.mem_map.mp (hKG hv)
    exact (T.V 0).injective huv ▸ hu
  have hVW : V ≤ W := fun v hv => hVK (Submodule.mem_map.mpr ⟨v, hv, rfl⟩)
  let A := P.slice W (hW.trans (P.cappedSpace_le D))
  let : CompleteSpace K := FiniteDimensional.complete ℂ K
  have hRange : Set.range A.empty = (K : Set x.H.E) := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      exact u.property
    · intro hv
      obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp (hKG hv)
      exact ⟨⟨u, hv⟩, rfl⟩
  have hProj : A.stockProjection = K.starProjection := by
    ext v
    symm
    apply K.eq_starProjection_of_mem_of_inner_eq_zero
    · rw [← SetLike.mem_coe, ← hRange]
      exact ⟨_, rfl⟩
    · intro y hy
      rw [← SetLike.mem_coe, ← hRange] at hy
      obtain ⟨u, rfl⟩ := hy
      change ⟪v - A.empty (A.empty.toContinuousLinearMap.adjoint v), A.empty u⟫_ℂ = 0
      rw [inner_sub_left, A.empty.inner_map_map, adjoint_inner_left]
      exact sub_self _
  refine ⟨W, hWfin, hW, hVW, ?_⟩
  change Function.Commute A.stockProjection U
  rw [hProj]
  exact hComm

/-- A finite family of normalized presentations and a compact set of dated vectors
use one sign-invariant slice. The additive errors are measured against the exact
physical image of the capped packet space. -/
theorem exists_slice_near_capped_distance (P : DialPacketCore T f) (D : ℝ)
    (e : T.rem.E) (he : ‖e‖ = 1) (heG : e ∈ closure (P.cappedSpace D : Set T.rem.E))
    (hSign : ∀ v ∈ (P.cappedSpace D).map (T.V 0).toLinearMap,
      x.θ.boundary.symmetry.sign v ∈ (P.cappedSpace D).map (T.V 0).toLinearMap)
    {ι : Type*} [Finite ι] (u : ι → ℕ → x.H.E) (hu : ∀ i, HasSum (fun j => ‖u i j‖ ^ 2) 1)
    {K : Set x.H.E} (hK : IsCompact K) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let G := P.cappedSpace D
    let distSq (v : x.H.E) :=
      (Metric.infDist v (T.V 0 '' (G : Set T.rem.E))) ^ 2
    ∃ (W : Submodule ℂ T.rem.E) (_hWfin : Module.Finite ℂ W) (hW : W ≤ G),
      let B := P.slice W (hW.trans (P.cappedSpace_le D))
      B.stockProjection ≠ 0 ∧ Function.Commute B.stockProjection x.θ.boundary.symmetry.sign ∧
      (∀ i, (∑' j, ENNReal.ofReal (‖u i j - B.stockProjection (u i j)‖ ^ 2)) ≤
        (∑' j, ENNReal.ofReal (distSq (u i j))) + ENNReal.ofReal (ε ^ 2)) ∧
      ∀ w ∈ K, ‖w - B.stockProjection w‖ ^ 2 ≤ distSq w + η ^ 2 := by
  let G := P.cappedSpace D
  let distSq (v : x.H.E) := (Metric.infDist v (T.V 0 '' (G : Set T.rem.E))) ^ 2
  let v (i : Option ι) (j : ℕ) : x.H.E :=
    i.elim (if j = 0 then T.V 0 e else 0) (fun k => u k j)
  have hv (i : Option ι) : HasSum (fun j => ‖v i j‖ ^ 2) 1 := by
    cases i with
    | some i => exact hu i
    | none =>
      apply (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun
      intro j
      by_cases hj : j = 0 <;> simp [v, hj, (T.V 0).norm_map, he]
  have hEach (i : Option ι) :
      ∃ (V : Submodule ℂ T.rem.E) (_hVfin : Module.Finite ℂ V) (hV : V ≤ G),
        let A := P.slice V (hV.trans (P.cappedSpace_le D))
        A.stockProjection ≠ 0 ∧
        ((∑' j, ENNReal.ofReal (‖v i j - A.stockProjection (v i j)‖ ^ 2)) ≤
          (∑' j, ENNReal.ofReal (distSq (v i j))) + ENNReal.ofReal (ε ^ 2)) ∧
        ∀ w ∈ K, ‖w - A.stockProjection w‖ ^ 2 ≤ distSq w + η ^ 2 := by
    obtain ⟨V, hVfin, hV, hNZ, hReset, hDated⟩ :=
      P.exists_slice_near_capped_distance D e he heG (fun _ => v i) (fun _ => hv i) hK hε hη
    exact ⟨V, hVfin, hV, hNZ, hReset false, hDated⟩
  choose V hVfin hV hNZ hReset hDated using hEach
  let V₁ := ⨆ i, V i
  let (i : Option ι) : Module.Finite ℂ (V i) := hVfin i
  have hV₁fin : Module.Finite ℂ V₁ := Submodule.finite_iSup V
  have hV₁ : V₁ ≤ G := iSup_le hV
  obtain ⟨W, hWfin, hW, hV₁W, hComm⟩ := enlarge_slice P D hV₁ hSign
  let A (i : Option ι) := P.slice (V i) ((hV i).trans (P.cappedSpace_le D))
  let B := P.slice W (hW.trans (P.cappedSpace_le D))
  have hVW (i : Option ι) : V i ≤ W := (le_iSup V i).trans hV₁W
  have hMono (i : Option ι) (z : x.H.E) :
      ‖z - B.stockProjection z‖ ^ 2 ≤ ‖z - (A i).stockProjection z‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (P.slice_error_mono ((hV i).trans (P.cappedSpace_le D))
        (hW.trans (P.cappedSpace_le D)) (hVW i) z) 2
  refine ⟨W, hWfin, hW, ?_, hComm, ?_, ?_⟩
  · intro hz
    apply hNZ none
    ext z
    let q : V none := (A none).empty.toContinuousLinearMap.adjoint z
    let p : W := ⟨q, hVW none q.property⟩
    have hp := B.stockProjection_fixed p
    change B.stockProjection ((A none).stockProjection z) = (A none).stockProjection z at hp
    rwa [show B.stockProjection = 0 from hz, zero_apply, eq_comm] at hp
  · intro i
    exact (ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (hMono (some i) (u i j))).trans
      (hReset (some i))
  · intro z hz
    exact (hMono none z).trans (hDated none z hz)

end QG.Scalar.Measurements.Laboratory.SignedBank
