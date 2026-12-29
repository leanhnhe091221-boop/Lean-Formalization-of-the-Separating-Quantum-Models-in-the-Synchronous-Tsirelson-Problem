import SynchronousBinary.Tsirelson.Restricted
import SynchronousBinary.Tsirelson.ScalarTraceComparison
import SynchronousBinary.Tsirelson.CentralCutComparison

/-! The tracial ultraproduct of factors is a factor. A maximal partial
isometry between a projection and its complement detects any nontrivial
central projection after passage to the ultraproduct. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Restricted
open Filter VonNeumannFactor VonNeumannOrder
open scoped ComplexOrder Topology CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

/-- The smaller of two trace masses is attained by a partial isometry.
The maximality argument follows ScalarTrace.compare_strict. -/
theorem partial_isometry_min {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (factor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (P Q : M.toStarSubalgebra) (p : IsStarProjection P) (q : IsStarProjection Q) :
    ∃ v : M.toStarSubalgebra, ‖v‖ ≤ 1 ∧ P * v = v ∧ v * Q = v ∧
      (τ (star v*v)).re = min (τ P).re (τ Q).re := by
  let S : Set (PartialIsometry M) := {T | T.initial ≤ Q ∧ T.final ≤ P}
  let Z := PartialIsometry.zero M
  have hz : Z ∈ S := by
    constructor
    · simpa only [Z, PartialIsometry.zero, PartialIsometry.initial, star_zero, zero_mul] using q.nonneg
    · simpa only [Z, PartialIsometry.zero, PartialIsometry.final, star_zero, zero_mul] using p.nonneg
  obtain ⟨T, ht, maximal⟩ := zorn_le₀ S (by
    intro c hc chain
    rcases c.eq_empty_or_nonempty with he | hne
    · exact ⟨Z, hz, by simp [he]⟩
    · let : Nonempty c := hne.to_subtype
      let : IsDirectedOrder c := chain.directedOn.isDirectedOrder
      obtain ⟨W, _, hw, wi, wf⟩ := PartialIsometry.monotone_strong_limit
        (fun V : c => V.val) (fun _ _ h => h)
      exact ⟨W, ⟨wi ⟨Q,q⟩ (fun v => (hc v.property).1), wf ⟨P,p⟩ (fun v => (hc v.property).2)⟩,
        fun v hv => hw ⟨v,hv⟩⟩)
  have hi : T.initial ≤ Q := ht.1
  have hf : T.final ≤ P := ht.2
  have hP := (T.final_projection.le_iff_sub p).mp hf
  have hQ := (T.initial_projection.le_iff_sub q).mp hi
  have full : T.initial = Q ∨ T.final = P := by
    by_contra! hn
    obtain ⟨U, hu, _, _, ui, uf, tr⟩ := nonzero_corner_partial_isometry M factor
      (P - T.final) (Q - T.initial) hP hQ
      (sub_ne_zero.mpr (Ne.symm hn.2)) (sub_ne_zero.mpr (Ne.symm hn.1))
    let V : PartialIsometry M := ⟨U,tr⟩
    obtain ⟨W, wi, wf, le, diff⟩ := PartialIsometry.corner_extension P Q p q T V hi hf ui uf hu
    exact diff (le_antisymm (maximal ⟨wi,wf⟩ le) le)
  refine ⟨T.val,T.norm_le_one,?_,?_,?_⟩
  · have he := (T.final_projection.le_iff_mul_eq_right p).mp hf
    exact calc
      _ = P * (T.final * T.val) := by rw [T.final_mul]
      _ = _ := by rw [← mul_assoc, he, T.final_mul]
  · have he := (T.initial_projection.le_iff_mul_eq_left q).mp hi
    exact calc
      _ = T.val * T.initial * Q := by rw [T.mul_initial]
      _ = _ := by rw [mul_assoc, he, T.mul_initial]
  · change (τ T.initial).re = _
    have et : τ T.initial = τ T.final := cyc _ _
    have hp : (τ T.final).re ≤ (τ P).re := (Complex.le_def.mp (τ.monotone hf)).1
    have hq : (τ T.initial).re ≤ (τ Q).re := (Complex.le_def.mp (τ.monotone hi)).1
    rw [← et] at hp
    rcases full with hh|hh
    · rw [hh] at hp ⊢
      exact (min_eq_right hp).symm
    · rw [et,hh] at hq ⊢
      exact (min_eq_left hq).symm

theorem factor_of_central_projections (Y : Space)
    (hf : ∀ a, Y.tr (star a*a) = 0 → a = 0)
    (hc : ∀ p : Y.Alg, IsStarProjection p → (∀ a, Commute p a) → p = 0 ∨ p = 1) :
    IsFactor Y.M := by
  have zero (a : Y.Alg) (ha : 0 ≤ a) (h : Y.tr a = 0) : a = 0 := by
    have he : star (CFC.sqrt a)*CFC.sqrt a = a := by
      rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ ha]
    have hz := hf (CFC.sqrt a) (by rw [he,h])
    rw [← he,hz,mul_zero]
  have sa (a : Y.Alg) (ha : IsSelfAdjoint a) (ca : ∀ b, Commute a b) :
      a = Y.tr a • 1 := by
    let x := a - Y.tr a • (1 : Y.Alg)
    have hx : IsSelfAdjoint x := ha.sub
      ((show IsSelfAdjoint (Y.tr a) from ha.map Y.tr).smul (by simp [IsSelfAdjoint]))
    have tx : Y.tr x = 0 := by simp [x,Y.one]
    have cx (b : Y.Alg) : Commute x b :=
      (ca b).sub_left ((Commute.one_left b).smul_left _)
    have h (b : Y.Alg) : x⁺ * b * x⁻ = 0 := by
      have e : Commute x⁺ b := (cx b).cfcₙ_real (·⁺)
      rw [e.eq,mul_assoc,CFC.posPart_mul_negPart,mul_zero]
    obtain ⟨z,hz,cz,hneg,hpos⟩ := CentralCut.central_support Y.M _ _ h
    have eq := congrArg Y.tr (CFC.posPart_sub_negPart x hx)
    rw [map_sub,tx] at eq
    apply sub_eq_zero.mp
    change x = 0
    rw [← CFC.posPart_sub_negPart x hx]
    rcases hc z hz cz with h0|h1
    · rw [h0,zero_mul] at hneg
      have hp := zero _ (CFC.posPart_nonneg x)
        (by rw [sub_eq_zero.mp eq,← hneg,map_zero])
      rw [hp,← hneg,sub_zero]
    · rw [h1,mul_one] at hpos
      have hn := zero _ (CFC.negPart_nonneg x)
        (by rw [← sub_eq_zero.mp eq,hpos,map_zero])
      rw [hpos,hn,sub_zero]
  intro z hz
  have hs (b : Y.Alg) : Commute (star z) b := (hz (star b)).star_left
  have hr (b : Y.Alg) : Commute (realPart z : Y.Alg) b := by
    rw [realPart_apply_coe]
    exact ((hz b).add_left (hs b)).smul_left _
  have hi (b : Y.Alg) : Commute (imaginaryPart z : Y.Alg) b := by
    rw [imaginaryPart_apply_coe]
    exact (((hz b).sub_left (hs b)).smul_left _).smul_left _
  refine ⟨Y.tr (realPart z) + Complex.I * Y.tr (imaginaryPart z),?_⟩
  rw [add_smul,mul_smul,← sa _ (realPart z).property hr,
    ← sa _ (imaginaryPart z).property hi,realPart_add_I_smul_imaginaryPart]

theorem product_factor (X : ℕ → Space) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hf : ∀ n, IsFactor (X n).M) : IsFactor (product X U).M := by
  apply factor_of_central_projections _ (faithful X U)
  intro p hp hc
  obtain ⟨q,hq,hQ⟩ := lift_projection X U hU p hp
  choose v hv hl hr ht using fun n =>
    partial_isometry_min (X n).M (hf n) (X n).tr (X n).cyc _ _ (hQ n) (hQ n).one_sub
  let w := bounded X v 1 hv
  have hw : q*w = w := ext X _ _ hl
  have hw' : w*(1-q) = w := ext X _ _ hr
  have hz : mk X U w = 0 := by
    have h := congrArg (mk X U) hw
    have h' := congrArg (mk X U) hw'
    rw [map_mul,hq,(hc _).eq] at h
    rw [map_mul,map_sub,map_one,hq,mul_sub,mul_one,h,sub_self] at h'
    exact h'.symm
  let Y := product X U
  have hlim (a : Sections X) : Tendsto (fun n => ((X n).tr (a n)).re)
      (U : Filter ℕ) (𝓝 (Y.tr (mk X U a)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (trace_tendsto X U a)
  have he := tendsto_nhds_unique (hlim (star w*w))
    (((hlim q).min (hlim (1-q))).congr (fun n => (ht n).symm))
  rw [map_mul (mk X U),hz,mul_zero,map_zero,Complex.zero_re,
    map_sub (mk X U),map_one,hq] at he
  have z (e : Y.Alg) (pe : IsStarProjection e) (h : 0 = (Y.tr e).re) : e = 0 := by
    apply faithful X U
    rw [pe.isSelfAdjoint.star_eq,pe.isIdempotentElem.eq]
    exact Complex.ext h.symm (Y.tr.map_nonneg pe.nonneg).2.symm
  rcases le_total (Y.tr p).re (Y.tr (1-p)).re with h|h
  · exact Or.inl (z p hp (he.trans (min_eq_left h)))
  · exact Or.inr (sub_eq_zero.mp (z _ hp.one_sub (he.trans (min_eq_right h)))).symm

theorem amplification_product_factor (X : Space) (hx : IsFactor X.M)
    (k : ℕ → ℕ) (hk : ∀ n, 0 < k n) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    IsFactor (product (fun n => X.amp (k n) (hk n)) U).M :=
  product_factor _ U hU (fun n => ScalarTrace.amplification_factor (J := Fin (k n)) X.M hx)

end SynchronousBinary.Tsirelson.Restricted
