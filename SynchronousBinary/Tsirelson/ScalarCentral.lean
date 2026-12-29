import SynchronousBinary.Tsirelson.ScalarFace
import SynchronousBinary.Tsirelson.EmbeddingAmplification

/-! ## Comparing projections in a tracial algebra
Use the central support of the unmatched initial projection in the maximal
partial isometry argument. This removes the factor hypothesis. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
open scoped ComplexOrder CStarAlgebra
open OperatorSupport VonNeumannOrder VonNeumannFactor HilbertMatrix MatrixSpectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma central_separation (M : VonNeumannAlgebra H) (P Q : M.toStarSubalgebra)
    (h : ∀ X, P * X * Q = 0) :
    ∃ Z : M.toStarSubalgebra, IsStarProjection Z ∧ (∀ A, Commute Z A) ∧ Z*Q=Q ∧ P*Z=0 := by
  let K₀ : Submodule ℂ H := ⨆ A : M.toStarSubalgebra, ((A*Q : M.toStarSubalgebra) : H →L[ℂ] H).range
  let K := K₀.topologicalClosure
  have hinv (Y : H →L[ℂ] H) (hY : Y∈M) : K∈Module.End.invtSubmodule Y.toLinearMap := by
    apply Submodule.topologicalClosure_mem_invtSubmodule
    rw [Module.End.mem_invtSubmodule]
    apply iSup_le
    intro A
    rintro u ⟨v,rfl⟩
    let B : M.toStarSubalgebra := ⟨Y,hY⟩*A
    apply (le_iSup (fun A : M.toStarSubalgebra => ((A*Q : M.toStarSubalgebra) : H →L[ℂ] H).range) B)
    refine ⟨v,?_⟩
    exact congrArg (fun T : H →L[ℂ] H => T v)
      (show ((B*Q : M.toStarSubalgebra) : H →L[ℂ] H)=Y*((A*Q : M.toStarSubalgebra) : H →L[ℂ] H) from mul_assoc Y _ _)
  have hcinv (Y : H →L[ℂ] H) (hY : Y∈M.commutant) : K∈Module.End.invtSubmodule Y.toLinearMap := by
    apply Submodule.topologicalClosure_mem_invtSubmodule
    rw [Module.End.mem_invtSubmodule]
    apply iSup_le
    intro A
    rintro u ⟨v,rfl⟩
    apply (le_iSup (fun A : M.toStarSubalgebra => ((A*Q : M.toStarSubalgebra) : H →L[ℂ] H).range) A)
    refine ⟨Y v,?_⟩
    exact congrArg (fun T : H →L[ℂ] H => T v)
      ((VonNeumannAlgebra.mem_commutant_iff.mp hY) ((A*Q : M.toStarSubalgebra) : H →L[ℂ] H) (A*Q).property)
  have hZm : K.starProjection∈M := by
    apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M).mpr
    intro Y hY
    rw [Submodule.range_starProjection]
    exact hcinv Y hY
  have hZc : K.starProjection∈M.commutant := by
    apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M.commutant).mpr
    intro Y hY
    rw [Submodule.range_starProjection]
    exact hinv Y (by simpa only [M.commutant_commutant] using hY)
  let Z : M.toStarSubalgebra := ⟨K.starProjection,hZm⟩
  have hZ : IsStarProjection Z := by
    constructor <;> apply Subtype.ext
    · exact (isStarProjection_starProjection (U:=K)).isIdempotentElem.eq
    · exact (isStarProjection_starProjection (U:=K)).isSelfAdjoint.star_eq
  have hcentral : ∀ A : M.toStarSubalgebra, Commute Z A := by
    intro A
    apply Subtype.ext
    exact ((VonNeumannAlgebra.mem_commutant_iff.mp hZc) (A : H →L[ℂ] H) A.property).symm
  have hZQ : Z*Q=Q := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro u
    apply Submodule.starProjection_eq_self_iff.mpr
    apply K₀.le_topologicalClosure
    apply (le_iSup (fun A : M.toStarSubalgebra => ((A*Q : M.toStarSubalgebra) : H →L[ℂ] H).range) 1)
    exact ⟨u,by simp⟩
  have hK : K≤(P : H →L[ℂ] H).ker := by
    apply K₀.topologicalClosure_minimal _ (P : H →L[ℂ] H).isClosed_ker
    apply iSup_le
    intro A
    rintro u ⟨v,rfl⟩
    change (P : H →L[ℂ] H) (((A*Q : M.toStarSubalgebra) : H →L[ℂ] H) v)=0
    have hz : P*(A*Q)=0 := by rw [←mul_assoc,h A]
    exact congrArg (fun T : M.toStarSubalgebra => (T : H →L[ℂ] H) v) hz
  have hPZ : P*Z=0 := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro u
    exact hK (K.starProjection_apply_mem u)
  exact ⟨Z,hZ,hcentral,hZQ,hPZ⟩

theorem corner_link (M : VonNeumannAlgebra H)
    (P Q : M.toStarSubalgebra) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (X : M.toStarSubalgebra) (hX : P*X*Q ≠ 0) :
    ∃ V : M.toStarSubalgebra, V≠0 ∧ IsStarProjection (star V*V) ∧
      IsStarProjection (V*star V) ∧ star V*V≤Q ∧ V*star V≤P ∧ V*(star V*V)=V := by
  let T := P*X*Q
  obtain ⟨V,hVa,hVi,hVf,hVP⟩ := polar_supported M T
  have hTQ : T*Q=T := by dsimp only [T]; rw [mul_assoc,hQ.isIdempotentElem.eq]
  have hPT : P*T=T := by dsimp only [T]; rw [←mul_assoc,←mul_assoc,hP.isIdempotentElem.eq]
  have hQs : Q*star T=star T := by
    simpa only [star_mul,hQ.isSelfAdjoint.star_eq] using congrArg star hTQ
  refine ⟨V,?_,hVi.symm ▸ support_isProjection M (star T),hVf.symm ▸ support_isProjection M T,?_,?_,?_⟩
  · intro hv
    apply hX
    exact hVa.symm.trans (by rw [hv,zero_mul])
  · rw [hVi]
    exact leftSupport_minimal (star (T : H →L[ℂ] H)) (Q : H →L[ℂ] H)
      (hQ.map M.toStarSubalgebra.subtype) (congrArg Subtype.val hQs)
  · rw [hVf]
    exact leftSupport_minimal (T : H →L[ℂ] H) (P : H →L[ℂ] H)
      (hP.map M.toStarSubalgebra.subtype) (congrArg Subtype.val hPT)
  · rwa [hVi]


theorem compare_central (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (faith : ∀ a, τ (star a * a) = 0 → a = 0)
    (P Q : M.toStarSubalgebra) (p : IsStarProjection P) (q : IsStarProjection Q)
    (le : ∀ Z, IsStarProjection Z → (∀ A, Commute Z A) → τ (Z*Q) ≤ τ (Z*P)) :
    ∃ T : M.toStarSubalgebra, star T * T = Q ∧ P * T = T ∧ T * Q = T := by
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
  have sep : ∀ X, (P-T.final)*X*(Q-T.initial) = 0 := by
    intro X
    by_contra ne
    obtain ⟨U,hu,_,_,ui,uf,tr⟩ := corner_link M _ _ hP hQ X ne
    let V : PartialIsometry M := ⟨U,tr⟩
    obtain ⟨W,wi,wf,lt,diff⟩ := PartialIsometry.corner_extension P Q p q T V hi hf ui uf hu
    exact diff (le_antisymm (maximal ⟨wi,wf⟩ lt) lt)
  obtain ⟨A,ha,central,aq,pa⟩ := central_separation M _ _ sep
  have balance : τ (A*T.initial) = τ (A*T.final) := by
    change τ (A * (star T.val * T.val)) = τ (A * (T.val * star T.val))
    rw [← mul_assoc,cyc,← mul_assoc,← (central T.val).eq,mul_assoc]
  have ap : A * (P - T.final) = 0 := ((central _).eq).trans pa
  have z : τ (Q - T.initial) = 0 := by
    apply le_antisymm _ (τ.map_nonneg hQ.nonneg)
    have hz : τ (A * (Q - T.initial)) ≤ τ (A * (P - T.final)) := by
      rw [mul_sub,mul_sub,map_sub,map_sub,balance]
      exact sub_le_sub (le A ha central) le_rfl
    rwa [aq,ap,map_zero] at hz
  have eq : T.initial = Q := by
    exact (sub_eq_zero.mp (faith (Q-T.initial) (by
      rw [hQ.isSelfAdjoint.star_eq,hQ.isIdempotentElem.eq,z]))).symm
  refine ⟨T.val, eq, ?_, by rw [← eq, T.mul_initial]⟩
  have he := (T.final_projection.le_iff_mul_eq_right p).mp hf
  calc
    _ = P * (T.final * T.val) := by rw [T.final_mul]
    _ = _ := by rw [← mul_assoc, he, T.final_mul]

theorem polar_finite (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (faith : ∀ a, τ (star a * a) = 0 → a = 0) (o : M.toStarSubalgebra) :
    ∃ U : M.toStarSubalgebra, star U * U = 1 ∧ U * star U = 1 ∧ 0 ≤ o * U := by
  obtain ⟨V, hV, hi, hf, ht⟩ := polar_supported M (star o)
  let v : PartialIsometry M := ⟨V, by rw [hi, ht]⟩
  have cmp : ∀ Z, IsStarProjection Z → (∀ A, Commute Z A) →
      τ (Z*(1-v.initial)) ≤ τ (Z*(1-v.final)) := by
    intro Z _ hZ
    apply le_of_eq
    rw [mul_sub,mul_sub,map_sub,map_sub]
    have balance : τ (Z*v.initial) = τ (Z*v.final) := by
      change τ (Z * (star V * V)) = τ (Z * (V * star V))
      rw [← mul_assoc,cyc,← mul_assoc,← (hZ V).eq,mul_assoc]
    rw [balance]
  obtain ⟨B,hBi,l,r⟩ := compare_central M τ cyc faith _ _
    v.final_projection.one_sub v.initial_projection.one_sub cmp
  have hBt : B * (star B * B) = B := by rw [hBi,r]
  let b : PartialIsometry M := ⟨B,hBt⟩
  have bi : b.initial = 1 - v.initial := hBi
  have bf : b.final = 1 - v.final := by
    have le : b.final ≤ 1 - v.final := by
      apply (b.final_projection.le_iff_mul_eq_right v.final_projection.one_sub).mpr
      change (1 - v.final) * (B * star B) = B * star B
      rw [← mul_assoc,l]
    have diff := (b.final_projection.le_iff_sub v.final_projection.one_sub).mp le
    have htrace : τ (1 - v.final) = τ b.final := by
      calc
        _ = τ (1 - v.initial) := by
          rw [map_sub,map_sub]
          exact congrArg (fun x => τ 1 - x) (cyc V (star V))
        _ = τ b.initial := by rw [bi]
        _ = _ := cyc _ _
    exact (sub_eq_zero.mp (faith (1-v.final-b.final) (by
      rw [diff.isSelfAdjoint.star_eq,diff.isIdempotentElem.eq,map_sub,htrace,sub_self]))).symm
  obtain ⟨u, _, ui, uf, vle⟩ := PartialIsometry.orthogonal_add v b
    (by rw [bi, v.initial_projection.mul_one_sub_self])
    (by rw [bf, v.final_projection.mul_one_sub_self])
  rw [bi, add_comm, sub_add_cancel] at ui
  rw [bf, add_comm, sub_add_cancel] at uf
  refine ⟨u.val, ui, uf, ?_⟩
  have supp : v.initial * CFC.abs (star o) = CFC.abs (star o) := by
    change star V * V * CFC.abs (star o) = _
    rw [hi, ← support_abs M (star o), support_mul]
  have hu : u.val * CFC.abs (star o) = star o := by
    calc
      _ = u.val * (v.initial * CFC.abs (star o)) := by rw [supp]
      _ = v.val * CFC.abs (star o) := by rw [← mul_assoc, vle.2]
      _ = _ := hV
  have hs : CFC.abs (star o) * star u.val = o := by
    simpa only [star_mul, (CFC.abs_nonneg (star o)).isSelfAdjoint.star_eq, star_star]
      using congrArg star hu
  have eq : o * u.val = CFC.abs (star o) := by
    calc
      _ = CFC.abs (star o) * star u.val * u.val := by rw [hs]
      _ = _ := by rw [mul_assoc, show star u.val * u.val = 1 from ui, mul_one]
  rw [eq]
  exact CFC.abs_nonneg _

end SynchronousBinary.Tsirelson.ScalarTrace
