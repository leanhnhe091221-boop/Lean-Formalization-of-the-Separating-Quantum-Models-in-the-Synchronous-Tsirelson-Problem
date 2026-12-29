import SynchronousBinary.Tsirelson.WordGeneratorSpectralRational
import SynchronousBinary.Tsirelson.GapIndependentBaseScale

/-! The physical coefficient arrays are algebraic after the common
field scale is removed. Automorphisms fixing the parameters relabel
both arrays by the same permutation of the roots. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Rotation
open Matrix Rigid Generator Physical Shift AppendixA Permute
open scoped Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
variable {n : ℕ} {L : Subfield ℝ} {σ : L ≃ₐ[ℚ] L}
    {q : Weights n} {x : Fin 8 → ℝ} {r : Site n → ℝ} {U : Rigid.Mat n}

private lemma fixed_input (h : Matches q (pad8 x)) (t : ℝ)
    (he : ∀ i : Fin 8, let c := if i.val < 3 then x i else t*x i; Carries σ c c)
    (hf : ∀ i, Carries σ (q.first.g i) (q.first.g i))
    (hg : ∀ i, Carries σ (q.second.g i) (q.second.g i)) :
    FixedInput σ q (q.parameters (t*x 3) (t*x 4) (t*x 5) (t*x 6) (t*x 7)) := by
  have hu : Carries σ q.u q.u := by rw [h.u]; exact Carries.one σ
  have hv : Carries σ q.v q.v := by rw [h.v]; exact he 0
  have hw : Carries σ q.w q.w := by rw [h.w]; exact he 1
  have hz : Carries σ q.z q.z := by rw [h.z]; exact he 2
  exact ⟨fixedWeights hu hv hw hz h.sign hf hg,rfl,he 3,he 4,he 5,he 6,he 7⟩

lemma physical_eval (q : Weights n) (x : Fin 8 → ℝ) :
    (q.parameters (x 3) (x 4) (x 5) (x 6) (x 7)).eval (realS q) =
      physicalK q (pad8 x) := by
  rw [q.field_eval]
  exact q.field_appendix (pad8 x)

private lemma scaled_MR (hi : Function.Injective r) (hu : U * Uᵀ = 1)
    (hd : physicalK q (pad8 x) * U = U * diagonal r) {t : ℝ} (ht : t ≠ 0)
    (hw : FixedInput σ q (q.parameters (t*x 3) (t*x 4) (t*x 5) (t*x 6) (t*x 7)))
    (π : Equiv.Perm (Site n)) (ha : ∀ i, Carries σ (t*r i) (t*r (π i)))
    (o i j : Site n) :
    let A := B q (Generator.T q) (q.parameters (x 3) (x 4) (x 5) (x 6) (x 7))
    Carries σ (t * M A U o i j) (t * M A U (π o) (π i) (π j)) ∧
    Carries σ (t * R A U o i j) (t * R A U (π o) (π i) (π j)) := by
  have hK := hw.eval
  rw [scale_eval,physical_eval] at hK
  have hB := hw.form
  rw [scale_form] at hB
  have htr : Function.Injective (fun a => t * r a) := fun _ _ he => hi (mul_left_cancel₀ ht he)
  have htd : (t • physicalK q (pad8 x)) * U = U * diagonal (fun a => t*r a) := by
    rw [smul_mul_assoc,hd,← mul_smul_comm]
    congr 1
    ext a b
    by_cases hab : a = b <;> simp [hab]
  have hP := carries_projector htr htr hu hu htd htd π hK ha
  simpa only [M_smul,R_smul] using
    And.intro (hB.carries_M hP o i j) (hB.carries_R hP o i j)

theorem normalized_MR (h : Matches q (pad8 x)) (hx : AlgebraicIndependent ℚ x)
    (hr : RootList n x r) (hi : Function.Injective r)
    (hu : U * Uᵀ = 1) (hd : physicalK q (pad8 x) * U = U * diagonal r)
    (o i j : Site n) :
    IsAlgebraic (normalizedField x)
      (M (B q (Generator.T q) (q.parameters (x 3) (x 4) (x 5) (x 6) (x 7))) U o i j / x 3) ∧
    IsAlgebraic (normalizedField x)
      (R (B q (Generator.T q) (q.parameters (x 3) (x 4) (x 5) (x 6) (x 7))) U o i j / x 3) := by
  let A := algebraicClosure (normalizedField x) ℝ
  let F := A.toSubfield
  let φ : F ≃ₐ[ℚ] F := AlgEquiv.refl
  have hcoord (k : Fin 8) :
      (if k.val < 3 then x k else (x 3)⁻¹*x k) ∈ F :=
    A.algebraMap_mem (⟨_,scale_coordinates x hx k⟩ : normalizedField x)
  have he := fixed_input (σ := φ) h (x 3)⁻¹ (fun k => carries_of_mem (hcoord k))
    (fun k => carries_of_mem (normalized_amplitudes q x h k).1)
    (fun k => carries_of_mem (normalized_amplitudes q x h k).2)
  have hs (k : Site n) : (x 3)⁻¹*r k ∈ F :=
    mem_algebraicClosure_iff.mpr (normalized_root (hx.ne_zero 3)
      (Fin.val : Site n → ℕ) (2*n+1) (r k) (hr k))
  obtain ⟨hM,hR⟩ := scaled_MR hi hu hd (inv_ne_zero (hx.ne_zero 3)) he 1
    (fun k => carries_of_mem (hs k)) o i j
  have aux {a b : ℝ} (hc : Carries φ ((x 3)⁻¹ * a) b) :
      IsAlgebraic (normalizedField x) (a / x 3) := by
    obtain ⟨z,hz,_⟩ := hc
    rw [div_eq_mul_inv,mul_comm,← hz]
    exact mem_algebraicClosure_iff.mp z.property
  exact ⟨aux hM,aux hR⟩

lemma baseOrbit_of_labeled (h : Matches q (pad8 x)) (hx : AlgebraicIndependent ℚ x)
    (hr : RootList n x r) (hi : Function.Injective r) : BaseOrbit r x q := by
  obtain ⟨p,rfl⟩ := h.relabel hr hi
  intro π
  obtain ⟨F,s,hs,φ,hφ,hx',hf,hg⟩ := h.baseOrbit hx (p.symm.trans (π.trans p))
  refine ⟨F,s ∘ p,fun i => hs (p i),φ,?_,hx',hf,hg⟩
  intro i
  simp [Function.comp_apply,hφ]

theorem relabel_MR (h : Matches q (pad8 x)) (hi : Function.Injective r)
    (hu : U * Uᵀ = 1) (hd : physicalK q (pad8 x) * U = U * diagonal r)
    (hbase : BaseOrbit r x q) (π : Equiv.Perm (Site n)) :
    let A := B q (Generator.T q) (q.parameters (x 3) (x 4) (x 5) (x 6) (x 7))
    ∃ F : Subfield ℝ, ∃ s : Site n → F, (∀ i, (s i : ℝ) = r i) ∧
      ∃ φ : F ≃ₐ[ℚ] F, (∀ i, φ (s i) = s (π i)) ∧ ∀ o i j,
        Carries φ (M A U o i j) (M A U (π o) (π i) (π j)) ∧
        Carries φ (R A U o i j) (R A U (π o) (π i) (π j)) := by
  obtain ⟨F,s,hs,φ,hφ,hx',hf,hg⟩ := hbase π
  refine ⟨F,s,hs,φ,hφ,?_⟩
  have he := fixed_input (σ := φ) h 1
    (fun k => by simpa only [one_mul,ite_self] using Carries.fixed (hx' k))
    (fun k => Carries.fixed (hf k)) (fun k => Carries.fixed (hg k))
  have hk (i) : Carries φ (1*r i) (1*r (π i)) :=
    ⟨s i,by rw [hs,one_mul],by rw [hφ,hs,one_mul]⟩
  intro o i j
  simpa only [one_mul] using scaled_MR hi hu hd one_ne_zero he π hk o i j

theorem diagonalOrbit (h : Matches q (pad8 x)) (hx : AlgebraicIndependent ℚ x)
    (hr : RootList n x r) (hi : Function.Injective r)
    (hu : U * Uᵀ = 1) (hd : physicalK q (pad8 x) * U = U * diagonal r)
    (o : Site n) : DiagonalOrbit r o
      (fun i => M (B q (Generator.T q) (q.parameters (x 3) (x 4) (x 5) (x 6) (x 7))) U o i i) := by
  intro π hπ
  obtain ⟨F,s,hs,φ,hφ,hMR⟩ := relabel_MR h hi hu hd (baseOrbit_of_labeled h hx hr hi) π
  choose a ha hσ using fun i => (hMR o i i).1
  refine ⟨F,s,a,hs,ha,φ,hφ,fun i => ?_⟩
  exact Subtype.ext (by rw [hσ,hπ,ha])

end SynchronousBinary.Tsirelson.Word.Rotation
