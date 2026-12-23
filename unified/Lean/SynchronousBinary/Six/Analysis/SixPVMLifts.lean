import SynchronousBinary.Six.Analysis.SixMatrixScoreMap
import SynchronousBinary.Matrix.Projections.MatrixCornerPOVMApproximation

/-! Exact lifts of an arbitrary finite PVM under a *fixed* lift of its corner.
Thus two PVMs can be lifted independently in the same matrix corners, keeping
all cross-words in their original order. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Six.CornerMatrices
open MatrixAnalysis Front Flow Filter Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder CStarAlgebra Topology Classical
variable (dims : ℕ → ℕ) (hd : ∀ n,0<dims n) (U : Ultrafilter ℕ)
abbrev ambient := MatrixFiniteOperatorAlgebra dims hd U
def image : BoundedMatrixSequence dims →⋆ₐ[ℂ] ambient dims hd U := (matrixFiniteEmbedding dims hd U).comp (matrixQuotientStarAlgHom dims (U : Filter ℕ))

/-- Hereditary form of projection lifting: the half spectral cut vanishes on
the complement of the chosen representative of the corner. -/
lemma subprojection (free : (U : Filter ℕ)≤atTop) (P : BoundedMatrixSequence dims) (proj : ∀ n,IsStarProjection (P.val n))
    (b : ambient dims hd U) (bp : IsStarProjection b) (fix : image dims hd U P*b=b) :
    ∃ Q : BoundedMatrixSequence dims,(∀ n,IsStarProjection (Q.val n)) ∧ (∀ n,P.val n*Q.val n=Q.val n) ∧ image dims hd U Q=b := by
  let h := image dims hd U; let e := h P
  have pe : IsStarProjection e := (boundedProjectionSequence_isProjection dims P.val proj).map h
  have right : b*e=b := by simpa only [star_mul,bp.isSelfAdjoint.star_eq,pe.isSelfAdjoint.star_eq] using congrArg star (show e*b=b from fix)
  let f := matrixFiniteEquiv dims hd U free
  obtain ⟨L,hL,eq⟩ := matrixQuotient_projection_lift dims (U : Filter ℕ) (f.symm b) (bp.map f.symm.toStarAlgHom)
  have eL : h L=b := by change f (matrixQuotientMk dims _ L)=b; rw [eq,f.apply_symm_apply]
  let X := P*L*P
  have repr : h X=b := by change h (P*L*P)=b; rw [map_mul,map_mul,eL,fix,right]
  have pos (n) : 0≤X.val n := by change 0≤P.val n*L.val n*P.val n; simpa only [(proj n).isSelfAdjoint.star_eq] using star_left_conjugate_nonneg (hL n).nonneg (P.val n)
  have defect : matrixQuotientMk dims (U : Filter ℕ) (X*X-X)=0 := by
    apply matrixFiniteEmbedding_injective dims hd U; change h (X*X-X)=matrixFiniteEmbedding dims hd U 0; rw [map_sub,map_mul,repr,bp.isIdempotentElem.eq,sub_self,map_zero]
  let Q := boundedProjectionSequence dims (fun n=>matrixHalfProjection (X.val n)) (fun n=>matrixHalfProjection_isStarProjection _)
  have null := ((matrixQuotientMk_eq_zero_iff dims (U : Filter ℕ) _).mp defect).const_mul 2; rw [mul_zero] at null
  have dist : Tendsto (fun n=>hsNorm (Q.val n-X.val n)) (U : Filter ℕ) (𝓝 0) := squeeze_zero (fun n=>hsNorm_nonneg _) (fun n=>positive_matrix_projection_rounding (dims n) (pos n)) null
  have equal := (matrixQuotientMk_eq_iff dims (U : Filter ℕ) Q X).mpr dist
  refine ⟨Q,fun n=>matrixHalfProjection_isStarProjection _,?_,(congrArg (matrixFiniteEmbedding dims hd U) equal).trans repr⟩
  intro n; let _ : NeZero (dims n) := ⟨(hd n).ne'⟩
  have hz : X.val n*(1-P.val n)=0 := by change (P.val n*L.val n*P.val n)*(1-P.val n)=0; rw [mul_assoc _ (P.val n), (proj n).mul_one_sub_self,mul_zero]
  have eig := cfc_column (X.val n) (1-P.val n) (pos n).isSelfAdjoint 0 (hz.trans (zero_smul ..).symm) (spectralStep (1/2)) ((X.val n).finite_real_spectrum.continuousOn _)
  have zero : spectralStep (1/2) 0=0 := by norm_num [spectralStep]
  change Q.val n*(1-P.val n)=_ at eig
  rw [zero,zero_smul,mul_sub,mul_one,sub_eq_zero] at eig
  have self : star (Q.val n)=Q.val n := (matrixHalfProjection_isStarProjection (X.val n)).isSelfAdjoint.star_eq
  simpa only [star_mul,(proj n).isSelfAdjoint.star_eq,self] using congrArg star eig.symm

/-- Lift both partitions with one corner lift. The representatives are PVMs
at *every* n, not just in the ultralimit. -/
lemma lift_family {I : Type} [Fintype I] [Nonempty I] (free : (U : Filter ℕ)≤atTop) {e : ambient dims hd U} (F : CornerPVM e I)
    (P : BoundedMatrixSequence dims) (proj : ∀ n,IsStarProjection (P.val n)) (pu : image dims hd U P=e) :
    ∃ f : I → BoundedMatrixSequence dims,(∀ i n,IsStarProjection ((f i).val n)) ∧ (∀ i j,i≠j → ∀ n,(f i).val n*(f j).val n=0) ∧
      (∀ n,∑ i,(f i).val n=P.val n) ∧ ∀ i,image dims hd U (f i)=F.proj i := by
  let ρ := image dims hd U
  let Iden (s : Finset I) := ∑ i∈s,F.proj i
  have fixed (s : Finset I) (i : I) (hi : i∈s) : Iden s*F.proj i=F.proj i := by
    rw [show Iden s=_ from rfl,sum_mul,sum_eq_single i]
    · exact (F.projection i).isIdempotentElem.eq
    · intro j _ ne; exact F.orth ne
    · exact fun no=>(no hi).elim
  have build (s : Finset I) (non : s.Nonempty) (p : BoundedMatrixSequence dims) (pr : ∀ n,IsStarProjection (p.val n)) (src : ρ p=Iden s) :
      ∃ f : I → BoundedMatrixSequence dims,(∀ i∈s,∀ n,IsStarProjection ((f i).val n)) ∧ (∀ i∈s,∀ j∈s,i≠j → ∀ n,(f i).val n*(f j).val n=0) ∧
        (∀ n,∑ i∈s,(f i).val n=p.val n) ∧ ∀ i∈s,ρ (f i)=F.proj i := by
    induction s using Finset.induction_on generalizing p with
    | empty => simp at non
    | insert i s ne ih =>
      by_cases empty : s=∅
      · subst s; refine ⟨fun _=>p,fun _ _ =>pr,?_,?_,?_⟩ <;> simp_all [Iden]
      have fix : ρ p*F.proj i=F.proj i := src ▸ fixed _ _ (mem_insert_self i s)
      obtain ⟨q,pq,eq,repr⟩ := subprojection dims hd U free p pr _ (F.projection i) fix
      let r := p-q
      have rp (n) : IsStarProjection (r.val n) := (pq n).sub_of_mul_eq_right (pr n) (eq n)
      have rem : ρ r=Iden s := by rw [show r=p-q from rfl,map_sub,src,show ρ q=_ from repr,show Iden (insert i s)=F.proj i+Iden s from sum_insert ne]; abel
      obtain ⟨g,pg,og,sg,rg⟩ := ih (nonempty_iff_ne_empty.mpr empty) r rp rem
      let f (j : I) := if j=i then q else g j
      have pad (j) (mem : j∈s) (n : ℕ) : r.val n*(g j).val n=(g j).val n := by
        rw [←sg,sum_mul,sum_eq_single j]
        · exact (pg j mem n).isIdempotentElem.eq
        · intro t ht diff; exact og t ht j mem diff n
        · exact fun no=>(no mem).elim
      have pqi (n) : q.val n*p.val n=q.val n := by simpa only [star_mul,(pr n).isSelfAdjoint.star_eq,(pq n).isSelfAdjoint.star_eq] using congrArg star (eq n)
      have qr (n) : q.val n*r.val n=0 := by change _*(p.val n-q.val n)=0; rw [mul_sub,pqi,(pq n).isIdempotentElem.eq,sub_self]
      have left (j) (mem : j∈s) (n) : q.val n*(g j).val n=0 := by calc _ = q.val n*(r.val n*(g j).val n) := by rw [pad j mem n]
                                                                        _ = _ := by rw [←mul_assoc,qr,zero_mul]
      have right (j) (mem : j∈s) (n) : (g j).val n*q.val n=0 := by simpa only [star_mul,(pq n).isSelfAdjoint.star_eq,(pg j mem n).isSelfAdjoint.star_eq,star_zero] using congrArg star (left j mem n)
      refine ⟨f,?_,?_,?_,?_⟩
      · intro j hj; rcases mem_insert.mp hj with rfl|mem; · simpa only [f,if_pos rfl] using pq
        have diff : j≠i := by rintro rfl; exact ne mem
        simpa only [f,if_neg diff] using pg j mem
      · intro j hj t ht diff n; rcases mem_insert.mp hj with rfl|mj
        · have mt : t∈s := (mem_insert.mp ht).resolve_left diff.symm; simpa only [f,if_pos rfl,if_neg diff.symm] using left t mt n
        · rcases mem_insert.mp ht with rfl|mt
          · simpa only [f,if_pos rfl,if_neg diff] using right j mj n
          · have jn : j≠i := fun e=>ne (e ▸ mj); have tn : t≠i := fun e=>ne (e ▸ mt)
            simpa only [f,if_neg jn,if_neg tn] using og j mj t mt diff n
      · intro n; rw [sum_insert ne,show f i=q from if_pos rfl]; change q.val n+(∑ j∈s,(f j).val n)=_
        have e : (∑ j∈s,(f j).val n)=(∑ j∈s,(g j).val n) := sum_congr rfl (fun j hj=>by have h : j≠i := fun e=>ne (e ▸ hj); rw [show f j=g j from if_neg h])
        rw [e,sg]; change q.val n+(p.val n-q.val n)=_; abel
      · intro j hj; rcases mem_insert.mp hj with rfl|mem; · simpa only [f,if_pos rfl] using repr
        have diff : j≠i := by rintro rfl; exact ne mem
        simpa only [f,if_neg diff] using rg j mem
  obtain ⟨f,hp,ho,hs,hr⟩ := build univ univ_nonempty P proj (pu.trans F.total.symm)
  exact ⟨f,fun i=>hp i (mem_univ _),fun i j=>ho i (mem_univ _) j (mem_univ _),hs,fun i=>hr i (mem_univ _)⟩
end SynchronousBinary.Six.CornerMatrices
