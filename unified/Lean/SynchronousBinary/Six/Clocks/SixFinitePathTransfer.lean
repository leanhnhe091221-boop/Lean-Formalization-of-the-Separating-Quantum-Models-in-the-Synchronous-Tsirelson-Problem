import SynchronousBinary.Six.Analysis.SixCompressPath

/-! Matrix approximation of both recovered PVMs for the whole path score.
Specialization of a single bounded block section commutes with taking its
positive part. Both families are then compressed using the very same frame. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1800000
noncomputable section
namespace SynchronousBinary.Six.CornerMatrices
open MatrixAnalysis Flow SynchronousBinary.Six.Path Finset Matrix Filter
open scoped CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology Classical
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {K : ℕ}

omit [Nonempty I] [Nonempty J] in
/-- Convergence of numerator and root mass for exact path scores, keeping
coordinatewise measurements together. -/
private theorem sections_limit {dims : ℕ → ℕ} [∀ n,NeZero (dims n)] (C : Chart I J K) (i₀ : I) (j₀ : J) (hd : ∀ n,0<dims n) (U : Ultrafilter ℕ)
    {e : MatrixFiniteOperatorAlgebra dims hd U} (F : CornerPVM e I) (E : CornerPVM e J)
    (p : BoundedMatrixSequence dims) (pp : ∀ n,IsStarProjection (p.val n)) (pe : image dims hd U p=e)
    (t : I → BoundedMatrixSequence dims) (ht : ∀ i n,IsStarProjection ((t i).val n)) (ot : ∀ i j,i≠j → ∀ n,(t i).val n*(t j).val n=0) (st : ∀ n,∑ i,(t i).val n=p.val n) (mt : ∀ i,image dims hd U (t i)=F.proj i)
    (w : J → BoundedMatrixSequence dims) (hw : ∀ i n,IsStarProjection ((w i).val n)) (ow : ∀ i j,i≠j → ∀ n,(w i).val n*(w j).val n=0) (sw : ∀ n,∑ i,(w i).val n=p.val n) (mw : ∀ i,image dims hd U (w i)=E.proj i) (d vu a b c : ℝ) :
    let Ft (n : ℕ) : CornerPVM (p.val n) I := ⟨fun i=>(t i).val n,fun i=>ht i n,fun {i j} ne=>ot i j ne n,st n⟩
    let Et (n : ℕ) : CornerPVM (p.val n) J := ⟨fun i=>(w i).val n,fun i=>hw i n,fun {i j} ne=>ow i j ne n,sw n⟩
    let τ := realPartTrace (matrixFinitePositiveTrace dims hd U).toLinearMap
    Tendsto (fun n=>arrayScore (mTrace (dims n)) (pathMatrix (C.sites (Ft n) (Et n) i₀ j₀) d vu a b c)) (U : Filter ℕ)
      (𝓝 (arrayScore τ (pathMatrix (C.sites F E i₀ j₀) d vu a b c))) := by
  let Ft (n : ℕ) : CornerPVM (p.val n) I := ⟨fun i=>(t i).val n,fun i=>ht i n,fun {i j} ne=>ot i j ne n,st n⟩
  let Et (n : ℕ) : CornerPVM (p.val n) J := ⟨fun i=>(w i).val n,fun i=>hw i n,fun {i j} ne=>ow i j ne n,sw n⟩
  let q := matrixOperatorProductEquiv dims hd; let z := q.symm p
  let L : CornerPVM z I := liftPVM dims hd t ht ot st; let R : CornerPVM z J := liftPVM dims hd w hw ow sw
  let X : Matrix (Fin K) (Fin K) (MatrixOperatorProduct dims hd) := pathMatrix (C.sites L R i₀ j₀) d vu a b c
  have pz : IsStarProjection z := (boundedProjectionSequence_isProjection dims p.val pp).map q.symm.toStarAlgHom
  have sa : IsSelfAdjoint X := path_selfAdjoint pz.isSelfAdjoint (C.sites L R i₀ j₀) d vu a b c
  have coord (n : ℕ) : matrixMap (evaluate dims hd n).toNonUnitalStarAlgHom X=pathMatrix (C.sites (Ft n) (Et n) i₀ j₀) d vu a b c :=
    C.natural (evaluate dims hd n).toNonUnitalStarAlgHom L R (Ft n) (Et n) rfl (fun _=>rfl) (fun _=>rfl) i₀ j₀ d vu a b c
  let ψ := (matrixProductToFinite dims hd U).toNonUnitalStarAlgHom
  have im (b : BoundedMatrixSequence dims) : ψ (q.symm b)=image dims hd U b := by change image dims hd U (q (q.symm b))=_; rw [q.apply_symm_apply]
  have target : matrixMap ψ X=pathMatrix (C.sites F E i₀ j₀) d vu a b c := C.natural ψ L R F E ((im p).trans pe) (fun i=>(im (t i)).trans (mt i)) (fun i=>(im (w i)).trans (mw i)) i₀ j₀ d vu a b c
  let τ := realPartTrace (matrixFinitePositiveTrace dims hd U).toLinearMap
  have H := array_limit dims hd U X sa
  change Tendsto (fun n=>arrayScore (mTrace (dims n)) (matrixMap (evaluate dims hd n).toNonUnitalStarAlgHom X)) (U : Filter ℕ) (𝓝 (arrayScore τ (matrixMap ψ X))) at H
  simp only [coord,target] at H; exact H

/-- Any strict lower threshold for the normalized root score is exceeded by
one pair of honest PVMs on a finite matrix algebra. -/
theorem approximate_chart (C : Chart I J K) (i₀ : I) (j₀ : J) (dims : ℕ → ℕ) (hd : ∀ n,0<dims n) (U : Ultrafilter ℕ) (free : (U : Filter ℕ)≤atTop) {e : ambient dims hd U}
    (ep : IsStarProjection e) (F : CornerPVM e I) (E : CornerPVM e J) (d vu a b c B : ℝ)
    (pos : 0<((matrixFinitePositiveTrace dims hd U) e).re)
    (above : B<positiveScore (N := matrixVonNeumannAlgebra dims hd U) (realPartTrace (matrixFinitePositiveTrace dims hd U).toLinearMap) (pathMatrix (A := ambient dims hd U) (e := e) (C.sites F E i₀ j₀) d vu a b c)/((matrixFinitePositiveTrace dims hd U) e).re) :
    ∃ r : ℕ,0<r ∧ ∃ (L : Resolution I (CMatrix r)) (R : Resolution J (CMatrix r)), B<arrayScore (mTrace r) (pathMatrix (C.sites (fullPVM L) (fullPVM R) i₀ j₀) d vu a b c) := by
  let _ : ∀ n,NeZero (dims n) := fun n=>⟨(hd n).ne'⟩
  let f := matrixFiniteEquiv dims hd U free; let ρ := image dims hd U
  obtain ⟨p,hp,eq⟩ := matrixQuotient_projection_lift dims (U : Filter ℕ) (f.symm e) (ep.map f.symm.toStarAlgHom)
  have pe : ρ p=e := by change f (matrixQuotientMk dims _ p)=e; rw [eq,f.apply_symm_apply]
  obtain ⟨t,ht,ot,st,mt⟩ := lift_family dims hd U free F p hp pe
  obtain ⟨w,hw,ow,sw,mw⟩ := lift_family dims hd U free E p hp pe
  let Ft (n : ℕ) : CornerPVM (p.val n) I := ⟨fun i=>(t i).val n,fun i=>ht i n,fun {i j} ne=>ot i j ne n,st n⟩
  let Et (n : ℕ) : CornerPVM (p.val n) J := ⟨fun i=>(w i).val n,fun i=>hw i n,fun {i j} ne=>ow i j ne n,sw n⟩
  let τ := realPartTrace (matrixFinitePositiveTrace dims hd U).toLinearMap
  have limit := sections_limit C i₀ j₀ hd U F E p hp pe t ht ot st mt w hw ow sw mw d vu a b c
  change Tendsto (fun n=>arrayScore (mTrace (dims n)) (pathMatrix (C.sites (Ft n) (Et n) i₀ j₀) d vu a b c)) (U : Filter ℕ) (𝓝 (arrayScore τ (pathMatrix (C.sites F E i₀ j₀) d vu a b c))) at limit
  have mass : Tendsto (fun n=>mTrace (dims n) (p.val n)) (U : Filter ℕ) (𝓝 (τ e)) := by
    have lt := Complex.continuous_re.continuousAt.tendsto.comp (matrixFinite_representative_trace_tendsto dims hd U p)
    simp only [mTrace_norm]; change Tendsto _ _ (𝓝 ((matrixFiniteTrace dims hd U) e).re); rw [←pe]; exact lt
  have ppos : 0<τ e := pos
  have high : B<arrayScore τ (pathMatrix (C.sites F E i₀ j₀) d vu a b c)/(τ e) := above.trans_eq (congrArg (·/(τ e)) (arrays_agree (M := matrixVonNeumannAlgebra dims hd U) τ (pathMatrix (C.sites F E i₀ j₀) d vu a b c) (path_selfAdjoint ep.isSelfAdjoint (C.sites F E i₀ j₀) d vu a b c)))
  have both := (limit.div mass ppos.ne').eventually (lt_mem_nhds high)
  obtain ⟨n,win,nz⟩ := (both.and (mass.eventually (lt_mem_nhds ppos))).exists
  have ne : p.val n≠0 := fun h=>by rw [h,map_zero] at nz; exact nz.false
  obtain ⟨r,hr,F',E',eq'⟩ := compress_score C i₀ j₀ (Ft n) (Et n) (hp n) (hd n) ne d vu a b c
  exact ⟨r,hr,F',E',(show B<arrayScore (mTrace (dims n)) (pathMatrix (C.sites (Ft n) (Et n) i₀ j₀) d vu a b c)/mTrace (dims n) (p.val n) from win).trans_eq eq'⟩
end SynchronousBinary.Six.CornerMatrices

namespace SynchronousBinary.Six.Word.Atlas
open Front Flow SynchronousBinary.Six.Path MatrixAnalysis Filter
open scoped CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical
variable {m N : ℕ} {W : AlgebraicWord m N} {S T : Finset ℕ} (A : Atlas W S T) (i₀ : S) (j₀ : T)
/-- Comparison with finite matrices using precisely the source labels,
reference branch, lower bias and scalar coefficients of this chart. -/
def FiniteComparison (N₀ : FiniteModel) (F : Resolution S (Coeff N₀)) (E : Resolution T (Coeff N₀)) (M d : ℝ) (a : ℕ) (ak : a≤A.K) (mp : 0<M) (bounds : A.Bounds i₀ j₀ M)
    (vu a' b c : ℝ) : Prop :=
  let C := A.chart i₀ j₀ a M ak mp bounds
  ∀ B : ℝ,B<positiveScore (realPartTrace N₀.trace.toLinearMap) (pathMatrix (C.sites (fullPVM F) (fullPVM E) i₀ j₀) d vu a' b c) →
    ∃ r : ℕ,0<r ∧ ∃ (L : Resolution S (CMatrix r)) (R : Resolution T (CMatrix r)), B<arrayScore (mTrace r) (pathMatrix (C.sites (fullPVM L) (fullPVM R) i₀ j₀) d vu a' b c)

lemma finite_of_corner {A₀ : FiniteModel} {F : Resolution S (Coeff A₀)} {E : Resolution T (Coeff A₀)} {M d : ℝ} {a : ℕ} {ak : a≤A.K} {mp : 0<M} {bounds : A.Bounds i₀ j₀ M} {vu a' b c : ℝ}
    (comp : A.CornerComparison i₀ j₀ A₀ F E M d a ak mp bounds vu a' b c) : A.FiniteComparison i₀ j₀ A₀ F E M d a ak mp bounds vu a' b c := by
  let _ : Nonempty S := ⟨i₀⟩; let _ : Nonempty T := ⟨j₀⟩
  obtain ⟨k,hk,U,top,e,ep,p,L,R,score⟩ := comp
  intro B h; exact CornerMatrices.approximate_chart _ i₀ j₀ k hk U top ep L R d vu a' b c B p (h.trans_le score)
end SynchronousBinary.Six.Word.Atlas
