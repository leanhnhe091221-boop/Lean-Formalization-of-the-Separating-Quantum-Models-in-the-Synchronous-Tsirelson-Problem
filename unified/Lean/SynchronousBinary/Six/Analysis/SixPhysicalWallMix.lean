import SynchronousBinary.Six.Analysis.SixFoldedFreeValues

/-! The two disjoint groups of deleted sites define two orthogonal
projections. The joint projection is their sum, with no joint measurement
or orthogonality assumption on the label spaces in the root. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.BlockTrace
open Finset Matrix Real Set MeasureTheory LogTrace WallRemoval ClockIntegral Dispersion
open scoped Real CStarAlgebra ComplexOrder Ring Classical
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
variable {X I J : Type} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J]

def locations (l : I→X) (r : J→X) : ∀ k,Sides I J k→X | false=>l | true=>r
def oneLocation (l : I→X) (_ : Unit) := l

private lemma zero_cross (F : Resolution I A) (E : Resolution J A) (l : I→X) (r : J→X) (d : ∀ i j,l i≠r j) :
    (columns (singleLabels F) (oneLocation l))ᴴ*columns (singleLabels E) (oneLocation r)=0 := by
  apply Matrix.ext; intro k b; cases k; cases b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,columns,star_sum,Finset.sum_mul,Finset.mul_sum,singleLabels,oneLocation]; rw [sum_comm]; conv_lhs => arg 2; intro j; rw [sum_comm]
  apply sum_eq_zero; intro j _; apply sum_eq_zero; intro i _; apply sum_eq_zero; intro x _
  dsimp [spike]; by_cases e : x=l i
  · rw [if_neg (fun u=>d i j (e.symm.trans u)),mul_zero]
  · rw [if_neg e,star_zero,zero_mul]

lemma joint_deletions (F : Resolution I A) (E : Resolution J A) (l : I→X) (r : J→X) (disj : ∀ i j,l i≠r j) :
    let p := block (delProj (singleLabels F) (oneLocation l)); let q := block (delProj (singleLabels E) (oneLocation r));
    block (delProj (twins F E) (locations l r))=p+q ∧ p*q=0 ∧ IsStarProjection p ∧ IsStarProjection q := by
  let L := columns (singleLabels F) (oneLocation l); let R := columns (singleLabels E) (oneLocation r); let V := columns (twins F E) (locations l r)
  have isoL := columns_iso (singleLabels F) (oneLocation l) (fun _ _ ne=>False.elim (ne (Subsingleton.elim _ _)))
  have isoR := columns_iso (singleLabels E) (oneLocation r) (fun _ _ ne=>False.elim (ne (Subsingleton.elim _ _)))
  refine ⟨?_,?_,rect_proj L isoL,rect_proj R isoR⟩
  · apply CStarMatrix.ext; intro x y; change (V*Vᴴ) x y=(L*Lᴴ) x y+(R*Rᴴ) x y
    simp only [Matrix.mul_apply,Fintype.sum_bool,Fintype.sum_unique,Matrix.conjTranspose_apply]; rw [add_comm]; rfl
  · change block ((L*Lᴴ)*(R*Rᴴ))=block 0; simp only [Matrix.mul_assoc]; rw [←Matrix.mul_assoc Lᴴ R,show Lᴴ*R=0 from zero_cross F E l r disj,Matrix.zero_mul,Matrix.mul_zero]

def mixedScore (τ : A →L[ℝ] ℝ) (F : Resolution I A) (E : Resolution J A) {m : ℕ} (l : I→Fin m) (r : J→Fin m) (θ : ℝ) :=
  let h := free A m θ; let μ := amp τ (Fin m)
  μ (remove (block (delProj (twins F E) (locations l r))) h)⁺-μ (remove (block (delProj (singleLabels F) (oneLocation l))) h)⁺-μ (remove (block (delProj (singleLabels E) (oneLocation r))) h)⁺+μ h⁺

/-- The actual constant-path trace interaction is an integral of the
three finite folded functions, with all scalar and trace factors fixed. -/
theorem score_integrals {m : ℕ} [NeZero m] (τ : A →L[ℝ] ℝ) (F : Resolution I A) (E : Resolution J A) (l : I→Fin m) (r : J→Fin m)
    (disj : ∀ i j,l i≠r j) (mono : Monotone τ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) (herm : ∀ a,τ (star a)=τ a) (one : τ 1=1) (θ : ℝ) :
    mixedScore τ F E l r θ=((∫ y in Ioi 0,finiteIntegrand τ (twins F E) (locations l r) θ y)-(∫ y in Ioi 0,finiteIntegrand τ (singleLabels F) (oneLocation l) θ y)-(∫ y in Ioi 0,finiteIntegrand τ (singleLabels E) (oneLocation r) θ y))/π := by
  let h := free A m θ; let μ := amp τ (Fin m); let p := block (delProj (singleLabels F) (oneLocation l)); let q := block (delProj (singleLabels E) (oneLocation r)); let b := block (delProj (twins F E) (locations l r))
  obtain ⟨eq,ort,P,Q⟩ := joint_deletions F E l r disj
  have sh : IsSelfAdjoint h := (free_sa m θ).map (scalarAmp A m)
  have diss : ∀ k t : Bool,k≠t → ∀ i j,locations l r k i≠locations l r t j := by intro k t; cases k <;> cases t <;> simp only [ne_eq,not_true_eq_false,locations]; all_goals first | exact fun _=>disj | exact fun _ i j=>(disj j i).symm | simp
  have sing (i j : Unit) (ne : i≠j) : False := ne (Subsingleton.elim ..)
  have cb := Eq.trans (congrArg (fun z=>μ (remove z h)) eq) (trace_remove μ (amp_cyclic τ cyc) (P.add Q ort) h)
  have cancel : μ (remove b h)-μ (remove p h)-μ (remove q h)+μ h=0 := by rw [cb,trace_remove μ (amp_cyclic τ cyc) P,trace_remove μ (amp_cyclic τ cyc) Q,add_mul,map_add]; ring
  change _=(_-_-_)/π; rw [show mixedScore τ F E l r θ=_ from mixed_determinants μ _ _ _ _ (remove_sa _ _ (eq ▸ P.add Q ort) sh) (remove_sa _ _ P sh) (remove_sa _ _ Q sh) sh cancel]
  have bI := finite_integrable τ (twins F E) _ diss mono cyc herm one θ
  have pI := finite_integrable τ (singleLabels F) (oneLocation l) (fun i j ne=> (sing i j ne).elim) mono cyc herm one θ
  have qI := finite_integrable τ (singleLabels E) (oneLocation r) (fun i j ne=> (sing i j ne).elim) mono cyc herm one θ
  let Bf := fun y=>finiteIntegrand τ (twins F E) (locations l r) θ y
  let Lf := fun y=>finiteIntegrand τ (singleLabels F) (oneLocation l) θ y
  let Rf := fun y=>finiteIntegrand τ (singleLabels E) (oneLocation r) θ y
  have int : (∫ y in Ioi 0,Bf y-Lf y-Rf y)=(∫ y in Ioi 0,Bf y)-(∫ y in Ioi 0,Lf y)-(∫ y in Ioi 0,Rf y) := by
    have first : (∫ y in Ioi 0,(Bf-Lf) y)=(∫ y in Ioi 0,Bf y)-(∫ y in Ioi 0,Lf y) := integral_sub bI pI
    have second : (∫ y in Ioi 0,Bf y-Lf y-Rf y)=(∫ y in Ioi 0,(Bf-Lf) y)-(∫ y in Ioi 0,Rf y) := integral_sub (bI.sub pI) qI
    exact second.trans (congrArg (·-(∫ y in Ioi 0,Rf y)) first)
  congr 1; rw [←int]; apply setIntegral_congr_fun measurableSet_Ioi; intro y hy; dsimp only [Bf,Lf,Rf]
  rw [(finite_integrand_spec τ (twins F E) _ diss mono cyc herm one θ hy).1,(finite_integrand_spec τ (singleLabels F) (oneLocation l) (fun i j ne=>(sing i j ne).elim) mono cyc herm one θ hy).1,(finite_integrand_spec τ (singleLabels E) (oneLocation r) (fun i j ne=>(sing i j ne).elim) mono cyc herm one θ hy).1]; change _=(_-_)-(_-_)-(_-_); ring

end SynchronousBinary.Six.Path.BlockTrace
