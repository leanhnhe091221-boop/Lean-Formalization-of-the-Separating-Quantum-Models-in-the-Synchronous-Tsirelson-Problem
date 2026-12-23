import SynchronousBinary.Six.Analysis.SixCompanionModulus
import SynchronousBinary.Six.Analysis.SixCornerInverses

/-! The limiting rectangular edge. Its approximation is quadratic in the small
bias t, uniformly when the level is bounded below by the *fixed* d. The fixed
matching may itself have bias d and zero singular values at either endpoint. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Six.Front
open scoped ComplexOrder CStarAlgebra Ring
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma scalar_edge (δ d s : ℝ) (d0 : 0<d) (δ0 : 0≤δ) (hd : δ≤d) (lo : d≤s) (hi : s≤1) :
    0 ≤ (1-s^2)*(1-(δ/s)^2) ∧
    |Real.sqrt ((1-s^2)*(1-(δ/s)^2)) - Real.sqrt (1-s^2)| ≤ (δ/d)^2 := by
  have s0 := d0.trans_le lo
  have a0 : 0 ≤ 1-s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (by linarith : 0≤1+s)]
  have q0 : 0 ≤ δ/s := div_nonneg δ0 s0.le
  have q1 : δ/s ≤ 1 := (div_le_one s0).mpr (hd.trans lo)
  have b0 : 0 ≤ 1-(δ/s)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr q1) (by linarith : 0≤1+δ/s)]
  have x1 : Real.sqrt (1-s^2) ≤ 1 := (Real.sqrt_le_one.mpr (by linarith [sq_nonneg s]))
  have y1 : Real.sqrt (1-(δ/s)^2) ≤ 1 := (Real.sqrt_le_one.mpr (by linarith [sq_nonneg (δ/s)]))
  have rem : 1-Real.sqrt (1-(δ/s)^2) ≤ (δ/s)^2 := by
    nlinarith only [Real.sq_sqrt b0,mul_nonneg (Real.sqrt_nonneg (1-(δ/s)^2)) (sub_nonneg.mpr y1)]
  refine ⟨mul_nonneg a0 b0,?_⟩
  rw [Real.sqrt_mul a0,show Real.sqrt (1-s^2)*Real.sqrt (1-(δ/s)^2)-Real.sqrt (1-s^2) =
    - (Real.sqrt (1-s^2)*(1-Real.sqrt (1-(δ/s)^2))) by ring,abs_neg,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr y1))]
  exact ((mul_le_mul x1 rem (sub_nonneg.mpr y1) zero_le_one).trans_eq (one_mul _)).trans
    (pow_le_pow_left₀ q0 (div_le_div_of_nonneg_left δ0 d0 lo) 2)

/-- Algebraic and norm parts of the scalar calculation, via CFC in the filled
corner. -/
theorem edge_readout (x : A) (sx : IsSelfAdjoint x) (d δ : ℝ) (d0 : 0<d) (δ0 : 0≤δ) (hd : δ≤d)
    (lo : d • (1:A) ≤ x) (hi : x≤1) :
    0 ≤ edge δ x ∧ (edge δ x)^2=(1-x^2)*(1-δ^2 • x⁻¹ʳ^2) ∧
      ‖edge δ x-CFC.sqrt (1-x^2)‖ ≤ (δ/d)^2 := by
  let f (s : ℝ) := Real.sqrt ((1-s^2)*(1-(δ/s)^2))
  have lb (s) (hs : s∈spectrum ℝ x) : d≤s := (algebraMap_le_iff_le_spectrum sx).mp (by simpa only [Algebra.algebraMap_eq_smul_one] using lo) s hs
  have ub (s) (hs : s∈spectrum ℝ x) : s≤1 := (le_algebraMap_iff_spectrum_le sx).mp (by simpa only [map_one] using hi) s hs
  have nz : ∀ s ∈ spectrum ℝ x,s≠0 := fun s hs => (d0.trans_le (lb s hs)).ne'
  have cf : ContinuousOn f (spectrum ℝ x) := by unfold f; fun_prop (disch := exact nz _ ‹_›)
  have cd : ContinuousOn (fun s => δ/s) (spectrum ℝ x) := continuousOn_const.div continuousOn_id nz
  have hu : IsUnit x := by rw [←spectrum.zero_notMem_iff ℝ]; intro h; exact (nz 0 h) rfl
  have xu : cfc (fun s : ℝ => δ/s) x=δ • x⁻¹ʳ := by simp only [div_eq_mul_inv]; rw [cfc_const_mul δ (fun s : ℝ => s⁻¹) x (continuousOn_id.inv₀ nz), cfc_ringInverse_id _ hu sx]
  let Δ (s : ℝ) := 1-s^2
  have pos : 0 ≤ cfc Δ x := cfc_nonneg (fun s hs => by
    have h := ub s hs; have p := d0.trans_le (lb s hs); dsimp [Δ]; nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0≤1+s)])
  have eval : cfc Δ x=1-x^2 := by change cfc (fun s : ℝ => 1-s^2) x = _; rw [cfc_sub (fun _:ℝ=>1) (fun s : ℝ => s^2) x,cfc_const_one ℝ x sx,cfc_pow_id x 2 sx]
  have sqrtE : cfc (fun s => Real.sqrt (Δ s)) x=CFC.sqrt (1-x^2) := by
    rw [←eval,CFC.sqrt_eq_real_sqrt _ pos,cfcₙ_eq_cfc,cfc_comp' Real.sqrt Δ x (by fun_prop) (by unfold Δ; fun_prop) sx]
  change 0 ≤ cfc f x ∧ (cfc f x)^2=_ ∧ ‖cfc f x-_‖ ≤ _
  refine ⟨cfc_nonneg (fun _ _ => Real.sqrt_nonneg _),?_,?_⟩
  · rw [← cfc_pow f 2 x cf sx]
    have eq : cfc (fun s => f s^2) x = cfc (fun s => Δ s * (1-(δ/s)^2)) x := cfc_congr
      (fun s hs => Real.sq_sqrt (scalar_edge δ d s d0 δ0 hd (lb s hs) (ub s hs)).1)
    rw [eq,cfc_mul Δ (fun s : ℝ => 1-(δ/s)^2) x (by unfold Δ; fun_prop) (by fun_prop (disch := exact nz _ ‹_›)),
      cfc_sub (fun _ : ℝ => 1) (fun s => (δ/s)^2) x continuousOn_const (cd.pow 2),cfc_const_one ℝ x sx,cfc_pow _ 2 x cd sx,xu,smul_pow,eval]
  · rw [←sqrtE,←cfc_sub f (fun s => Real.sqrt (Δ s)) x cf (by unfold Δ; fun_prop)]
    exact norm_cfc_le (sq_nonneg _) (fun s hs => (scalar_edge δ d s d0 δ0 hd (lb s hs) (ub s hs)).2)

/-- The modulus of the actual companion block is the value of the edge function
on `X+(1-E)`. Filling by one contributes no edge off of E. -/
theorem corner_edge (E X W : A) (he : IsStarProjection E) (sx : IsSelfAdjoint X) (ex : E*X=X)
    (d δ : ℝ) (d0 : 0<d) (d1 : d≤1) (δ0 : 0≤δ) (hd : δ≤d) (lo : d • E≤X) (hi : X≤E)
    (gram : star W*W=(E-X^2)*(E-δ^2 • (cornerInverse E X)^2)) :
    CFC.abs W=edge δ (X+(1-E)) ∧ ‖CFC.abs W-CFC.sqrt (E-X^2)‖ ≤ (δ/d)^2 := by
  let F := 1-E; let L := X+F; let g := L⁻¹ʳ
  have xf : X*F=0 := by rw [mul_sub,mul_one,show X*E=X by simpa only [star_mul,he.isSelfAdjoint.star_eq,sx.star_eq] using congrArg star ex,sub_self]
  have fx : F*X=0 := by rw [sub_mul,one_mul,ex,sub_self]
  have f2 : F*F=F := he.one_sub.isIdempotentElem.eq
  have sl : IsSelfAdjoint L := sx.add he.one_sub.isSelfAdjoint
  have low : d • 1 ≤ L := by
    calc d • (1:A) = d • E+d • F := by rw [←smul_add]; dsimp [F]; rw [add_sub_cancel]
         _ ≤ _ := add_le_add lo (by simpa only [one_smul] using smul_le_smul_of_nonneg_right d1 he.one_sub.nonneg)
  have high : L ≤ 1 := by simpa only [L,F,add_sub_cancel] using add_le_add hi (le_refl F)
  have l2 : (1:A)-L^2=E-X^2 := by simp only [L,sq,add_mul,mul_add,xf,fx,f2,zero_add,add_zero]; dsimp only [F]; abel
  have xe : X*E=X := by simpa only [star_mul,he.isSelfAdjoint.star_eq,sx.star_eq] using congrArg star ex
  have ce : Commute E L := by change E*(X+F)=(X+F)*E; rw [mul_add,add_mul,ex,xe,he.mul_one_sub_self,he.one_sub_mul_self]
  have hu : IsUnit L := CStarAlgebra.isUnit_of_le _ low (by
    have u := (isUnit_iff_ne_zero.mpr d0.ne').map (algebraMap ℝ A)
    rw [←Algebra.algebraMap_eq_smul_one]; exact u.isStrictlyPositive (by rw [Algebra.algebraMap_eq_smul_one]; exact smul_nonneg d0.le zero_le_one))
  have eg := commute_inv_of_commute hu ce
  have aE : (E-X^2)*E=E-X^2 := by rw [sub_mul,he.isIdempotentElem.eq,sq,mul_assoc,xe]
  have g2 : (cornerInverse E X)^2=E*g^2 := by
    change (g*E)^2=E*g^2
    rw [sq,sq,mul_assoc g E,←mul_assoc E g,eg.eq,mul_assoc g E,he.isIdempotentElem.eq,←mul_assoc]; exact (eg.mul_right eg).symm.eq
  obtain ⟨pos,eq,bd⟩ := edge_readout L sl d δ d0 δ0 hd low high
  have sqW : star W*W=(edge δ L)^2 := by
    rw [gram,eq,l2,g2,mul_sub,aE,mul_smul_comm,←mul_assoc,aE,mul_sub,mul_one,mul_smul_comm]
  have ab : CFC.abs W=edge δ L := by change CFC.sqrt (star W*W)=_; rw [sqW,sq,CFC.sqrt_mul_self _ pos]
  exact ⟨ab,by rwa [ab,←l2]⟩

end SynchronousBinary.Six.Front
