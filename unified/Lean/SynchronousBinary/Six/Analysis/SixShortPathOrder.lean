import SynchronousBinary.Six.Analysis.SixWeightedComparison

/-! Quadratic-form bound for a seven-site path with arbitrary operator
contractions as its edges. A sum-of-squares proof over the coefficient
C*-algebra uses the positive first sine eigenvector of the scalar path. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
noncomputable section
namespace SynchronousBinary.Six.Path.ShortPath
open Finset Matrix Real BlockTrace
open scoped Real CStarAlgebra ComplexOrder MatrixOrder Matrix Classical
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {m : ℕ}

private def atom {m : ℕ} (i j : Fin m) (b : A) : Block (Fin m) A := block (Matrix.single i j b)
private lemma atom_mul (i j k l : Fin m) (b d : A) : atom i j b*atom k l d=if j=k then atom i l (b*d) else 0 := by
  by_cases h : j=k
  · subst k; rw [if_pos rfl]; change block (Matrix.single i j b*Matrix.single j l d)=_; rw [Matrix.single_mul_single_same]; rfl
  · rw [if_neg h]; change block (Matrix.single i j b*Matrix.single k l d)=block 0; rw [Matrix.single_mul_single_of_ne _ _ _ _ h _]
private lemma star_atom (i j : Fin m) (b : A) : star (atom i j b)=atom j i (star b) := by change block ((Matrix.single i j b)ᴴ)=_; rw [Matrix.conjTranspose_single]; rfl
private lemma atom_add (i j : Fin m) (a b : A) : atom i j (a+b)=atom i j a+atom i j b := by apply CStarMatrix.ext; intro h k; change (Matrix.single i j (a+b)) h k=(Matrix.single i j a) h k+(Matrix.single i j b) h k; simp only [Matrix.single_apply]; split_ifs <;> simp
private lemma atom_pos (i : Fin m) (a : A) (pos : 0≤a) : 0≤atom i i a := by
  have f := CFC.sqrt a; have e : star (atom i i (CFC.sqrt a))*atom i i (CFC.sqrt a)=atom i i a := by rw [star_atom,atom_mul,if_pos rfl,(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ pos]
  exact e ▸ star_mul_self_nonneg _
private lemma atom_mono (i : Fin m) : Monotone (atom i i : A→Block (Fin m) A) := by
  intro a b le; obtain ⟨d,p,eq⟩ := exists_nonneg_add_of_le le; rw [←eq,atom_add]; exact le_add_of_nonneg_right (atom_pos i d p)

/-- Operator-valued Young inequality for the two entries of a single
edge. Only the edge norm, not its commutation with its neighbours, matters. -/
lemma edge_order (i j : Fin m) (b : A) (n : ‖b‖≤1) (r : ℝ) (r0 : 0<r) :
    atom i j b+star (atom i j b)≤r • atom i i (1:A)+r⁻¹ • atom j j (1:A) := by
  let P := atom i i (1:A); let B := atom i j b; let S := Real.sqrt r; have sp : 0<S := Real.sqrt_pos.mpr r0
  have bb : star B*B≤atom j j 1 := by rw [star_atom,atom_mul,if_pos rfl]; apply atom_mono; apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg b)).mp; rw [CStarRing.norm_star_mul_self]; exact (mul_le_of_le_one_right (norm_nonneg _) n).trans n
  have pp : P*P=P := by rw [show P*P=_ from atom_mul i i i i 1 1,if_pos rfl,one_mul]
  have pb : P*B=B := by rw [show P*B=_ from atom_mul i i i j 1 b,if_pos rfl,one_mul]
  have pstar : star P=P := by rw [show star P=_ from star_atom i i (1:A),star_one]
  have bp' : star B*P=star B := by simpa only [star_mul,pstar] using congrArg star pb
  have id : star (S • P-S⁻¹ • B)*(S • P-S⁻¹ • B)=r • P-(B+star B)+r⁻¹ • (star B*B) := by
    rw [star_sub,star_smul,star_smul,star_trivial S,star_trivial S⁻¹,pstar,sub_mul,mul_sub,mul_sub]; simp only [smul_mul_assoc,mul_smul_comm,smul_smul,pp,pb,bp',mul_inv_cancel₀ sp.ne',inv_mul_cancel₀ sp.ne',one_smul,show S*S=r from (sq S).symm.trans (Real.sq_sqrt r0.le),show S⁻¹*S⁻¹=r⁻¹ from (_root_.mul_inv_rev S S).symm.trans (congrArg Inv.inv ((sq S).symm.trans (Real.sq_sqrt r0.le)))]; abel
  have le := star_mul_self_nonneg (S • P-S⁻¹ • B); rw [id] at le
  have base : B+star B≤r • P+r⁻¹ • (star B*B) := by rw [←sub_nonneg]; convert le using 1; abel
  exact base.trans (add_le_add_right (smul_le_smul_of_nonneg_left bb (inv_nonneg.mpr r0.le)) _)

private def w {m : ℕ} (i : ℕ) := sin ((i+1:ℝ)*π/(m+1))
private lemma wpos (i : Fin m) : 0<w (m:=m) i.val := by
  apply Real.sin_pos_of_pos_of_lt_pi; · positivity
  · rw [div_lt_iff₀ (by positivity)]
    have lt : (i.val:ℝ)+1<m+1 := by exact_mod_cast Nat.add_lt_add_right i.isLt 1
    linarith only [mul_lt_mul_of_pos_right lt Real.pi_pos]
private lemma sine_step {m : ℕ} (i : ℕ) : sin (i*π/(m+1))+sin ((i+2)*π/(m+1))=2*cos (π/(m+1))*w (m:=m) i := by
  rw [Real.sin_add_sin,show ((i:ℝ)*π/(m+1)+(i+2)*π/(m+1))/2=(i+1)*π/(m+1) by ring,show ((i:ℝ)*π/(m+1)-(i+2)*π/(m+1))/2= -(π/(m+1)) by ring,Real.cos_neg]; dsimp only [w]; ring

private def α (i : Fin m) := sin ((i.val:ℝ)*π/(m+1))/w (m:=m) i.val
private def β (i : Fin m) := sin (((i.val:ℝ)+2)*π/(m+1))/w (m:=m) i.val
private lemma coeffs (i : Fin m) : α i+β i=2*cos (π/(m+1)) := by rw [α,β,←add_div,sine_step,mul_div_cancel_right₀ _ (wpos i).ne']
private lemma shares {i j : Fin m} (ij : i.val+1=j.val) : 0<β i ∧ (β i)⁻¹=α j := by
  have eq : (i.val:ℝ)+1=j.val := by exact_mod_cast ij
  have a : β i=w (m:=m) j.val/w (m:=m) i.val := by dsimp only [β,w]; rw [←eq]; ring_nf
  have b : α j=w (m:=m) i.val/w (m:=m) j.val := by dsimp only [α,w]; rw [←eq]
  rw [a,b,inv_div]; exact ⟨div_pos (wpos j) (wpos i),rfl⟩
private lemma initial {i : Fin m} (z : i.val=0) : α i=0 := by simp [α,z]
private lemma at_last {i : Fin m} (z : i.val+1=m) : β i=0 := by
  have eq : (i.val:ℝ)+1=m := by exact_mod_cast z
  have id : ((i.val:ℝ)+2)*π/(m+1)=π := by rw [show (i.val:ℝ)+2=m+1 by linarith]; field_simp
  simp only [β,id,Real.sin_pi,zero_div]
private lemma sum_atoms (k : ℝ) : (∑ i : Fin m,k • atom i i (1:A))=k • (1:Block (Fin m) A) := by
  rw [←smul_sum]; apply congrArg (k • ·); apply CStarMatrix.ext; intro i j
  change (∑ t : Fin m,Matrix.single t t (1:A)) i j=(1:Matrix (Fin m) (Fin m) A) i j
  simp only [Matrix.sum_apply,Matrix.single_apply,Matrix.one_apply]; by_cases e : i=j
  · subst j; simp
  · rw [if_neg e]; apply sum_eq_zero; intro t _; rw [if_neg (by rintro ⟨r,s⟩; exact e (r.symm.trans s))]

/-- Sharp first-mode majorant, uniformly in *all* operator edge labels. -/
theorem adjacency_order (b : Fin m→A) (ctr : ∀ i,‖b i‖≤1) :
    block (upper b+star (upper b)) ≤ (2*cos (π/(m+1))) • (1:Block (Fin m) A) := by
  let edge (i j : Fin m) : Block (Fin m) A := if i.val+1=j.val then atom i j (b j) else 0
  have entries : ∑ i,∑ j,edge i j=block (upper b) := by
    apply CStarMatrix.ext; intro x y; change (∑ i,∑ j,if i.val+1=j.val then Matrix.single i j (b j) else (0:Matrix (Fin m) (Fin m) A)) x y=_
    simp only [Matrix.sum_apply]; rw [sum_eq_single x]
    · rw [sum_eq_single y]
      · change (if x.val+1=y.val then Matrix.single x y (b y) else 0) x y=if x.val+1=y.val then b y else 0; split_ifs <;> simp
      · intro j _ ne; split_ifs <;> simp [ne]
      · simp
    · intro i _ ne; apply sum_eq_zero; intro j _; split_ifs <;> simp [ne]
    · simp
  let L (i j : Fin m) : Block (Fin m) A := if i.val+1=j.val then β i • atom i i (1:A) else 0
  let R (i j : Fin m) : Block (Fin m) A := if i.val+1=j.val then α j • atom j j (1:A) else 0
  have bound (i j) : edge i j+star (edge i j)≤L i j+R i j := by
    by_cases h : i.val+1=j.val
    · simpa only [edge,L,R,if_pos h,(shares h).2] using edge_order i j (b j) (ctr j) (β i) (shares h).1
    · simp [edge,L,R,h]
  have l (i) : ∑ j,L i j=β i • atom i i 1 := by
    by_cases cap : i.val+1<m
    · let j : Fin m := ⟨i.val+1,cap⟩; rw [sum_eq_single j]
      · simp [L,j]
      · intro t _ ne; simp [L,show i.val+1≠t.val from fun e=>ne (Fin.ext e.symm)]
      · simp
    · have z : i.val+1=m := by omega
      rw [at_last z,zero_smul]; apply sum_eq_zero; intro j _; simp only [L,if_neg (by omega : i.val+1≠j.val)]
  have r (j) : ∑ i,R i j=α j • atom j j 1 := by
    by_cases z : j.val=0
    · rw [initial z,zero_smul]; apply sum_eq_zero; intro i _; simp only [R,if_neg (by omega : i.val+1≠j.val)]
    · let i : Fin m := ⟨j.val-1,by omega⟩; have e : i.val+1=j.val := by dsimp [i]; omega
      rw [sum_eq_single i]
      · simp [R,e]
      · intro k _ ne; simp only [R,if_neg (fun v : k.val+1=j.val=>ne (Fin.ext (by omega)))]
      · simp
  have sum := sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>bound i j))
  have RHS : (∑ i,∑ j,(L i j+R i j))= (2*cos (π/(m+1))) • (1:Block (Fin m) A) := by
    simp only [sum_add_distrib,l]; rw [sum_comm (f:=R)]; simp only [r,←sum_add_distrib]; simp_rw [←add_smul,add_comm (β _) (α _),coeffs]; exact sum_atoms _
  have LHS : (∑ i,∑ j,(edge i j+star (edge i j)))=block (upper b+star (upper b)) := by
    simp only [sum_add_distrib,←star_sum,entries]; rfl
  rw [RHS,LHS] at sum; exact sum

end SynchronousBinary.Six.Path.ShortPath
