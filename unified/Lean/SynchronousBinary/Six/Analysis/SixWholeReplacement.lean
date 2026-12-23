import SynchronousBinary.Six.Clocks.SixWindowLevels

/-! All constants in the replacement error for the complete period are
independent of the selected source, matrix rank and PVMs. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Six.Word.AuxLayout.Realized
open Filter Finset Real Front SynchronousBinary.Six.Path BlockTrace Coefficient
open scoped Real Classical CStarAlgebra ComplexOrder MatrixOrder
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {l : I→ℕ} {r : J→ℕ} {m N : ℕ} {W : AlgebraicWord m N}
variable {C : Codes l r} {U : AuxLayout l r} {A : Atlas W C.S C.T} {i₀ : C.S} {j₀ : C.T} {B : FiniteModel} {F : Resolution C.S (Coeff B)} {E : Resolution C.T (Coeff B)} {δ : ℝ}
variable (R : Realized C U A i₀ j₀ B F E δ)

def which : Option (I⊕J)→R.plan.windows | none=>R.middle | some (.inl i)=>R.left i | some (.inr j)=>R.right j
lemma which_bijective (fit : U.Fits C m) : Function.Bijective R.which := by
  have big : 8*m≤m^120 := by have q := Nat.pow_le_pow_left A.hm 3; have p := Nat.pow_le_pow_right (by have h := A.hm; omega : 0<m) (by decide : 3≤119); rw [show m^120=m^119*m from pow_succ ..]; apply Nat.mul_le_mul_right; omega
  have ll (i j : I) (e : R.left i=R.left j) : i=j := by
    by_contra ne; have d := U.left_sep i j ne; have L := congrArg (fun w : R.plan.windows=>w.val.left) e; have T := congrArg (fun w : R.plan.windows=>w.val.right) e
    dsimp only [left,SpatialWindow.move] at L T; have v := (U.left i).proper; omega
  have rr (i j : J) (e : R.right i=R.right j) : i=j := by
    by_contra ne; have d := U.right_sep i j ne; have L := congrArg (fun w : R.plan.windows=>w.val.left) e; have T := congrArg (fun w : R.plan.windows=>w.val.right) e
    dsimp only [right,SpatialWindow.move] at L T; have v := (U.right i).proper; omega
  have L (i) : R.left i≠R.middle := by intro e; have p := congrArg (fun w : R.plan.windows=>w.val.left) e; dsimp only [left,middle,SpatialWindow.move,SpatialWindow.middle] at p; have h := fit.left i; have v := (U.left i).proper; omega
  have D (j) : R.right j≠R.middle := by intro e; have p := congrArg (fun w : R.plan.windows=>w.val.right) e; dsimp only [right,middle,SpatialWindow.move,SpatialWindow.middle] at p; have h := fit.right j; have v := (U.right j).proper; omega
  have LR (i j) : R.left i≠R.right j := by intro e; have p := congrArg (fun w : R.plan.windows=>w.val.left) e; dsimp only [left,right,SpatialWindow.move] at p; have v := fit.left i; have v' := (U.left i).proper; have h := fit.right j; omega
  constructor
  · rintro (_|i|j) (_|k|t) e <;> dsimp only [which] at e <;> first | rfl | exact False.elim (L _ e) | exact False.elim (D _ e) | exact False.elim (L _ e.symm) | exact False.elim (D _ e.symm) | exact False.elim (LR _ _ e) | exact False.elim (LR _ _ e.symm) | exact congrArg (fun x=>some (Sum.inl x)) (ll _ _ e) | exact congrArg (fun x=>some (Sum.inr x)) (rr _ _ e)
  · intro w; have mem := (congrArg (fun t : Finset SpatialWindow=>w.val∈t) R.windows).mp w.property; rcases U.cases_window mem with e|⟨i,e⟩|⟨j,e⟩; exact ⟨none,Subtype.ext e.symm⟩; exact ⟨some (.inl i),Subtype.ext e.symm⟩; exact ⟨some (.inr j),Subtype.ext e.symm⟩

lemma sum_windows (fit : U.Fits C m) (v : R.plan.windows→ℝ) : ∑ w,v w=v R.middle+(∑ i,v (R.left i))+(∑ j,v (R.right j)) := by
  let e := Equiv.ofBijective R.which (R.which_bijective fit); rw [←e.sum_comp v,Fintype.sum_option,Fintype.sum_sum_type]; change v R.middle+((∑ i,v (R.left i))+(∑ j,v (R.right j)))=_; ring

variable {D : Type} [CStarAlgebra D] [Nontrivial D] [PartialOrder D] [StarOrderedRing D] (L : Resolution C.S D) (D' : Resolution C.T D)

def constScore (τ : D →ₗ[ℝ] ℝ) (θ : ℝ) (w : R.plan.windows) :=
  arrayScore τ (constantPath (fun i=>A.actualSite i₀ j₀ L D' R.ak R.mp R.bounds (R.plan.site R.ak w i)) θ)

def auxSites (U : AuxLayout l r) : ℕ := (∑ i,((U.left i).right-(U.left i).left-1).toNat)+(∑ j,((U.right j).right-(U.right j).left-1).toNat)

/-- Trace error for the whole actual period, with both fixed and growing
components and the model-independent reference mass still visible. -/
theorem whole_replacement (fit : U.Fits C m) (bands : A.Bands (2*m)) (cut : A.c=C.cut A.D) (small : Atlas.levelError m (2*m) W.α≤1/2)
    (τ : D →ₚ[ℂ] ℂ) (one : τ 1=1) (cyc : ∀ a b,τ (a*b)=τ (b*a)) {θ : ℝ} (t0 : 0≤θ) (tπ : θ≤π/8) :
    let c := mass (A.Y i₀ j₀ i₀ j₀ (8*A.c)/R.M)
    |arrayScore (realPartTrace τ.toLinearMap) (weighted (A.actualSite i₀ j₀ L D' R.ak R.mp R.bounds) R.d θ)/c-∑ w,R.constScore L D' (realPartTrace τ.toLinearMap) θ w|≤
      (16*m:ℕ)*(3208*(20*m:ℕ)*(W.α-1)+16000*R.d^2)+auxSites U*(1604*Atlas.levelError m (2*m) W.α+16000*R.d^2) := by
  let c := mass (A.Y i₀ j₀ i₀ j₀ (8*A.c)/R.M); let τ' : D →L[ℝ] ℝ := ⟨realPartTrace τ.toLinearMap,Complex.continuous_re.comp (map_continuous τ)⟩
  let s := A.actualSite i₀ j₀ L D' R.ak R.mp R.bounds; let err (w : R.plan.windows) := arrayScore τ'.toLinearMap (weighted (fun i=>s (R.plan.site R.ak w i)) R.d θ)/c-R.constScore L D' τ'.toLinearMap θ w
  have id := R.plan.total_score R.ak i₀ j₀ L D' R.mp R.bounds R.d θ t0 tπ τ' (fun a b=>congrArg Complex.re (cyc a b))
  have loc (w : R.plan.windows) (g : Fin 3) (inside : ∀ n,A.nearBand g (2*m) (R.exponent w n+1)) := by
    let _ : NeZero (R.plan.gap R.ak w).len := ⟨by have z := R.plan.long w w.property; rw [R.plan.gap_len]; omega⟩
    exact A.replace_window i₀ j₀ L D' R.ak R.mp R.bounds (R.plan.site R.ak w) bands inside (R.root i₀ j₀) R.scale small R.d0.le θ τ cyc one
  let Z := 1604*Atlas.levelError m (2*m) W.α+16000*R.d^2; let Y := 3208*(20*m:ℕ)*(W.α-1)+16000*R.d^2
  have center := (loc R.middle 1 (R.near_middle fit)).2 (20*m) (R.dist_middle fit cut)
  change |err R.middle|≤(R.plan.gap R.ak R.middle).len*Y at center
  have len : (R.plan.gap R.ak R.middle).len≤16*m := by rw [R.plan.gap_len]; change (6+8*(m:ℤ)-(6-8*m)-1).toNat≤16*m; omega
  have hL (i) : |err (R.left i)|≤((U.left i).right-(U.left i).left-1).toNat*Z := by
    have h := (loc (R.left i) 2 (R.near_left fit i)).1; change |err (R.left i)|≤(R.plan.gap R.ak (R.left i)).len*Z at h
    have eq : (R.plan.gap R.ak (R.left i)).len=((U.left i).right-(U.left i).left-1).toNat := by rw [R.plan.gap_len]; dsimp [left,SpatialWindow.move]; congr 1; ring
    rwa [eq] at h
  have hR (j) : |err (R.right j)|≤((U.right j).right-(U.right j).left-1).toNat*Z := by
    have h := (loc (R.right j) 0 (R.near_right fit j)).1; change |err (R.right j)|≤(R.plan.gap R.ak (R.right j)).len*Z at h
    have eq : (R.plan.gap R.ak (R.right j)).len=((U.right j).right-(U.right j).left-1).toNat := by rw [R.plan.gap_len]; dsimp [right,SpatialWindow.move]; congr 1; ring
    rwa [eq] at h
  change |arrayScore τ'.toLinearMap (weighted s R.d θ)/c-_|≤_; rw [id,sum_div,←sum_sub_distrib]; change |∑ w,err w|≤(16*m:ℕ)*Y+auxSites U*Z
  apply (abs_sum_le_sum_abs _ _).trans; rw [R.sum_windows fit (fun w=>|err w|)]
  have mid := center.trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr len) (by dsimp [Y]; positivity [sub_nonneg.mpr W.gt_one.le]))
  have sum := add_le_add (add_le_add mid (sum_le_sum (s:=univ) (fun i _=>hL i))) (sum_le_sum (s:=univ) (fun j _=>hR j))
  exact sum.trans_eq (by dsimp only [auxSites]; push_cast; simp only [←sum_mul]; ring)

/-- For a fixed distance layout the error in `whole_replacement` vanishes
before sending the clock-distance scale to infinity. -/
theorem whole_error_zero {m N : ℕ→ℕ} (W : ∀ n,AlgebraicWord (m n) (N n)) (hm : ∀ n,2≤m n) (top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (d : ℕ→ℝ) (dpos : ∀ n,0≤d n) (ds : ∀ n,d n≤1/(m n:ℝ)) (sites : ℕ) :
    Filter.Tendsto (fun n=>(16*m n:ℕ)*(3208*(20*m n:ℕ)*((W n).α-1)+16000*d n^2)+(sites:ℝ)*(1604*Atlas.levelError (m n) (2*m n) (W n).α+16000*d n^2)) Filter.atTop (nhds 0) := by
  obtain ⟨e,s,q⟩ := chart_rates W hm top d dpos ds; have xt : Filter.Tendsto (fun n=>(m n:ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop.comp top
  have dz : Filter.Tendsto d Filter.atTop (nhds 0) := squeeze_zero (fun n=>dpos n) ds (xt.const_div_atTop 1)
  have h := ((s.const_mul (16*3208*20)).add (q.const_mul (16*16000))).add (((e.const_mul 1604).add ((dz.pow 2).const_mul 16000)).const_mul (sites:ℝ))
  simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero] at h; apply h.congr; intro n; push_cast; ring

end SynchronousBinary.Six.Word.AuxLayout.Realized
