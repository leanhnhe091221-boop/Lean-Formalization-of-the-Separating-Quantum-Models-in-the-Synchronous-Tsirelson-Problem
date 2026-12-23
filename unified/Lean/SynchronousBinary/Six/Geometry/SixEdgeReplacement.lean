import SynchronousBinary.Six.Analysis.SixQuadraticDefect

/-! Uniform replacement of the t-dependent companion edge *in the measured trace
expansion*. No individual approximant is assumed to have a commuting digit. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
noncomputable section
namespace SynchronousBinary.Six.Front
open TracialPositivePart
open scoped CStarAlgebra ComplexOrder
variable {A : Type*} [CStarAlgebra A]

def edgeSize (v u κ : ℝ) := 6*(1+|v|+|u|+|κ|)
def gramSize (d v u κ : ℝ) := 4*d⁻¹*(edgeSize v u κ)^2

private lemma bilinear_diff (g X Y X' Y' : A) (m a t : ℝ) (m0 : 0≤m) (a0 : 0≤a) (t0 : 0≤t)
    (bg : ‖g‖≤a) (bx : ‖X'‖≤m) (by' : ‖Y‖≤m) (dx : ‖X-X'‖ ≤ m*t) (dy : ‖Y-Y'‖ ≤ m*t) :
    ‖star X*g*Y - star X'*g*Y'‖ ≤ 2*a*m^2*t := by
  have e : star X*g*Y - star X'*g*Y'=star (X-X')*g*Y+star X'*g*(Y-Y') := by simp only [star_sub,sub_mul,mul_sub]; abel
  rw [e]; apply (norm_add_le ..).trans
  have tri (x y : A) : ‖star x*g*y‖ ≤ ‖x‖*‖g‖*‖y‖ := (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (by simpa only [norm_star] using norm_mul_le (star x) g) (norm_nonneg _))
  apply (add_le_add (tri _ _) (tri _ _)).trans
  calc _ ≤ (m*t)*a*m+m*a*(m*t) := by gcongr
       _ = _ := by ring

private lemma gram_errors (g W₀ W₁ W : A) (v u κ d e : ℝ) (d0 : 0<d) (e0 : 0≤e) (bg : ‖g‖≤d⁻¹)
    (b₀ : ‖W₀‖≤6) (b₁ : ‖W₁‖≤6) (bw : ‖W‖≤6) (err : ‖W₁-W‖≤e) :
    ‖gram₀ g (v • W₁)-gram₀ g (v • W)‖ ≤ gramSize d v u κ*e ∧
    ‖gram₁ g (v • W₁) (u • W₀+κ • W₁) - gram₁ g (v • W) (u • W₀+κ • W)‖ ≤ gramSize d v u κ*e := by
  let m := edgeSize v u κ
  have hm : 0≤m := by dsimp [m,edgeSize]; positivity
  have vb : |v|≤m := by dsimp [m,edgeSize]; linarith [abs_nonneg u,abs_nonneg κ,abs_nonneg v]
  have kb : |κ|≤m := by dsimp [m,edgeSize]; linarith [abs_nonneg u,abs_nonneg κ,abs_nonneg v]
  have val (w : A) (B : ‖w‖≤6) : ‖v • w‖≤m ∧ ‖u • W₀+κ • w‖≤m := by
    constructor
    · rw [norm_smul,Real.norm_eq_abs]; apply (mul_le_mul_of_nonneg_left B (abs_nonneg _)).trans; dsimp [m,edgeSize]; linarith [abs_nonneg u,abs_nonneg κ]
    · apply (norm_add_le ..).trans; rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]; dsimp [m,edgeSize]
      linarith [mul_le_mul_of_nonneg_left b₀ (abs_nonneg u),mul_le_mul_of_nonneg_left B (abs_nonneg κ),abs_nonneg v]
  have x : ‖v • W₁-v • W‖ ≤ m*e := by rw [←smul_sub,norm_smul,Real.norm_eq_abs]; exact mul_le_mul vb err (norm_nonneg _) hm
  have y : ‖(u • W₀+κ • W₁)-(u • W₀+κ • W)‖ ≤ m*e := by rw [add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs]; exact mul_le_mul kb err (norm_nonneg _) hm
  have gram := bilinear_diff g _ _ _ _ m d⁻¹ e hm (inv_nonneg.mpr d0.le) e0 bg (val W bw).1 (val W₁ b₁).1 x x
  have l := bilinear_diff g _ _ _ _ m d⁻¹ e hm (inv_nonneg.mpr d0.le) e0 bg (val W bw).1 (val W₁ b₁).2 x y
  have r := bilinear_diff g _ _ _ _ m d⁻¹ e hm (inv_nonneg.mpr d0.le) e0 bg (val W bw).2 (val W₁ b₁).1 y x
  change ‖_‖ ≤ 4*d⁻¹*m^2*e ∧ ‖_‖ ≤ 4*d⁻¹*m^2*e
  refine ⟨gram.trans (by nlinarith only [mul_nonneg (mul_nonneg (inv_nonneg.mpr d0.le) (sq_nonneg m)) e0]),?_⟩
  rw [gram₁,gram₁,show ∀ a b c d : A,(a+b)-(c+d)=(a-c)+(b-d) by intros; abel]
  exact (norm_add_le ..).trans (by linarith only [l,r])

private lemma cubic_sa (g L Z : A) (sg : IsSelfAdjoint g) : IsSelfAdjoint (gram₁ g L Z) := by
  change star (star L*g*Z+star Z*g*L) = star L*g*Z+star Z*g*L
  simp only [star_add,star_mul,sg.star_eq,star_star]; rw [add_comm]; simp only [mul_assoc]
private lemma gram_sa' (g L : A) (sg : IsSelfAdjoint g) : IsSelfAdjoint (gram₀ g L) := by
  change star (star L*g*L)=star L*g*L; simp only [star_mul,sg.star_eq,star_star,mul_assoc]
private lemma cut_sa (p z : A) (hp : IsSelfAdjoint p) (hz : IsSelfAdjoint z) : IsSelfAdjoint (p*z*p) := by
  change star (p*z*p)=_; simp only [star_mul,hp.star_eq,hz.star_eq,mul_assoc]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {M : VonNeumannAlgebra V} {σ : M.toStarSubalgebra →ₚ[ℂ] ℂ}

private lemma parts_estimate (unit : σ 1=1) (tr : ∀ a b, σ (a*b)=σ (b*a)) (S : Split M.toStarSubalgebra)
    (g k : M.toStarSubalgebra) (C C' : Coefficients M.toStarSubalgebra) (t δ : ℝ) (t0 : 0≤t) (t1 : t≤1) (_δ0 : 0≤δ)
    (eM : C.M=C'.M) (eN : C.N=C'.N) (eU : C.U=C'.U) (eV : C.V=C'.V)
    (gg : ‖gram₀ g C.L-gram₀ g C'.L‖≤δ ∧ ‖gram₁ g C.L C.Z-gram₁ g C'.L C'.Z‖≤δ)
    (kk : ‖gram₀ k C.L-gram₀ k C'.L‖≤δ ∧ ‖gram₁ k C.L C.Z-gram₁ k C'.L C'.Z‖≤δ)
    (sa : IsSelfAdjoint (K₂ S g C+t • K₃ S g C)) (sb : IsSelfAdjoint (K₂ S g C'+t • K₃ S g C')) :
    let τ := realPartTrace σ.toLinearMap
    |J₂ τ S g k C-J₂ τ S g k C'| ≤ 2*δ ∧ |J₃ τ S g k C-J₃ τ S g k C'| ≤ 2*δ ∧
    |τ (K₂ S g C+t • K₃ S g C)⁺-τ (K₂ S g C'+t • K₃ S g C')⁺| ≤ 2*δ := by
  let τ := realPartTrace σ.toLinearMap
  have nb (x : M.toStarSubalgebra) : |τ x| ≤ ‖x‖ := (Complex.abs_re_le_norm _).trans ((TracialUltrapower.norm_trace_le_traceTwoNorm σ unit x).trans (TracialUltrapower.traceTwoNorm_le σ unit x))
  have l (P x : M.toStarSubalgebra) (p : IsStarProjection P) : ‖P*x‖ ≤ ‖x‖ := (norm_mul_le ..).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (IsStarProjection.norm_le _ p) (norm_nonneg x))
  have sum (x x' y y' : M.toStarSubalgebra) (hx : ‖x-x'‖≤δ) (hy : ‖y-y'‖≤δ) : |τ (S.P*x+S.B*y)-τ (S.P*x'+S.B*y')| ≤ 2*δ := by
    rw [←map_sub,show S.P*x+S.B*y-(S.P*x'+S.B*y')=S.P*(x-x')+S.B*(y-y') by simp only [mul_sub]; abel]
    exact (nb _).trans ((norm_add_le ..).trans (by linarith only [(l _ _ S.pP).trans hx,(l _ _ S.bP).trans hy]))
  have K (x y n : M.toStarSubalgebra) (hn : ‖x-y‖≤δ) : ‖S.P*(n-x)*S.P-S.P*(n-y)*S.P‖ ≤ δ := by
    rw [show S.P*(n-x)*S.P-S.P*(n-y)*S.P= -(S.P*(x-y)*S.P) by simp only [mul_sub,sub_mul]; abel,norm_neg]
    exact (sandwich _ _ S.pP S.pP _).trans hn
  refine ⟨?_,?_,?_⟩
  · simp only [J₂,eU,add_sub_add_left_eq_sub]; exact sum _ _ _ _ gg.1 kk.1
  · simp only [J₃,eV,add_sub_add_left_eq_sub]; exact sum _ _ _ _ gg.2 kk.2
  · have H := positive_part_trace_lipschitz M σ tr _ _ sa sb
    rw [unit,Complex.one_re,one_mul] at H
    apply H.trans
    rw [show K₂ S g C+t • K₃ S g C-(K₂ S g C'+t • K₃ S g C')=(K₂ S g C-K₂ S g C')+t • (K₃ S g C-K₃ S g C') by rw [smul_sub]; abel]
    apply (norm_add_le ..).trans; rw [norm_smul,Real.norm_of_nonneg t0]
    have q : ‖K₂ S g C-K₂ S g C'‖ ≤ δ := by rw [K₂,K₂,eM]; exact K _ _ _ gg.1
    have p : ‖K₃ S g C-K₃ S g C'‖ ≤ δ := by rw [K₃,K₃,eN]; exact K _ _ _ gg.2
    linarith only [q,mul_le_mul t1 p (norm_nonneg _) zero_le_one]

def replacementBound (d v u κ a b r : ℝ) :=
  let m := frameBound d v u κ a b
  fourthBound d r m + 3*d⁻¹*m^2 + 6*gramSize d v u κ/d^2

/-- The same expansion for fixed, scale-independent edge formulas (the only
remaining dependence on t is that the recovered operators can themselves vary). -/
theorem ideal_trace_expansion (unit : σ 1=1) (tr : ∀ a b,σ (a*b)=σ (b*a))
    (Q : Fin 5 → M.toStarSubalgebra) (hp : ∀ i,IsStarProjection (Q i)) (γ r d t α v u κ a b : ℝ)
    (r0 : 0<r) (t0 : 0<t) (td : t<d) (d1 : d<1) (Z : FiveFrame M σ (biased (Q 0) (Q 1) d) (biased (Q 2) (Q 3) t)
      (companion (Q 0) (Q 1) d) (companion (Q 2) (Q 3) t) (Q 4) γ r d t α)
    (aff : verticalAffine γ r (biased (Q 0) (Q 1) d) (biased (Q 2) (Q 3) t) (Q 4)= -(biased (Q 0) (Q 1) d)⁻)
    (smallD : eBound d (frameBound d v u κ a b)*t^2≤d/2) (smallR : eBound d (frameBound d v u κ a b)*t^2≤r/2) :
    let G := Z.geometry (hp 4); let τ := G.trace; let c := G.coeff v u κ a b
    |τ (pencil 1 Q γ r d t v u κ a b)⁺ - (τ G.Y+t^2*J₂ τ G.S G.yi G.yk c+t^3*J₃ τ G.S G.yi G.yk c+
        t^2*τ (K₂ G.S G.yi c+t • K₃ G.S G.yi c)⁺)| ≤ replacementBound d v u κ a b r*t^4 := by
  let G := Z.geometry (hp 4); let τ := G.trace; let S := G.S
  let C := companion (Q 0) (Q 1) d; let C' := companion (Q 2) (Q 3) t
  let R₀ := S.F*C*S.E; let R₁ := S.F*C'*S.E
  let c := G.coeff v u κ a b; let c' := coefficients S.E S.F G.D G.X G.Y R₀ R₁ d v u κ a b
  let m := frameBound d v u κ a b; let L := gramSize d v u κ
  let err := L*(t/d)^2
  obtain ⟨_,_,_,_,id₀,_,edge⟩ := frame_edges Q hp γ r d t α t0 td d1 Z
  change R₀=G.W₀ at id₀; change ‖R₁-G.W‖ ≤ (t/d)^2 at edge
  have rb0 : ‖R₀‖≤5 := (sandwich S.F S.E S.fP S.eP C).trans (companion_bound _ _ (hp 0) (hp 1) (t0.trans td).le d1.le)
  have rb1 : ‖R₁‖≤5 := (sandwich S.F S.E S.fP S.eP C').trans (companion_bound _ _ (hp 2) (hp 3) t0.le (td.trans d1).le)
  have ratio : t/d ≤ 1 := (div_le_one (t0.trans td)).mpr td.le
  have bw : ‖G.W‖≤6 := by
    have rev : ‖G.W-R₁‖ ≤ (t/d)^2 := by rwa [norm_sub_rev]
    linarith only [norm_sub_norm_le G.W R₁, rev, rb1, pow_le_one₀ (div_nonneg t0.le (t0.trans td).le) ratio (n := 2)]
  have bound (g : M.toStarSubalgebra) (ng : ‖g‖≤d⁻¹) : ‖gram₀ g c'.L-gram₀ g c.L‖≤err ∧
      ‖gram₁ g c'.L c'.Z-gram₁ g c.L c.Z‖≤err := by
    change _ ∧ ‖gram₁ g (v • R₁) (u • R₀+κ • R₁)-gram₁ g (v • G.W) (u • G.W₀+κ • G.W)‖≤err
    rw [←id₀]; exact gram_errors g R₀ R₁ G.W v u κ d ((t/d)^2) (t0.trans td) (sq_nonneg _) ng (by linarith only [rb0]) (by linarith only [rb1]) bw edge
  have yg := G.yInv (t0.trans td) d1.le; have yk := G.yShiftInv (t0.trans td) d1.le r0.le
  have sa (W W' : M.toStarSubalgebra) : let cf := coefficients S.E S.F G.D G.X G.Y W W' d v u κ a b
      IsSelfAdjoint (K₂ S G.yi cf+t • K₃ S G.yi cf) := by
    let cf := coefficients S.E S.F G.D G.X G.Y W W' d v u κ a b
    have di := (G.dInv (t0.trans td) d1.le).positive.isSelfAdjoint
    have xi := (G.xInv (t0.trans td) d1.le).positive.isSelfAdjoint
    have Msa : IsSelfAdjoint cf.M := (((IsSelfAdjoint.all _).smul xi).add ((IsSelfAdjoint.all _).smul di)).sub ((IsSelfAdjoint.all _).smul G.xp.isSelfAdjoint)
    have Nsa : IsSelfAdjoint cf.N := (((((IsSelfAdjoint.all a).smul S.eP.isSelfAdjoint).add ((IsSelfAdjoint.all b).smul G.dp.isSelfAdjoint)).sub ((IsSelfAdjoint.all _).smul G.xp.isSelfAdjoint)).add ((IsSelfAdjoint.all _).smul xi))
    change IsSelfAdjoint (K₂ S G.yi cf+t • K₃ S G.yi cf)
    exact (cut_sa _ _ S.pP.isSelfAdjoint (Msa.sub (gram_sa' _ _ yg.positive.isSelfAdjoint))).add
      ((IsSelfAdjoint.all t).smul (cut_sa _ _ S.pP.isSelfAdjoint (Nsa.sub (cubic_sa _ _ _ yg.positive.isSelfAdjoint))))
  have d0 : 0<d := t0.trans td
  have e0 : 0≤err := by dsimp [err,L,gramSize]; positivity
  obtain ⟨q₂,q₃,low⟩ := parts_estimate unit tr S G.yi G.yk c' c t err t0.le (td.trans d1).le e0 rfl rfl rfl rfl
    (bound _ yg.bound) (bound _ yk.bound) (sa R₀ R₁) (sa G.W₀ G.W)
  have base := actual_trace_expansion unit tr Q hp γ r d t α v u κ a b r0 t0 td d1 Z aff smallD smallR
  let val (cf : Coefficients M.toStarSubalgebra) := τ G.Y+t^2*J₂ τ S G.yi G.yk cf+t^3*J₃ τ S G.yi G.yk cf+t^2*τ (K₂ S G.yi cf+t • K₃ S G.yi cf)⁺
  change |τ (pencil 1 Q γ r d t v u κ a b)⁺-val c'|≤(fourthBound d r m+3*d⁻¹*m^2)*t^4 at base
  change |τ (pencil 1 Q γ r d t v u κ a b)⁺-val c|≤_
  have G0 : 0≤L := by dsimp [L,gramSize]; positivity
  have diff : |val c'-val c| ≤ 6*t^2*err := by
    have ex : val c'-val c=t^2*(J₂ τ S G.yi G.yk c'-J₂ τ S G.yi G.yk c)+t^3*(J₃ τ S G.yi G.yk c'-J₃ τ S G.yi G.yk c)+
       t^2*(τ (K₂ S G.yi c'+t • K₃ S G.yi c')⁺-τ (K₂ S G.yi c+t • K₃ S G.yi c)⁺) := by dsimp only [val]; ring
    rw [ex]; apply (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans _)
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t),abs_of_nonneg (pow_nonneg t0.le 3)]
    have p3 : t^3≤t^2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) (td.trans d1).le
    calc _ ≤ t^2*(2*err)+t^2*(2*err)+t^2*(2*err) := add_le_add (add_le_add (mul_le_mul_of_nonneg_left q₂ (sq_nonneg _)) (mul_le_mul p3 q₃ (abs_nonneg _) (sq_nonneg _))) (mul_le_mul_of_nonneg_left low (sq_nonneg _))
         _ = _ := by ring
  apply (abs_sub_le _ (val c') _).trans ((add_le_add base diff).trans_eq ?_)
  dsimp only [replacementBound,err,m,L]; ring

end SynchronousBinary.Six.Front
