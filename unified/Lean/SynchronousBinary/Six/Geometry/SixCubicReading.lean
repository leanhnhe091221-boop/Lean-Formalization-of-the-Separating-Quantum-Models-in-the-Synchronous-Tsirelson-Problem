import SynchronousBinary.Six.Analysis.SixScaleComparison

/-! Dimension-free bounds for both conclusions of the finite-scale comparison. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open TracialPositivePart
open scoped CStarAlgebra ComplexOrder
variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V']
variable {M : VonNeumannAlgebra V} {M' : VonNeumannAlgebra V'} {σ : M.toStarSubalgebra →ₚ[ℂ] ℂ} {μ : M'.toStarSubalgebra →ₚ[ℂ] ℂ}
variable {γ r d t α v u κ a b : ℝ}

def cubicBound (d v u κ a b : ℝ) := (|a|+|κ| *d⁻¹)+(|a|+|b|+|2*v*κ|+|κ| *d⁻¹)+6*d⁻¹*(edgeSize v u κ)^2

namespace Rows
variable (R : Rows M σ γ r d t α)
theorem cubic_bound (unit : σ 1=1) (tr : ∀ x y,σ (x*y)=σ (y*x)) (hr : 0≤r) (t0 : 0<t) (td : t<d) (d1 : d<1) (v u κ a b : ℝ) :
    |R.geometry.cubicScore v u κ a b| ≤ cubicBound d v u κ a b := by
  let G := R.geometry; let S := G.S; let c := G.coeff v u κ a b; let τ := G.trace
  have d0 : 0<d := t0.trans td
  let m := edgeSize v u κ
  have m0 : 0≤m := by dsimp [m,edgeSize]; positivity
  obtain ⟨_,_,_,_,ww,_,dw⟩ := frame_edges R.Q R.proj γ r d t α t0 td d1 R.frame
  let C := companion (R.Q 2) (R.Q 3) t
  have b₀ : ‖G.W₀‖≤5 := by rw [←show S.F*companion (R.Q 0) (R.Q 1) d*S.E=G.W₀ from ww]; exact (sandwich _ _ S.fP S.eP _).trans (companion_bound _ _ (R.proj 0) (R.proj 1) d0.le d1.le)
  have b₁ : ‖S.F*C*S.E‖≤5 := (sandwich _ _ S.fP S.eP _).trans (companion_bound _ _ (R.proj 2) (R.proj 3) t0.le (td.trans d1).le)
  change ‖S.F*C*S.E-G.W‖≤(t/d)^2 at dw
  rw [norm_sub_rev] at dw
  have bw : ‖G.W‖≤6 := by linarith only [norm_sub_norm_le G.W (S.F*C*S.E),dw,b₁,pow_le_one₀ (div_nonneg t0.le d0.le) ((div_le_one d0).mpr td.le) (n := 2)]
  have sb (s : ℝ) (x : M.toStarSubalgebra) (k : ℝ) (bound : ‖x‖≤k) : ‖s • x‖≤|s| *k := by rw [norm_smul,Real.norm_eq_abs]; gcongr
  have sb' (s : ℝ) (x : M.toStarSubalgebra) (bound : ‖x‖≤1) : ‖s • x‖≤|s| := by simpa only [mul_one] using sb s x 1 bound
  have bl : ‖c.L‖≤m := (sb v _ 6 bw).trans (by dsimp [m,edgeSize]; linarith only [abs_nonneg u,abs_nonneg κ])
  have bz : ‖c.Z‖≤m := (norm_add_le ..).trans ((add_le_add (sb u _ 5 b₀) (sb κ _ 6 bw)).trans (by dsimp [m,edgeSize]; linarith only [abs_nonneg u,abs_nonneg v]))
  have nD := (CStarAlgebra.norm_le_one_iff_of_nonneg _ G.dp).mpr (G.du.trans G.S.eP.le_one)
  have nX := (CStarAlgebra.norm_le_one_iff_of_nonneg _ G.xp).mpr (G.xu.trans G.S.eP.le_one)
  have bn : ‖c.N‖≤|a|+|b|+|2*v*κ|+|κ| *d⁻¹ := (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans ((add_le_add (add_le_add (norm_add_le ..) le_rfl) le_rfl).trans
    (add_le_add (add_le_add (add_le_add (sb' a _ (IsStarProjection.norm_le _ S.eP)) (sb' b _ nD)) (sb' _ _ nX)) (sb κ _ _ (G.xInv d0 d1.le).bound))))
  have bv : ‖c.V‖≤|a|+|κ| *d⁻¹ := (norm_sub_le ..).trans (add_le_add (sb' a _ (IsStarProjection.norm_le _ S.fP)) (sb κ _ _ (G.yInv d0 d1.le).bound))
  let h := 2*d⁻¹*m^2
  have gr (k : M.toStarSubalgebra) (bk : ‖k‖≤d⁻¹) : ‖gram₁ k c.L c.Z‖≤h := by
    have lr (x y : M.toStarSubalgebra) (bx : ‖x‖≤m) (by' : ‖y‖≤m) : ‖star x*k*y‖≤m*d⁻¹*m := (norm_mul_le ..).trans (mul_le_mul ((norm_mul_le ..).trans (mul_le_mul ((norm_star x).le.trans bx) bk (norm_nonneg _) m0)) by' (norm_nonneg _) (mul_nonneg m0 (inv_nonneg.mpr d0.le)))
    exact (norm_add_le ..).trans ((add_le_add (lr _ _ bl bz) (lr _ _ bz bl)).trans_eq (by dsimp [h]; ring))
  have bg := gr G.yi (G.yInv d0 d1.le).bound; have bk := gr G.yk (G.yShiftInv d0 d1.le hr).bound
  have tb (z : M.toStarSubalgebra) : |τ z|≤‖z‖ := (Complex.abs_re_le_norm _).trans ((TracialUltrapower.norm_trace_le_traceTwoNorm σ unit z).trans (TracialUltrapower.traceTwoNorm_le σ unit z))
  have fix (p z : M.toStarSubalgebra) (hp : IsStarProjection p) : ‖p*z‖≤‖z‖ := (norm_mul_le ..).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (IsStarProjection.norm_le _ hp) (norm_nonneg z))
  have p1 := (tb (S.P*gram₁ G.yi c.L c.Z)).trans ((fix _ _ S.pP).trans bg)
  have p2 := (tb (S.B*gram₁ G.yk c.L c.Z)).trans ((fix _ _ S.bP).trans bk)
  let k := K₃ S G.yi c
  obtain ⟨P,hP,e,_⟩ := positive_part_trace_maximum M σ tr k (G.cubic_sa d0 d1.le v u κ a b)
  have p3 : |τ k⁺|≤‖c.N‖+h := by rw [←e]; exact (tb _).trans ((fix _ _ hP).trans ((sandwich _ _ S.pP S.pP _).trans ((norm_sub_le ..).trans (add_le_add le_rfl bg))))
  change |J₃ τ S G.yi G.yk c+τ k⁺|≤_
  rw [J₃,map_add]; apply (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ((add_le_add (add_le_add le_rfl (abs_add_le ..)) le_rfl).trans _))
  dsimp only [cubicBound,h,m] at *; linarith only [p1,p2,p3,bn,(tb c.V).trans bv]

/-- One tested competitor both has an O(t) penalty and loses at most O(t) in
cubic score. No assertion of o(t) for its penalty is involved. -/
theorem two_estimates (S : Rows M' μ γ r d t α) (unit : σ 1=1) (ut : μ 1=1) (tr : ∀ x y,σ (x*y)=σ (y*x))
    (tr' : ∀ x y,μ (x*y)=μ (y*x)) (faith : ∀ x,σ (star x*x)=0 → x=0) (ft : ∀ x,μ (star x*x)=0 → x=0)
    (matchQ : ∀ i j,σ (R.Q i*R.Q j)=μ (S.Q i*S.Q j)) (test : R.reading v u κ a b≤S.reading v u κ a b) (com : Commute R.geometry.D R.geometry.S.B)
    (hg : 1<γ) (hr : 0<r) (r1 : r<1) (t0 : 0<t) (td : t<d) (d1 : d<1) (v0 : 0<v) (v1 : v<1)
    (choice : u*d= -(v*(1-v))*γ⁻¹) (sd : eBound d (frameBound d v u κ a b)*t^2≤d/2) (sr : eBound d (frameBound d v u κ a b)*t^2≤r/2) :
    let L := replacementBound d v u κ a b r; let H := cubicBound d v u κ a b
    0≤S.geometry.penalty ∧ v^2*(1-r^2)*S.geometry.penalty≤t*(2*H+2*|L|) ∧
      R.geometry.cubicScore v u κ a b≤S.geometry.cubicScore v u κ a b+2*L*t := by
  let L := replacementBound d v u κ a b r; let H := cubicBound d v u κ a b
  let R₃ := R.geometry.cubicScore v u κ a b; let S₃ := S.geometry.cubicScore v u κ a b
  have cmp := R.tested_defect S unit ut tr tr' faith ft matchQ test com hg hr t0 td d1 v0 v1 choice sd sr
  change v^2*(1-r^2)*S.geometry.penalty≤t*(S₃-R₃)+2*L*t^2 at cmp
  have p := (S.geometry.second_order_penalty tr' ft v u κ a b hg hr (t0.trans td) d1.le v0 v1 choice).2.2.1
  have p' := mul_nonneg (mul_nonneg (sq_nonneg v) (sub_nonneg.mpr (pow_le_one₀ hr.le r1.le (n := 2)))) p
  refine ⟨p,?_,?_⟩
  · have rlo : -H≤R₃ := (abs_le.mp (R.cubic_bound unit tr hr.le t0 td d1 v u κ a b)).1
    have shi : S₃≤H := (abs_le.mp (S.cubic_bound ut tr' hr.le t0 td d1 v u κ a b)).2
    have eq1 := mul_le_mul_of_nonneg_left (show S₃-R₃≤2*H by linarith only [rlo,shi]) t0.le
    have eq2 := mul_le_mul_of_nonneg_right (le_abs_self L) (sq_nonneg t)
    have eq3 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right t0.le (td.trans d1).le) (abs_nonneg L)
    change _≤t*(2*H+2*|L|); linarith only [cmp,eq1,eq2,eq3]
  · apply le_of_mul_le_mul_left (a := t) _ t0
    change t*R₃≤t*(S₃+2*L*t); linarith only [p'.trans cmp]
end Rows
end SynchronousBinary.Six.Front
