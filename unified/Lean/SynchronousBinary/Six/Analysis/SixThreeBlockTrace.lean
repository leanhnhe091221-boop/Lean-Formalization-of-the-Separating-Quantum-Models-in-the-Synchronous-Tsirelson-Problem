import SynchronousBinary.Six.Analysis.SixSylvesterBlocks

/-! Uniform three-block positive-part trace expansion in terms of the *actual*
rectangular coupling. This version is useful for perturbations whose coefficient
algebra varies with the scale. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Six.Front
open UnitaryConjugation
open scoped ComplexOrder CStarAlgebra

/-- Coefficient bounds if the off-diagonal block is at most `m*s` and the
perturbation on the diagonal is at most `m*s²`. -/
def kBound (d m : ℝ) := 4*d⁻¹*m
def eBound (d m : ℝ) := m+kBound d m*(2*m)
def nBound (d m : ℝ) := 2*kBound d m*m+(4/3:ℝ)*(kBound d m)^2*(2*m)
def fourthBound (d r m : ℝ) := 16*(kBound d m)^3*(2*m)+4*(kBound d m)^2*m+2*(nBound d m)^2/d+2*(eBound d m)^2/r

private lemma scalar_bounds {A : Type*} [CStarAlgebra A] (K O D : A) {d r m s : ℝ} (d0 : 0<d) (r0 : 0<r) (m0 : 0≤m)
    (s0 : 0≤s) (s1 : s≤1) (k : ‖K‖ ≤ kBound d m*s) (o : ‖O‖ ≤ 2*m*s) (f : ‖D‖ ≤ m*s^2) :
    evenBound K O D ≤ eBound d m*s^2 ∧ schurError K O D d r ≤ fourthBound d r m*s^4 := by
  have k0 : 0 ≤ kBound d m := by unfold kBound; positivity
  have nn : 0 ≤ nBound d m := by unfold nBound; positivity
  have ee : 0 ≤ eBound d m := by unfold eBound; positivity
  have even : evenBound K O D ≤ eBound d m*s^2 := by
    unfold evenBound eBound; calc _ ≤ m*s^2+(kBound d m*s)*(2*m*s) := by gcongr
                               _ = _ := by ring
  have odd : oddBound K O D ≤ nBound d m*s^3 := by
    unfold oddBound nBound; calc _ ≤ 2*(kBound d m*s)*(m*s^2)+(4/3:ℝ)*(kBound d m*s)^2*(2*m*s) := by gcongr
                                 _ = _ := by ring
  have on : 0 ≤ oddBound K O D := by unfold oddBound; positivity
  have en : 0 ≤ evenBound K O D := by unfold evenBound; positivity
  refine ⟨even,?_⟩
  unfold schurError fourthBound
  calc _ ≤ 16*(kBound d m*s)^3*(2*m*s)+4*(kBound d m*s)^2*(m*s^2)+2*(nBound d m*s^3)^2/d+2*(eBound d m*s^2)^2/r := by gcongr
       _ ≤ _ := by
         have h := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one s0 s1 (by decide : 4≤6)) (by positivity : 0≤2*(nBound d m)^2/d)
         simp only [div_eq_mul_inv] at h ⊢
         linarith only [h]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The zero-digit block has the *negative* quadratic correction. The matching
positive vertical trace has both denominators, one for each horizontal band. -/
theorem three_block_trace (M : VonNeumannAlgebra V) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (unit : τ 1=1)
    (tr : ∀ x y,τ (x*y)=τ (y*x)) (S : Split M.toStarSubalgebra) (Y Z D : M.toStarSubalgebra)
    (sy : IsSelfAdjoint Y) (hy : Rect S.F S.F Y) (z : Rect S.F S.E Z) (sd : IsSelfAdjoint D) (diag : Commute S.E D)
    (d r s m : ℝ) (d0 : 0<d) (d1 : d≤1) (r0 : 0<r) (s0 : 0≤s) (s1 : s≤1) (m0 : 0≤m)
    (y0 : d • S.F ≤ Y) (zb : ‖Z‖ ≤ m*s) (db : ‖D‖ ≤ m*s^2) (smallD : eBound d m*s^2 ≤ d/2) (smallR : eBound d m*s^2 ≤ r/2) :
    let g := cornerInverse S.F Y
    let k := cornerInverse S.F (Y+r • S.F)
    |(τ (Y-r • S.B+D+(Z+star Z))⁺).re - ((τ (Y+S.F*D*S.F)).re+
      (τ (S.P*star Z*g*Z+S.B*star Z*k*Z)).re+(τ (S.P*D*S.P-S.P*star Z*g*Z*S.P)⁺).re)| ≤ fourthBound d r m*s^4 := by
  let g := cornerInverse S.F Y; let k := cornerInverse S.F (Y+r • S.F)
  let U := S.graph g k Z
  let K := U-star U; let O := Z+star Z; let H := Y-r • S.B
  let Q := quadTerm K O
  have gspec := cornerInverse_spec S.F Y S.fP sy hy.left d0 d1 y0
  have kspec := cornerInverse_spec S.F (Y+r • S.F) S.fP (sy.add ((IsSelfAdjoint.all _).smul S.fP.isSelfAdjoint))
    (by rw [mul_add,hy.left,mul_smul_comm,S.fP.isIdempotentElem.eq]) d0 d1 (y0.trans (le_add_of_nonneg_right (smul_nonneg r0.le S.fP.nonneg)))
  have rg : Rect S.F S.F g := ⟨gspec.supported.1,gspec.supported.2⟩
  have rk : Rect S.F S.F k := ⟨kspec.supported.1,kspec.supported.2⟩
  obtain ⟨sk,so,kodd,oodd,key⟩ := S.graph_generator hy sy z r rg rk gspec.inverse.1 kspec.inverse.1
  obtain ⟨qF,qP⟩ := S.graph_quadratic z rg rk gspec.positive.isSelfAdjoint
  have col (u q : M.toStarSubalgebra) (ub : ‖u‖≤d⁻¹) (qp : IsStarProjection q) : ‖u*Z*q‖ ≤ d⁻¹*(m*s) := by
    calc _ ≤ (‖u‖*‖Z‖)*‖q‖ := (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
         _ ≤ (d⁻¹*(m*s))*1 := mul_le_mul (mul_le_mul ub zb (norm_nonneg _) (inv_nonneg.mpr d0.le)) (IsStarProjection.norm_le _ qp) (by positivity) (by positivity)
         _ = _ := mul_one _
  have KU : ‖U‖ ≤ 2*d⁻¹*(m*s) := (norm_add_le ..).trans (by linarith only [col g S.P gspec.bound S.pP,col k S.B kspec.bound S.bP])
  have kn : ‖K‖ ≤ kBound d m*s := by
    apply (norm_sub_le ..).trans; rw [norm_star]; dsimp only [kBound]; linarith only [KU]
  have on : ‖O‖ ≤ 2*m*s := by apply (norm_add_le ..).trans; rw [norm_star]; linarith only [zb]
  obtain ⟨eb,err⟩ := scalar_bounds K O D d0 r0 m0 s0 s1 kn on db
  have ey : S.E*Y=0 := (Rect.mk S.eP.isIdempotentElem.eq S.eP.isIdempotentElem.eq).zero_of_mismatch hy S.ef
  have ye : Y*S.E=0 := by simpa only [star_mul,sy.star_eq,S.eP.isSelfAdjoint.star_eq,star_zero] using congrArg star ey
  have ce : Commute S.E H := by change S.E*(Y-r • S.B)=(Y-r • S.B)*S.E; rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,S.eb,S.be,ey,ye]
  have ff : S.F*H*S.F=Y := by unfold H; rw [mul_sub,sub_mul,hy.left,hy.right,mul_smul_comm,S.fb,smul_zero,zero_mul,sub_zero]
  have eH : S.E*H*S.E=(-r) • S.B := by unfold H; rw [mul_sub,sub_mul,ey,mul_smul_comm,S.eb,smul_mul_assoc,S.be,zero_mul,zero_sub,neg_smul]
  have res := trace_schur_normal M τ unit tr S.E S.F S.B K H O D S.eP S.fP S.bP S.sum S.sub ce diag kodd oodd sk
    (sy.sub ((IsSelfAdjoint.all r).smul S.bP.isSelfAdjoint)) so sd key d0 r0 (ff ▸ y0) eH (eb.trans smallD) (eb.trans smallR)
  let ρ := realPartTrace τ.toLinearMap
  have cyc (a b) : ρ (a*b)=ρ (b*a) := congrArg Complex.re (tr a b)
  have st (a) : ρ (star a)=ρ a := by change (τ (star a)).re=_; rw [map_star]; rfl
  have score : ρ (S.F*Q*S.F)=ρ (S.P*star Z*g*Z+S.B*star Z*k*Z) := by
    change S.F*Q*S.F=(1/2:ℝ) • (U*star Z+Z*star U) at qF
    have adj : ρ (Z*star U)=ρ (U*star Z) := by simpa only [star_mul,star_star] using st (U*star Z)
    rw [qF,map_smul,smul_eq_mul,map_add,adj,show (1/2:ℝ)*(ρ (U*star Z)+ρ (U*star Z)) = ρ (U*star Z) by ring,cyc U]
    dsimp only [U,Split.graph]; rw [mul_add,map_add,map_add]
    congr 1
    · simp only [←mul_assoc]; rw [cyc _ S.P]; simp only [mul_assoc]
    · simp only [←mul_assoc]; rw [cyc _ S.B]; simp only [mul_assoc]
  have v : ρ (S.F*(H+(D+Q))*S.F)=ρ (Y+S.F*D*S.F)+ρ (S.P*star Z*g*Z+S.B*star Z*k*Z) := by
    simp only [mul_add,add_mul,map_add,ff,score]; ring
  have e : S.P*(D+Q)*S.P=S.P*D*S.P-S.P*star Z*g*Z*S.P := by rw [mul_add,add_mul,qP,←sub_eq_add_neg]
  change |_ - (ρ (S.F*(H+(D+Q))*S.F) + (τ (S.P*(D+Q)*S.P)⁺).re)| ≤ _ at res
  rw [v,e] at res
  exact res.trans err

end SynchronousBinary.Six.Front
