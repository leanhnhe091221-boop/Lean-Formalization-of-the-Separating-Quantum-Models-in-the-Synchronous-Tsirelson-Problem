import SynchronousBinary.Six.Pencils.SixPencilBounds
import SynchronousBinary.Six.Clocks.SixClockSeries

/-! Expanding the exact three-block formula. Bounded matrices/fields may depend
on t. Every term dropped is bounded by a common constant times t⁴, including
the positive-part term whose argument may have no spectral gap. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
noncomputable section
namespace SynchronousBinary.Six.Front
open scoped ComplexOrder CStarAlgebra
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

structure Placed (S : Split A) (C : Coefficients A) : Prop where
  m : Rect S.E S.E C.M
  n : Rect S.E S.E C.N
  u : Rect S.F S.F C.U
  v : Rect S.F S.F C.V
  l : Rect S.F S.E C.L
  z : Rect S.F S.E C.Z
  sm : IsSelfAdjoint C.M
  sn : IsSelfAdjoint C.N
  su : IsSelfAdjoint C.U
  sv : IsSelfAdjoint C.V

def gram₀ (g X : A) := star X*g*X
def gram₁ (g X Y : A) := star X*g*Y+star Y*g*X

omit [PartialOrder A] [StarOrderedRing A] in
lemma gram_expand (g X Y : A) (s : ℝ) : gram₀ g (s • X+s^2 • Y) =
    s^2 • gram₀ g X + s^3 • gram₁ g X Y + s^4 • gram₀ g Y := by
  simp only [gram₀,gram₁,star_add,star_smul,star_trivial,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]; module

omit [PartialOrder A] [StarOrderedRing A] in
private lemma gram_sa {g : A} (hg : IsSelfAdjoint g) (x : A) : IsSelfAdjoint (gram₀ g x) := by
  simp only [gram₀,IsSelfAdjoint,star_mul,hg.star_eq,star_star,mul_assoc]
omit [PartialOrder A] [StarOrderedRing A] in
private lemma gram1_sa {g : A} (hg : IsSelfAdjoint g) (x y : A) : IsSelfAdjoint (gram₁ g x y) := by
  simp only [gram₁,IsSelfAdjoint,star_add,star_mul,hg.star_eq,star_star,mul_assoc,add_comm]
omit [PartialOrder A] [StarOrderedRing A] in
private lemma sand_sa (P T : A) (hp : IsSelfAdjoint P) (ht : IsSelfAdjoint T) : IsSelfAdjoint (P*T*P) := by
  simp only [IsSelfAdjoint,star_mul,hp.star_eq,ht.star_eq,mul_assoc]

private theorem fixed_diagonals (S : Split A) (C : Coefficients A) (h : Placed S C) (s : ℝ) :
    Commute S.E (C.diagonalAt s) ∧ IsSelfAdjoint (C.diagonalAt s) ∧
    compress S.F S.F (C.diagonalAt s)=s^2 • C.U+s^3 • C.V ∧
    compress S.P S.P (C.diagonalAt s)=s^2 • (S.P*C.M*S.P)+s^3 • (S.P*C.N*S.P) := by
  have re : Rect S.E S.E S.E := ⟨S.eP.isIdempotentElem.eq,S.eP.isIdempotentElem.eq⟩
  have rf : Rect S.F S.F S.F := ⟨S.fP.isIdempotentElem.eq,S.fP.isIdempotentElem.eq⟩
  have rp : Rect S.E S.E S.P := ⟨S.ep,S.pe⟩
  have e (x : A) (q : Rect S.E S.E x) : Commute S.E x := q.left.trans q.right.symm
  have f (x : A) (q : Rect S.F S.F x) : Commute S.E x := (re.zero_of_mismatch q S.ef).trans (q.zero_of_mismatch re S.fe).symm
  refine ⟨((e _ h.m).add_right (f _ h.u)).smul_right _ |>.add_right (((e _ h.n).add_right (f _ h.v)).smul_right _),
    ((IsSelfAdjoint.all _).smul (h.sm.add h.su)).add ((IsSelfAdjoint.all _).smul (h.sn.add h.sv)),?_,?_⟩
  · simp only [Coefficients.diagonalAt,map_add,map_smul,compress,LinearMap.coe_mk,AddHom.coe_mk,
      rf.zero_of_mismatch h.m S.fe, rf.zero_of_mismatch h.n S.fe, h.u.left,h.v.left,h.u.right,h.v.right,zero_mul,zero_add]
  · simp only [Coefficients.diagonalAt,map_add,map_smul,compress,LinearMap.coe_mk,AddHom.coe_mk,
      rp.zero_of_mismatch h.u S.ef,rp.zero_of_mismatch h.v S.ef,zero_mul,add_zero]

/-- Shorthand for the explicit J and K coefficients. -/
def J₂ (τ : A →ₗ[ℝ] ℝ) (S : Split A) (g k : A) (C : Coefficients A) := τ C.U+τ (S.P*gram₀ g C.L + S.B*gram₀ k C.L)
def J₃ (τ : A →ₗ[ℝ] ℝ) (S : Split A) (g k : A) (C : Coefficients A) := τ C.V+τ (S.P*gram₁ g C.L C.Z + S.B*gram₁ k C.L C.Z)
def K₂ (S : Split A) (g : A) (C : Coefficients A) := S.P*(C.M-gram₀ g C.L)*S.P
def K₃ (S : Split A) (g : A) (C : Coefficients A) := S.P*(C.N-gram₁ g C.L C.Z)*S.P

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Quartic remainder for the third-order trace formula, specialized to the
orders of the couplings and diagonal terms in the six-row pencil. -/
theorem coefficient_trace (M : VonNeumannAlgebra V) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (unit : τ 1=1)
    (tr : ∀ x y, τ (x*y)=τ (y*x)) (S : Split M.toStarSubalgebra) (Y : M.toStarSubalgebra) (sy : IsSelfAdjoint Y) (hy : Rect S.F S.F Y)
    (C : Coefficients M.toStarSubalgebra) (placed : Placed S C) {d r s m : ℝ} (d0 : 0<d) (d1 : d≤1) (r0 : 0<r)
    (s0 : 0≤s) (s1 : s≤1) (lo : d • S.F≤Y) (bound : CoeffBounds C m) (smallD : eBound d m*s^2≤d/2) (smallR : eBound d m*s^2≤r/2) :
    let ρ := realPartTrace τ.toLinearMap
    let g := cornerInverse S.F Y; let k := cornerInverse S.F (Y+r • S.F)
    let L := Y-r • S.B+C.diagonalAt s+(C.offAt s+star (C.offAt s))
    |ρ L⁺ - (ρ Y+s^2*J₂ ρ S g k C+s^3*J₃ ρ S g k C+s^2*ρ (K₂ S g C+s • K₃ S g C)⁺)| ≤
      (fourthBound d r m + 3*d⁻¹*m^2)*s^4 := by
  let ρ := realPartTrace τ.toLinearMap
  let g := cornerInverse S.F Y; let k := cornerInverse S.F (Y+r • S.F)
  let Z := C.offAt s; let D := C.diagonalAt s
  have gspec := cornerInverse_spec S.F Y S.fP sy hy.left d0 d1 lo
  have kspec := cornerInverse_spec S.F (Y+r • S.F) S.fP (sy.add ((IsSelfAdjoint.all _).smul S.fP.isSelfAdjoint))
    (by rw [mul_add,hy.left,mul_smul_comm,S.fP.isIdempotentElem.eq]) d0 d1 (lo.trans (le_add_of_nonneg_right (smul_nonneg r0.le S.fP.nonneg)))
  have zrect : Rect S.F S.E Z := (placed.l.smul _).add (placed.z.smul _)
  obtain ⟨com,self,ff,pp⟩ := fixed_diagonals S C placed s
  obtain ⟨db,zb⟩ := bound.at_scale s0 s1
  have approx := three_block_trace M τ unit tr S Y Z D sy hy zrect self com d r s m d0 d1 r0 s0 s1 bound.nonneg lo zb db smallD smallR
  have m0 := bound.nonneg
  have w0 : ‖C.Z‖≤m := by linarith only [bound.off,norm_nonneg C.L]
  have boundG (u : M.toStarSubalgebra) (ub : ‖u‖≤d⁻¹) : ‖gram₀ u C.Z‖≤d⁻¹*m^2 := by
    have hi := (norm_mul_le (star C.Z) u).trans (mul_le_mul ((norm_star C.Z).le.trans w0) ub (norm_nonneg _) bound.nonneg)
    exact (norm_mul_le ..).trans ((mul_le_mul hi w0 (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have bG := boundG g gspec.bound; have bK := boundG k kspec.bound
  have traceBound (a : M.toStarSubalgebra) : |ρ a|≤‖a‖ := (Complex.abs_re_le_norm _).trans
    ((TracialUltrapower.norm_trace_le_traceTwoNorm τ unit a).trans (TracialUltrapower.traceTwoNorm_le τ unit a))
  let R := S.P*gram₀ g C.Z+S.B*gram₀ k C.Z
  have nb : |ρ R|≤2*d⁻¹*m^2 := (traceBound R).trans ((norm_add_le ..).trans (by
    have p := (norm_mul_le S.P (gram₀ g C.Z)).trans (by simpa only [one_mul] using mul_le_mul (IsStarProjection.norm_le _ S.pP) bG (norm_nonneg _) zero_le_one)
    have b := (norm_mul_le S.B (gram₀ k C.Z)).trans (by simpa only [one_mul] using mul_le_mul (IsStarProjection.norm_le _ S.bP) bK (norm_nonneg _) zero_le_one)
    linarith only [p,b]))
  let B := S.P*gram₀ g C.Z*S.P
  have bn : ‖B‖≤d⁻¹*m^2 := (norm_mul_le ..).trans (by
    apply (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _)).trans
    calc ‖S.P‖*‖gram₀ g C.Z‖*‖S.P‖ ≤ (1*(d⁻¹*m^2))*1 := by gcongr <;> exact IsStarProjection.norm_le _ S.pP
         _ = _ := by ring)
  let K := K₂ S g C+s • K₃ S g C
  have ksa : IsSelfAdjoint K := (sand_sa _ _ S.pP.isSelfAdjoint (placed.sm.sub (gram_sa gspec.positive.isSelfAdjoint _))).add
    ((IsSelfAdjoint.all s).smul (sand_sa _ _ S.pP.isSelfAdjoint (placed.sn.sub (gram1_sa gspec.positive.isSelfAdjoint _ _))))
  have sb := sand_sa S.P (gram₀ g C.Z) S.pP.isSelfAdjoint (gram_sa gspec.positive.isSelfAdjoint _)
  change S.P*D*S.P = _ at pp
  have horiz : S.P*D*S.P-S.P*star Z*g*Z*S.P = s^2 • K - s^4 • B := by
    rw [show S.P*star Z*g*Z*S.P = S.P*gram₀ g Z*S.P by dsimp only [gram₀]; simp only [mul_assoc],pp,show gram₀ g Z=_ from gram_expand g C.L C.Z s]
    simp only [K,K₂,K₃,B,mul_add,mul_sub,add_mul,sub_mul,mul_smul_comm,smul_mul_assoc]; module
  have high : ρ (Y+S.F*D*S.F)+ρ (S.P*star Z*g*Z + S.B*star Z*k*Z) =
      ρ Y+s^2*J₂ ρ S g k C+s^3*J₃ ρ S g k C+s^4*ρ R := by
    change S.F*D*S.F=_ at ff
    rw [ff,show S.P*star Z*g*Z=S.P*gram₀ g Z by simp only [gram₀,mul_assoc],show S.B*star Z*k*Z=S.B*gram₀ k Z by simp only [gram₀,mul_assoc],
      show gram₀ g Z=_ from gram_expand g C.L C.Z s,show gram₀ k Z=_ from gram_expand k C.L C.Z s]
    simp only [J₂,J₃,R,mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul]; ring
  have lip := TracialPositivePart.positive_part_trace_lipschitz M τ tr (s^2 • K - s^4 • B) (s^2 • K)
    (((IsSelfAdjoint.all _).smul ksa).sub ((IsSelfAdjoint.all _).smul sb)) ((IsSelfAdjoint.all _).smul ksa)
  rw [sub_sub_cancel_left,unit,Complex.one_re,one_mul,norm_neg,norm_smul,Real.norm_of_nonneg (pow_nonneg s0 4)] at lip
  change |ρ (s^2 • K-s^4 • B)⁺-ρ (s^2 • K)⁺| ≤ _ at lip
  rw [CFC.posPart_smul_of_nonneg (sq_nonneg s),map_smul,smul_eq_mul] at lip
  change |ρ _ - (ρ (Y+S.F*D*S.F)+ρ (S.P*star Z*g*Z+S.B*star Z*k*Z)+ρ (S.P*D*S.P-S.P*star Z*g*Z*S.P)⁺)| ≤ _ at approx
  rw [high,horiz] at approx
  dsimp only
  change |ρ _ - (ρ Y+s^2*J₂ ρ S g k C+s^3*J₃ ρ S g k C+s^2*ρ K⁺)| ≤ _
  have hR := mul_le_mul_of_nonneg_left (abs_le.mp nb).2 (pow_nonneg s0 4)
  have hR' := mul_le_mul_of_nonneg_left (abs_le.mp nb).1 (pow_nonneg s0 4)
  have hB := mul_le_mul_of_nonneg_left bn (pow_nonneg s0 4)
  apply abs_le.mpr; constructor <;> linarith only [(abs_le.mp approx).1,(abs_le.mp approx).2,hR,hR',hB,(abs_le.mp lip).1,(abs_le.mp lip).2]

end SynchronousBinary.Six.Front
