import SynchronousBinary.Six.Analysis.SixNormalizedInterval

/-! Positive-part trace stability for rectangular path windows. The trace
mass is the number of sites, not the ambient matrix dimension or period.
Both a given finite tracial model and genuine finite matrices use this bound. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.BlockTrace
open Finset Matrix MatrixAnalysis MatrixSpectral Real
open scoped Real CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma trace_lipschitz (ρ : A →ₚ[ℂ] ℂ) (tr : ∀ a b,ρ (a*b)=ρ (b*a)) (x y : A) (sx : IsSelfAdjoint x) (sy : IsSelfAdjoint y) :
    |(ρ x⁺).re-(ρ y⁺).re|≤(ρ 1).re*‖x-y‖ := by
  obtain ⟨M,σ,φ,mass,cyc,_,_,_,_,pres,_,_⟩ := TracialGNS.exists_normal_finite_vonNeumann_extension ρ tr
  have e := TracialPositivePart.positive_part_trace_lipschitz M σ cyc (φ x) (φ y) (sx.map φ) (sy.map φ)
  rw [←show φ x⁺=(φ x)⁺ from pos_natural φ.toNonUnitalStarAlgHom x sx,←show φ y⁺=(φ y)⁺ from pos_natural φ.toNonUnitalStarAlgHom y sy,pres,pres,mass,←map_sub] at e
  have positive : 0≤(ρ 1).re := (Complex.nonneg_iff.mp (ρ.map_nonneg zero_le_one)).1
  exact e.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (NonUnitalStarAlgHom.nnnorm_apply_le φ (x-y))) positive)

lemma interval_trace (τ : A →ₚ[ℂ] ℂ) (cyc : ∀ x y,τ (x*y)=τ (y*x)) (one : τ 1=1) {n : ℕ} [NeZero n]
    (s : Fin n→SiteData (1:A)) (d θ c μ ν : ℝ) (cp : 0<c) (mu : 0≤μ) (nu : 0≤ν)
    (bits : ∀ i t,(s i).bit t=0 ∨ (s i).bit t=1)
    (massErr : ∀ i j,|Coefficient.mass ((s i).x j)/c-1|≤μ) (edgeErr : ∀ i j,|Coefficient.edge ((s i).x j) d/c-1|≤ν) :
    |arrayScore (realPartTrace τ.toLinearMap) (weighted s d θ)/c-arrayScore (realPartTrace τ.toLinearMap) (constantPath s θ)|≤n*(2*μ+2*ν) := by
  let Φ : Matrix (Fin n) (Fin n) A ≃⋆ₐ[ℂ] Block (Fin n) A := CStarMatrix.ofMatrixStarAlgEquiv
  let ρ := representedTrace Φ τ; let X := Φ (weighted s d θ); let Y := Φ (constantPath s θ)
  have laws := representedTrace_properties Φ τ one cyc
  have sa : IsSelfAdjoint X := (path_selfAdjoint (e:=(1:A)) (show IsSelfAdjoint (1:A) from star_one _) s d (-1) 0 (2*cos θ) (-(2*cos θ))).map Φ.toStarAlgHom
  have ss : IsSelfAdjoint Y := by
    let P := Matrix.diagonal fun i=>(s i).keep; let U := upper fun _ : Fin n=>(1:A)
    have ps : star P=P := by change (Matrix.diagonal _)ᴴ=_; rw [Matrix.diagonal_conjTranspose]; congr 1; funext i; exact ((s i).keep_eq (bits i)).isSelfAdjoint.star_eq
    have mid : IsSelfAdjoint ((-2*cos θ) • (1:Matrix (Fin n) (Fin n) A)+(U+star U)) := ((IsSelfAdjoint.all _).smul (show IsSelfAdjoint (1:Matrix (Fin n) (Fin n) A) from star_one _)).add (by simp only [IsSelfAdjoint,star_add,star_star,add_comm])
    have v : IsSelfAdjoint (P*((-2*cos θ) • 1+(U+star U))*P) := by rw [IsSelfAdjoint,star_mul,star_mul,ps,mid.star_eq,mul_assoc]
    exact v.map Φ.toStarAlgHom
  have norm := normalized_interval s d θ c μ ν cp mu nu bits massErr edgeErr
  have e := trace_lipschitz ρ laws.2 (c⁻¹ • X) Y ((IsSelfAdjoint.all _).smul sa) ss
  have val (v : Matrix (Fin n) (Fin n) A) : arrayScore (realPartTrace τ.toLinearMap) v=(ρ (Φ v)⁺).re := by change (∑ i,(τ (Φ.symm (Φ v)⁺ i i)).re)=(∑ i,τ (Φ.symm (Φ v)⁺ i i)).re; rw [Complex.re_sum]
  rw [CFC.posPart_smul_of_nonneg (inv_nonneg.mpr cp.le),←Complex.coe_smul,map_smul,smul_eq_mul,Complex.re_ofReal_mul,laws.1] at e
  simp only [Fintype.card_fin,Complex.natCast_re] at e
  rw [val,val,div_eq_inv_mul]; exact e.trans (mul_le_mul_of_nonneg_left norm (Nat.cast_nonneg _))

def matrixState (d : ℕ) : CMatrix d →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ ((d:ℂ)⁻¹ • Matrix.traceLinearMap (Fin d) ℂ ℂ) (by intro x hx; change 0≤(d:ℂ)⁻¹*x.trace; rw [←div_eq_inv_mul]; exact normalizedTrace_nonneg x hx)
lemma matrixState_val (d : ℕ) (x : CMatrix d) : matrixState d x=normalizedTrace x := by change (d:ℂ)⁻¹*x.trace=x.trace/d; rw [div_eq_inv_mul]
lemma matrixState_one (d : ℕ) (hd : 0<d) : matrixState d 1=1 := by rw [matrixState_val]; simp [normalizedTrace,hd.ne']
lemma matrixState_cyclic (d : ℕ) (a b : CMatrix d) : matrixState d (a*b)=matrixState d (b*a) := by simp only [matrixState_val,normalizedTrace,Matrix.trace_mul_comm a b]
lemma matrixState_real (d : ℕ) : realPartTrace (matrixState d).toLinearMap=mTrace d := by ext x; rw [mTrace_norm]; exact congrArg Complex.re (matrixState_val d x)

end SynchronousBinary.Six.Path.BlockTrace
