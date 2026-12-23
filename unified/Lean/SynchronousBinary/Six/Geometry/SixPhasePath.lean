import SynchronousBinary.Six.Analysis.SixMixedShift

/-! Under the phase decomposition the mixed traces of both resolvents vanish,
so the sixth test compares the positive-part trace of a genuinely compressed
path operator. The phase hypothesis is *not* derived from clock coding here. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open Matrix MatrixAnalysis Filter
open scoped CStarAlgebra ComplexOrder
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {M : VonNeumannAlgebra V} {σ : M.toStarSubalgebra →ₚ[ℂ] ℂ} {γ r d α : ℝ}
namespace Geometry
variable (G : Geometry M σ γ r d α)
lemma phase_reading {J : Type*} [Fintype J] (ph : G.Phases J) (tr : ∀ x y,σ (x*y)=σ (y*x)) (d0 : 0<d) (d1 : d≤1) (r0 : 0≤r) (v u a b c : ℝ) :
    G.pathReading v u a b c=G.trace (G.pathPencil (v*u) a b c)⁺ := by
  let τ := G.trace
  have cyc (x y) : τ (x*y)=τ (y*x) := congrArg Complex.re (tr x y)
  have kill (Z H : M.toStarSubalgebra) (ez : G.S.E*Z=Z) (cz : ∀ i,Commute (ph.q i) Z) (cut : ∀ i,ph.q i*H*ph.q i=0) : τ (Z*H)=0 := by
    calc _ = τ ((∑ i,ph.q i)*(Z*H)) := by rw [ph.sum,←mul_assoc,ez]
         _ = ∑ i,τ (ph.q i*(Z*H)) := by rw [Finset.sum_mul,map_sum]
         _ = _ := Finset.sum_eq_zero (fun i _ => by
           let q := ph.q i
           have pair : τ (q*(Z*H)*q)=τ (q*(Z*H)) := by rw [cyc _ q,←mul_assoc,(ph.proj i).isIdempotentElem.eq]
           rw [←pair]; change τ ((ph.q i*(Z*H))*ph.q i)=0
           rw [←mul_assoc (ph.q i) Z H,(cz i).eq,mul_assoc Z,mul_assoc Z,cut, mul_zero,map_zero])
  have ce (i) : Commute (ph.q i) G.S.E := ((ph.proj i).le_iff_mul_eq_left G.S.eP).mp (ph.le i) |>.trans (((ph.proj i).le_iff_mul_eq_right G.S.eP).mp (ph.le i)).symm
  have pp : τ (G.S.P*G.mix G.yi)=0 := kill _ _ G.S.ep (fun i=>(ce i).sub_right (ph.bit i))
    (G.mixed_no_loop ph d0 d1 0 (i := G.di) (by simpa using G.dInv d0 d1) (by simpa using G.yInv d0 d1))
  have dk := cornerInverse_spec G.S.E (G.D+r • G.S.E) G.S.eP (G.dp.isSelfAdjoint.add ((IsSelfAdjoint.all r).smul G.S.eP.isSelfAdjoint))
    (by rw [mul_add,G.dr.left,mul_smul_comm,G.S.eP.isIdempotentElem.eq]) d0 d1 (G.dl.trans (le_add_of_nonneg_right (smul_nonneg r0 G.S.eP.nonneg)))
  have bb : τ (G.S.B*G.mix G.yk)=0 := kill _ _ G.S.eb ph.bit (G.mixed_no_loop ph d0 d1 r dk (G.yShiftInv d0 d1 r0))
  change (v*u)*τ (G.S.P*G.mix G.yi+G.S.B*G.mix G.yk)+_= _; rw [map_add,pp,bb,add_zero,mul_zero,zero_add]
end Geometry

variable {I : Type} [Fintype I] [DecidableEq I] {N A : FiniteModel} {v u a b c : ℝ}
variable {φ : Matrix (Site I) (Site I) (Coeff N) →⋆ₐ[ℂ] Coeff A} {π : Option I ≃ Option I} {x : I → Coeff N} {bit : Option I → Coeff N}

/-- Direct source-to-matrix comparison. In addition to exact measurements and
digit commutation, the very same tuple compares the doubly compressed positive
parts whenever its phases (and those of the source) have been identified. -/
theorem SourceClock.phase_path_comparison (S : SourceClock φ π x bit γ r d) (eq : qa (Fin 6)=qc (Fin 6))
    (ht : ∀ z,(A.trace (φ z)).re=ampTrace N.trace z) (hp : ∀ i,0≤x i) (hs : ∀ i,(spectrum ℝ (x i)).Finite) (bp : ∀ i,IsStarProjection (bit i))
    (cm : ∀ o,Commute (level x o) (bit o)) (hg : 1<γ) (hr : 0<r) (r1 : r<1) (d0 : 0<d) (d1 : d<1) (rng : ∀ i s,s∈spectrum ℝ (x i) → d≤s ∧ s≤1)
    (rec : ∀ o,level x (π.symm o)=γ • level x o-r • bit o) (v0 : 0<v) (v1 : v<1) (half : v≠1/2) (choice : u*d= -(v*(1-v))*γ⁻¹) (a b c : ℝ) :
    ∃ (k : ℕ → ℕ) (hk : ∀ n,0<k n) (U : Ultrafilter ℕ), (U : Filter ℕ)≤atTop ∧
      ∃ G : Geometry (matrixVonNeumannAlgebra k hk U) (matrixFinitePositiveTrace k hk U) γ r d (Fintype.card (Site I):ℝ)⁻¹,
        Rows.Observed S.G G ∧ Commute G.D G.S.B ∧ S.G.pathReading v u a b c≤G.pathReading v u a b c ∧
        ∀ {J J' : Type} [Fintype J] [Fintype J'], S.G.Phases J → G.Phases J' →
          S.G.trace (S.G.pathPencil (v*u) a b c)⁺≤G.trace (G.pathPencil (v*u) a b c)⁺ := by
  let κ := γ*c/(1-2*v)
  have nz : 1-2*v≠0 := fun h=>half (by linarith)
  have cc : c=κ*(1-2*v)*γ⁻¹ := by dsimp [κ]; rw [div_mul_cancel₀ _ nz,mul_comm γ c,mul_assoc,mul_inv_cancel₀ (by linarith : γ≠0),mul_one]
  obtain ⟨k,hk,U,free,G,ob,comm,cmp⟩ := S.commuting_comparison (κ := κ) (a := a) (b := b) eq ht hp hs bp cm hg hr r1 d0 d1 rng rec v0 v1 choice
  have tr (x y) := matrixFiniteTrace_mul_comm k hk U x y
  have ft (x) := (matrixFiniteTrace_faithful k hk U x).mp
  have pc := ob.path_comparison A.normalized (matrixFiniteTrace_one k hk U) A.cyclic tr A.faithful ft hg hr d0 d1.le (S.digit_commutes cm) comm v u κ a b c cc cmp
  refine ⟨k,hk,U,free,G,ob,comm,pc,?_⟩
  intro J J' _ _ ph ph'; rwa [←S.G.phase_reading ph A.cyclic d0 d1.le hr.le,←G.phase_reading ph' tr d0 d1.le hr.le]

end SynchronousBinary.Six.Front
