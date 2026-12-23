import SynchronousBinary.Six.Analysis.SixRecedingGreen

/-! A single finite-wall integrand in the fixed deleted coordinates, its
free limit and a common integrable majorant. The trace is multiplied by the
number of deleted *copies*, never by the number of sites of the path. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.BlockTrace
open Finset Matrix Real Filter Set MeasureTheory LogTrace WallRemoval Dispersion
open scoped Real Topology CStarAlgebra ComplexOrder Ring Classical
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
variable {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] {I : K→Type} [∀ k,Fintype (I k)]
variable (τ : A →L[ℝ] ℝ) (F : ∀ k,Resolution (I k) A)

def finiteIntegrand {m : ℕ} (site : ∀ k,I k→Fin m) (θ y : ℝ) :=
  determinant (amp τ K) (((y:ℂ)*Complex.I) • block (rowProduct (inverse m θ y) F site))
def freeIntegrand (offset : ∀ k,I k→ℤ) (θ y : ℝ) :=
  determinant (amp τ K) (((y:ℂ)*Complex.I) • block (relativeRows (zeta θ y) F offset))

/-- Both the finite trace difference and an integrable bound as actual
identities/inequalities over the same finite input PVMs. -/
theorem finite_integrand_spec {m : ℕ} [NeZero m] (site : ∀ k,I k→Fin m) (disj : ∀ k l,k≠l → ∀ i j,site k i≠site l j)
    (mono : Monotone τ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) (herm : ∀ a,τ (star a)=τ a) (one : τ 1=1) (θ : ℝ) {y : ℝ} (yp : 0<y) :
    let p := block (delProj F site); let h := free A m θ; let μ := amp τ (Fin m)
    finiteIntegrand τ F site θ y=determinant μ (shift (remove p h) y)-determinant μ (shift h y) ∧
      |finiteIntegrand τ F site θ y|≤(Fintype.card K:ℝ)*(2*Potential.scalar 4 y) := by
  let V := columns F site; let iso := columns_iso F site disj; let p := block (V*Vᴴ); let h := free A m θ
  let Q := rectFold V iso; let μ := amp τ (Fin m); let σ := amp τ K
  have pr := rect_proj V iso; have sa : IsSelfAdjoint h := (free_sa _ _).map (scalarAmp A m)
  have pres (b) : μ (Q.embed b)=σ b := rect_trace τ cyc V iso b
  have hp : μ p=σ 1 := (congrArg μ Q.unit).symm.trans (pres 1)
  have b := Q.scaled_bound pr μ σ (amp_mono τ mono) (amp_cyclic τ cyc) pres h sa yp (norm_free m θ)
  have row : Q.scaled h y=((y:ℂ)*Complex.I) • block (rowProduct (inverse m θ y) F site) := by rw [LogTrace.Folding.scaled,show Q.project (shift h y)⁻¹ʳ=_ from actual_rows F site iso θ yp]
  have d := deletion μ (amp_cyclic τ cyc) (amp_hermitian τ herm) pr sa yp; change _=log y*μ p+determinant μ (compressed p h y) at d; rw [hp,b.1,row] at d; rw [row,show σ 1=Fintype.card K from amp_one τ one] at b
  change _=determinant μ (shift (remove p h) y)-determinant μ (shift h y) ∧ _; exact ⟨by dsimp only [finiteIntegrand]; linarith only [d],b.2⟩

theorem finite_integrable {m : ℕ} [NeZero m] (site : ∀ k,I k→Fin m) (disj : ∀ k l,k≠l → ∀ i j,site k i≠site l j)
    (mono : Monotone τ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) (herm : ∀ a,τ (star a)=τ a) (one : τ 1=1) (θ : ℝ) :
    IntegrableOn (fun y=>finiteIntegrand τ F site θ y) (Ioi 0) := by
  let V := columns F site; let p := block (V*Vᴴ); let h := free A m θ; let μ := amp τ (Fin m)
  have pr := rect_proj V (columns_iso F site disj); have sh : IsSelfAdjoint h := (free_sa m θ).map (scalarAmp A m)
  have left := μ.integrable_comp (Potential.operator_integral (remove p h) (remove_sa p h pr sh)).1
  have right := μ.integrable_comp (Potential.operator_integral h sh).1
  apply (left.sub right).congr; filter_upwards [ae_restrict_mem measurableSet_Ioi] with y yp
  have d := (finite_integrand_spec τ F site disj mono cyc herm one θ (mem_Ioi.mp yp)).1
  rw [d]; change μ (Potential.operator (remove p h) y)-μ (Potential.operator h y)=determinant μ (shift (remove p h) y)-determinant μ (shift h y)
  rw [shift_formula μ _ (remove_sa p h pr sh) yp,shift_formula μ h sh yp]; ring

theorem single_point_error {m : ℕ} [NeZero m] (site : ∀ k,I k→Fin m) (disj : ∀ k l,k≠l → ∀ i j,site k i≠site l j)
    (offset : ∀ k,I k→ℤ) (origin : ℤ) (coords : ∀ k i,((site k i).val:ℤ)=origin+offset k i)
    (cyc : ∀ a b,τ (a*b)=τ (b*a)) (herm : ∀ a,τ (star a)=τ a) (nt : ∀ a,|τ a|≤‖a‖) {θ y : ℝ} (h0 : 0<θ) (hπ : θ<π/2) (yp : 0<y) :
    let r := y^2/(y^2+4^2); let D := y*rowBound (zeta θ y) y site
    r⁻¹*D≤1/2 → |freeIntegrand τ F offset θ y-finiteIntegrand τ F site θ y|≤2*(Fintype.card K)*r⁻¹*D := by
  let r := y^2/(y^2+4^2); have rp : 0<r := by dsimp [r]; positivity
  let z := zeta θ y; let c := (y:ℂ)*Complex.I; let V := columns F site; let iso := columns_iso F site disj; let Q := rectFold V iso
  let h := free A m θ; let X := Q.scaled h y; let Y := c • block (relativeRows z F offset)
  have x : X=c • block (rowProduct (inverse m θ y) F site) := by rw [show X=c • Q.project (shift h y)⁻¹ʳ from rfl,show Q.project (shift h y)⁻¹ʳ=_ from actual_rows F site iso θ yp]
  have d : ‖Y-X‖≤y*rowBound z y site := by
    rw [x,show Y=c • block (relativeRows z F offset) from rfl,←smul_sub,norm_smul,show ‖c‖=y by simp [c,abs_of_pos yp],norm_sub_rev]; apply mul_le_mul_of_nonneg_left _ yp.le
    obtain ⟨nz,small,disp⟩ := zeta_spec h0 hπ yp; exact rows_bound yp z nz small disp F site offset origin coords
  have acc := Q.scaled_accretive (rect_proj V iso) h ((free_sa m θ).map (scalarAmp A m)) yp (norm_free m θ)
  change r⁻¹*(y*rowBound z y site)≤1/2 → _; intro small; have b := determinant_perturbation (amp τ K) (amp_cyclic τ cyc) (amp_hermitian τ herm) (C:=(Fintype.card K:ℝ)) (by positivity) (amp_bound τ nt) rp X Y acc ((mul_le_mul_of_nonneg_left d (inv_nonneg.mpr rp.le)).trans small)
  rw [x] at b; exact b.trans (mul_le_mul_of_nonneg_left (x ▸ d) (by positivity))

end SynchronousBinary.Six.Path.BlockTrace
