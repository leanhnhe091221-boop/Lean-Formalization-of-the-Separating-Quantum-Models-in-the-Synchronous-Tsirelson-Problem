import SynchronousBinary.SpectralSylvesterDefinitions
import SynchronousBinary.UnitaryConjugationDefinitions
import SynchronousBinary

/-! Implementations of the independently stored Comparator interfaces. -/
namespace PaperChecks
open SynchronousBinary

theorem reconstruction {ι : Type*} (p : Table ι) (hp : SynchronousTable p) :
    binaryTable (tableMoments p) = p := by exact binaryTable_reconstruct p hp

theorem moments_admissible {ι : Type*} (p : Table ι) (hp : SynchronousTable p) :
    Admissible (tableMoments p) := by exact admissible_tableMoments p hp

theorem table_normalized {ι : Type*} (m : Moments ι) (i j : ι) :
    binaryTable m i j false false + binaryTable m i j false true +
      binaryTable m i j true false + binaryTable m i j true true = 1 := by exact binaryTable_normalized m i j

theorem table_affine {ι : Type*} (m n : Moments ι) (t : ℝ) (i j : ι) (a b : Bool) :
    binaryTable (fun i j => t*m i j+(1-t)*n i j) i j a b =
      t*binaryTable m i j a b+(1-t)*binaryTable n i j a b := by exact binaryTable_affine m n t i j a b

theorem table_error {ι : Type*} (m n : Moments ι) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ i j, |m i j-n i j| ≤ ε) (i j : ι) (a b : Bool) :
    |binaryTable m i j a b-binaryTable n i j a b| ≤ 3*ε := by exact binaryTable_error m n ε hε h i j a b

theorem matrix_table {ι : Type*} (m : Moments ι) (hm : MatrixRealizable m) :
    SynchronousTable (binaryTable m) := by exact matrixRealizable_synchronous m hm

theorem limiting_table {ι : Type*} (m : Moments ι) (hm : MatrixApproximable m) :
    SynchronousTable (binaryTable m) := by exact matrixApproximable_synchronous m hm

theorem approximation_equivalence {ι : Type*} (m : Moments ι) :
    MatrixApproximable m ↔
      ∀ ε : ℝ, 0 < ε → ∃ m' : Moments ι, MatrixRealizable m' ∧
        ∀ i j a b, |binaryTable m i j a b-binaryTable m' i j a b| < ε := by exact binaryTable_approximation_iff m

theorem duplication {ι κ : Type*} (m : Moments ι) (f : κ → ι) (g : ι → κ)
    (hfg : ∀ i, f (g i) = i) :
    MatrixApproximable (fun i j => m (f i) (f j)) ↔ MatrixApproximable m := by exact matrixApproximable_retract m f g hfg

theorem complement {A : Type*} [Ring A] (p : A) (hp : p*p=p) :
    (1-p)*(1-p)=1-p := by exact complement_idempotent p hp

theorem halmos_anticommute {A : Type*} [Ring A] (p q : A)
    (hp : p*p=p) (hq : q*q=q) :
    (p+q-1)*(p-q)=-(p-q)*(p+q-1) := by exact difference_anticommute p q hp hq

theorem halmos_square {A : Type*} [Ring A] (p q : A)
    (hp : p*p=p) (hq : q*q=q) :
    (p+q-1)*(p+q-1)=1-(p-q)*(p-q) := by exact difference_square p q hp hq

theorem corner_pairing {A : Type*} [Ring A] (τ : A →+ ℝ)
    (hτ : ∀ a b, τ (a*b)=τ (b*a)) (g e f : A) (hg : g*g=g) :
    τ ((g*e*g)*(g*f*g))=τ (e*g*f*g) := by exact corner_product_trace τ hτ g e f hg

theorem naimark_projection {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℂ)
    (hL : L.conjTranspose*L=1) : IsMatrixProjection (L*L.conjTranspose) := by exact isometry_range_projection L hL

theorem scalar_rounding (s : ℝ) (hs : 0 ≤ s) :
    |s-(if s < 1/2 then 0 else 1)| ≤ 2*|s*s-s| := by exact SynchronousBinary.scalar_rounding s hs

theorem coefficient_error {ι : Type*} [Fintype ι]
    (w v mass : ι → ℝ) (η : ℝ)
    (hm : ∀ i, 0 ≤ mass i) (hs : ∑ i, mass i = 1)
    (he : ∀ i, |w i-v i| ≤ η) :
    |(∑ i, w i*mass i)-(∑ i, v i*mass i)| ≤ η := by exact weighted_error w v mass η hm hs he

theorem positive_parameter (gap bound radius : ℝ)
    (hg : 0 < gap) (hb : 0 ≤ bound) (hr : 0 < radius) :
    ∃ t : ℝ, 0 < t ∧ t < radius ∧ bound*t < gap := by exact small_positive_parameter gap bound radius hg hb hr

theorem central_anticommutator {A : Type*} [Ring A] (x y z : A)
    (hz : z*z=0) (hs : (x*y+y*x)+(x*z+z*x)+(y*z+z*y)=0) :
    z*(x*y+y*x)=(x*y+y*x)*z := by exact anticommutator_commutes_third x y z hz hs

theorem three_letter_relation {A : Type*} [Ring A] (x y z : A)
    (hx : x*x=0) (hy : y*y=0) (hz : z*z=0) (hs : (x+y+z)*(x+y+z)=0) :
    (x*y+y*x)+(x*z+z*x)+(y*z+z*y)=0 := by exact three_anticommutators x y z hx hy hz hs

theorem sum_square_count (k : ℕ) :
    6*(∑ j ∈ Finset.range (k+1), (j+1)^2)=(k+1)*(k+2)*(2*k+3) := by exact sum_square_bound k

theorem clock_digit (r x y : ℝ) (digit : Bool)
    (hr : 1 < r) (hy : 0 < y) (hy' : y ≤ 1)
    (h : y=2*x-r*(if digit then 1 else 0)) :
    (digit=true ↔ (1:ℝ)/2 < x) := by exact clock_digit_cutoff r x y digit hr hy hy' h

theorem clock_predecessor (r x : ℝ) (digit : Bool)
    (hr : 1 < r) (hx : x ≤ 1) (h : 1=2*x-r*(if digit then 1 else 0)) :
    digit=false := by exact clock_endpoint_predecessor r x digit hr hx h

theorem clock_projection (c s : ℝ) (h : c*c+s*s=1) :
    (!![c*c, c*s; c*s, s*s] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![c*c, c*s; c*s, s*s] = !![c*c, c*s; c*s, s*s] := by exact clockP_idempotent c s h

open scoped MatrixOrder in
theorem positive_effects_normalization {I : Type*} [Fintype I] [Nonempty I] {d : ℕ}
    (A : I → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i, 0 ≤ A i) (hA1 : ∀ i, A i ≤ 1) :
    ∃ C : I → Matrix (Fin d) (Fin d) ℂ,
      (∀ i, 0 ≤ C i) ∧ (∑ i, C i = 1) ∧ ∀ i,
      Real.sqrt ((∑ a, ∑ b, ‖(C i-A i) a b‖^2) / (d : ℝ)) ≤
        2 * Real.sqrt ((∑ a, ∑ b, ‖((∑ j, A j)-1) a b‖^2) / (d : ℝ)) := by
  obtain ⟨C,hC,hs,he⟩ := MatrixAnalysis.normalize_positive_effects A hA hA1 d
  refine ⟨C,hC,hs,?_⟩
  intro i
  simpa only [MatrixAnalysis.rectHSNorm_eq_hsNorm,
    MatrixAnalysis.hsNorm_eq_sqrt_entries] using he i

open scoped ComplexOrder in
theorem povm_projection_blocks
    {I A : Type*} [Fintype I] [DecidableEq I]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (T : I → A)
    (hT : ∀ j, 0 ≤ T j) (hs : ∑ j, T j=1) :
    ∃ G : Matrix I I A, IsStarProjection G ∧ (∑ j, τ (G j j))=1 ∧
      ∀ j l, τ (star (G j l)*G j l)=τ (T j*T l) ∧
        (Real.sqrt (τ (star (G j l)*G j l)).re)^2=(τ (T j*T l)).re := by
  exact SynchronousBinary.povm_projection_blocks τ hτ htr T hT hs

open scoped ComplexOrder in
theorem projection_blocks_corner_povm
    {I A : Type*} [Fintype I] [DecidableEq I]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (G : Matrix I I A) (hG : IsStarProjection G) (ht : (∑ j, τ (G j j))=1) :
    ∃ C : I → Matrix I I A,
      (∀ j, C j=G*Matrix.single j j 1*G) ∧
      (∀ j, (C j).PosSemidef ∧ G*C j=C j ∧ C j*G=C j) ∧
      (∑ j, C j)=G ∧
      (∀ j l, (∑ i, τ ((C j*C l) i i))=τ (star (G j l)*G j l)) ∧
      (∑ j, ∑ l, (Real.sqrt (τ (star (G j l)*G j l)).re)^2)=1 := by
  exact SynchronousBinary.projection_blocks_corner_povm τ htr G hG ht

theorem povm_moment_compact {I : Type*} [Fintype I] :
    IsCompact {m : Moments I | MatrixPOVMApproximable m} := by
  exact matrixPOVMApproximable_isCompact

theorem povm_moment_convex {I : Type*} [Fintype I] :
    Convex ℝ {m : Moments I | MatrixPOVMApproximable m} := by
  exact matrixPOVMApproximable_convex

theorem povm_symmetric_separator {I : Type*} [Fintype I] [Nonempty I]
    (m : Moments I) (hm : ∀ i j, m i j=m j i) (hnot : ¬ MatrixPOVMApproximable m) :
    ∃ (Q : I → I → ℝ) (β Δ : ℝ), (∀ i j, Q i j=Q j i) ∧ 0<Δ ∧
      (∑ i, ∑ j, Q i j*m i j)=β+Δ ∧
      (∀ x : Moments I, MatrixPOVMApproximable x → (∑ i, ∑ j, Q i j*x i j) ≤ β) ∧
      (∃ x : Moments I, MatrixPOVMApproximable x ∧ (∑ i, ∑ j, Q i j*x i j)=β) ∧
      sSup ((fun x : Moments I => ∑ i, ∑ j, Q i j*x i j) ''
        {x : Moments I | MatrixPOVMApproximable x})=β := by
  exact exists_symmetric_povm_separator m hm hnot

open scoped MatrixOrder in
theorem positive_matrix_rounding {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : 0 ≤ A) :
    ∃ P : Matrix (Fin d) (Fin d) ℂ, IsStarProjection P ∧
      Real.sqrt ((∑ i, ∑ j, ‖(P-A) i j‖^2)/(d:ℝ)) ≤
        2*Real.sqrt ((∑ i, ∑ j, ‖(A*A-A) i j‖^2)/(d:ℝ)) := by
  refine ⟨MatrixAnalysis.matrixHalfProjection A,MatrixAnalysis.matrixHalfProjection_isStarProjection A,?_⟩
  simpa only [MatrixAnalysis.rectHSNorm_eq_hsNorm,MatrixAnalysis.hsNorm_eq_sqrt_entries] using
    MatrixAnalysis.positive_matrix_projection_rounding d hA

open scoped MatrixOrder in
theorem positive_contractions_product_bound {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1) :
    ((∑ i, ∑ j, ‖(A*B) i j‖^2)/(d:ℝ)) ≤ (A*B).trace.re/(d:ℝ) := by
  simpa only [MatrixAnalysis.rectHSNorm_sq] using
    MatrixAnalysis.positive_contractions_product_hs_sq d hA hA1 hB hB1

open scoped ComplexOrder in
theorem binary_povm_projection_recovery
    {I A : Type*} [Fintype I] [Nonempty I]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1) (P : I → A) (hP : ∀ i, IsStarProjection (P i))
    (hm : MatrixPOVMApproximable (fun u v =>
      (τ (binaryProjectionEffects P (Fintype.card I : ℝ)⁻¹ u*
        binaryProjectionEffects P (Fintype.card I : ℝ)⁻¹ v)).re)) :
    MatrixApproximable (fun i j => (τ (P i*P j)).re) := by
  exact binaryProjectionEffects_approximable_implies τ hτ P hP hm

open scoped ComplexOrder in
theorem associated_povm_separation
    {I A : Type*} [Fintype I] [Nonempty I]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (P : I → A) (hP : ∀ i, IsStarProjection (P i))
    (hnot : ¬ MatrixApproximable (fun i j => (τ (P i*P j)).re)) :
    let T := binaryProjectionEffects P (Fintype.card I : ℝ)⁻¹
    let W : Moments (I × Bool) := fun u v => (τ (T u*T v)).re
    (∀ u, 0 ≤ T u) ∧ (∑ u, T u)=1 ∧ ¬ MatrixPOVMApproximable W ∧
      ∃ (Q : I × Bool → I × Bool → ℝ) (β Δ : ℝ),
        (∀ u v, Q u v=Q v u) ∧ 0<Δ ∧ (∑ u, ∑ v, Q u v*W u v)=β+Δ ∧
        (∀ x : Moments (I × Bool), MatrixPOVMApproximable x → (∑ u, ∑ v, Q u v*x u v) ≤ β) ∧
        (∃ x : Moments (I × Bool), MatrixPOVMApproximable x ∧ (∑ u, ∑ v, Q u v*x u v)=β) ∧
        sSup ((fun x : Moments (I × Bool) => ∑ u, ∑ v, Q u v*x u v) ''
          {x : Moments (I × Bool) | MatrixPOVMApproximable x})=β := by
  exact associated_povm_strict_separation τ hτ htr P hP hnot

open SynchronousBinary.ClockCoordinates in
theorem clock_kernel_identities {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (π : I ≃ I) :
    IsStarProjection (q x (Equiv.refl I) : Space I H →L[ℂ] Space I H) ∧
    IsStarProjection (q x π : Space I H →L[ℂ] Space I H) ∧
    (∀ u : Space I H, q x (Equiv.refl I) u=0 →
      (∀ i, u (Sum.inr i)=-(Real.sqrt (SynchronousBinary.ClockCoordinates.rho (x i)):ℂ) • u (Sum.inl i)) ∧
      ‖q x π u‖^2=(1/2:ℝ)*∑ i, (1-x i)*‖u (Sum.inl (π i))-u (Sum.inl i)‖^2) ∧
    (1-q x (Equiv.refl I) : Space I H →L[ℂ] Space I H)*horizontal*(1-q x (Equiv.refl I)) =
      (1/2:ℂ) • ((1-q x (Equiv.refl I))*(1+levels x)*(1-q x (Equiv.refl I))) := by
  exact SynchronousBinary.ClockCoordinates.clock_kernel_identities x hx hx1 π

open scoped ComplexOrder in
open Matrix in
theorem clock_partition_coefficients {I J A : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (g : Matrix J J A) (hg : IsStarProjection g) (γ : ℝ) :
    let V : Matrix (I ⊕ I) J A := SynchronousBinary.ClockPartition.columns p x
    let G := SynchronousBinary.ClockPartition.compression p x g
    (∀ j, 0 < SynchronousBinary.ClockPartition.mass p x j) ∧ Vᴴ*V=1 ∧ IsStarProjection G ∧
    (∑ r, τ (G r r))=(∑ j, τ (g j j)) ∧
    (∀ i k,
      let B := (Matrix.single (Sum.inl i) (Sum.inl i) 1 : Matrix (I ⊕ I) (I ⊕ I) A)*
        G*Matrix.single (Sum.inr k) (Sum.inr k) 1
      (∑ r, τ ((Bᴴ*B) r r)).re=
        SynchronousBinary.rho (x k)/(SynchronousBinary.ClockPartition.mass p x (p i)*SynchronousBinary.ClockPartition.mass p x (p k))*
          (Real.sqrt (τ (star (g (p i) (p k))*g (p i) (p k))).re)^2) ∧
    SynchronousBinary.ClockPartition.quadratic τ γ x G=∑ j, ∑ l, SynchronousBinary.ClockPartition.weight p x γ j l*(Real.sqrt (τ (star (g j l)*g j l)).re)^2 := by
  exact SynchronousBinary.ClockPartition.partition_coefficients p hp x hx hx1 τ htr g hg γ

open SynchronousBinary.ClockCoordinates in
theorem clock_interval_estimates {n : ℕ} {J H : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : SynchronousBinary.ClockInterval.Partition n J) (x : Fin (n+1) → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (a b : ℝ) (hb : 0 < b)
    (hstart : ∀ j, 1-x (P.first j) ≤ a)
    (hinterior : ∀ i, i≠P.first (P.label i) → b ≤ 1-x i) :
    let D : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H := SynchronousBinary.ClockSubspace.projection P.label x
    IsStarProjection D ∧
    (∀ u, D u=u → ‖q x (finRotate (n+1)).symm u‖^2 ≤ 2*a*‖u‖^2) ∧
    (∀ u, q x (Equiv.refl _) u=0 →
      ‖u-D u‖^2 ≤ (4*(n+1:ℝ)^2/b)*‖q x (finRotate (n+1)).symm u‖^2) := by
  exact SynchronousBinary.ClockInterval.interval_estimates P x hx hx1 a b hb hstart hinterior

open scoped ComplexOrder in
open SynchronousBinary.ClockCoordinates in
theorem clock_tracial_leakage {n : ℕ} {J H : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : SynchronousBinary.ClockInterval.Partition n J) (x : Fin (n+1) → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (a b : ℝ) (hb : 0 < b) (hstart : ∀ j, 1-x (P.first j) ≤ a)
    (hinterior : ∀ i, i≠P.first (P.label i) → b ≤ 1-x i)
    (S : StarSubalgebra ℂ (Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H))
    (τ : S →ₚ[ℂ] ℂ) (htr : ∀ R T, τ (R*T)=τ (T*R))
    (hfaith : ∀ R, τ (star R*R)=0 → R=0)
    (Q₀ Q₁ D Gstar G : S)
    (hQ₀ : (Q₀ : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=q x (Equiv.refl _))
    (hQ₁ : (Q₁ : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=q x (finRotate (n+1)).symm)
    (hD : (D : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=SynchronousBinary.ClockSubspace.projection P.label x)
    (hGstar : IsStarProjection Gstar) (hG : IsStarProjection G)
    (hsupport : D*Gstar=Gstar) (htrace : τ Gstar=1)
    (hmatch₀ : τ (Q₀*G)=τ (Q₀*Gstar)) (hmatch₁ : τ (Q₁*G)=τ (Q₁*Gstar))
    (hdiag : τ G=τ Gstar) :
    Q₀*G=0 ∧ τ G=1 ∧ 0 ≤ (τ ((1-D)*G)).re ∧
    (τ ((1-D)*G)).re ≤ (4*(n+1:ℝ)^2/b)*(τ (Q₁*G)).re ∧
    (τ (Q₁*G)).re ≤ 2*a ∧ (τ ((1-D)*G)).re ≤ 8*a*(n+1:ℝ)^2/b ∧
    (∀ G' : S, IsStarProjection G' → τ G'=1 → G'*G=D*G →
      (Real.sqrt (τ (star (G-G')*(G-G'))).re)^2=2*(τ ((1-D)*G)).re ∧
      (Real.sqrt (τ (star (G-G')*(G-G'))).re)^2 ≤ 16*a*(n+1:ℝ)^2/b) := by
  exact SynchronousBinary.ClockInterval.matched_projection_leakage P x hx hx1 a b hb hstart hinterior
    S τ htr hfaith Q₀ Q₁ D Gstar G hQ₀ hQ₁ hD hGstar hG hsupport htrace hmatch₀ hmatch₁ hdiag

open SynchronousBinary.ClockCoordinates in
theorem clock_supported_pullback {I J H : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (G : Space I H →L[ℂ] Space I H) (hG : IsStarProjection G)
    (hs : SynchronousBinary.ClockSubspace.projection p x*G=G) :
    ∃ g : Fiber J H →L[ℂ] Fiber J H, IsStarProjection g ∧
      g=(SynchronousBinary.ClockSubspace.embedding p x).adjoint.comp (G.comp (SynchronousBinary.ClockSubspace.embedding p x)) ∧
      (SynchronousBinary.ClockSubspace.embedding p x).comp (g.comp (SynchronousBinary.ClockSubspace.embedding p x).adjoint)=G := by
  exact SynchronousBinary.ClockSubspace.supported_projection_pullback p hp x hx hx1 G hG hs

open scoped ComplexOrder in
theorem von_neumann_product_supports {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (D G : H →L[ℂ] H)
    (hDm : D∈M) (hGm : G∈M) (hD : IsStarProjection D) (hG : IsStarProjection G) :
    ∃ R F : H →L[ℂ] H,
      R=SynchronousBinary.OperatorSupport.leftSupport (D*G) ∧ F=SynchronousBinary.OperatorSupport.leftSupport (G*D) ∧
      R∈M ∧ F∈M ∧ IsStarProjection R ∧ IsStarProjection F ∧
      R≤D ∧ F≤G ∧ R*G=D*G ∧ F*D=G*D ∧
      R.range=(D*G).range.topologicalClosure ∧ F.range=(G*D).range.topologicalClosure ∧
      (∀ E : H →L[ℂ] H, IsStarProjection E → E*(D*G)=D*G → R≤E) := by
  exact SynchronousBinary.OperatorSupport.product_supports M D G hDm hGm hD hG

open scoped ComplexOrder in
theorem von_neumann_range_replacement {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ X Y, τ (X*Y)=τ (Y*X))
    (D G : M.toStarSubalgebra) (hD : IsStarProjection D) (hG : IsStarProjection G) :
    ∃ R : M.toStarSubalgebra,
      (R : H →L[ℂ] H)=SynchronousBinary.OperatorSupport.leftSupport ((D : H →L[ℂ] H)*(G : H →L[ℂ] H)) ∧
      IsStarProjection R ∧ R≤D ∧ R*G=D*G ∧
      (R : H →L[ℂ] H).range=((D : H →L[ℂ] H)*(G : H →L[ℂ] H)).range.topologicalClosure ∧
      (∀ E : M.toStarSubalgebra, IsStarProjection E → E*(D*G)=D*G → R≤E) ∧
      (∀ E : M.toStarSubalgebra, IsStarProjection E → R≤E → E≤D → τ E=τ G →
        E*G=D*G ∧ (Real.sqrt (τ (star (G-E)*(G-E))).re)^2=2*(τ ((1-D)*G)).re) := by
  exact SynchronousBinary.OperatorSupport.range_replacement M τ htr D G hD hG

theorem von_neumann_polar_decomposition {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (T : H →L[ℂ] H) (hT : T∈M) :
    ∃ V : H →L[ℂ] H, V∈M ∧ V*CFC.abs T=T ∧
      star V*V=SynchronousBinary.OperatorSupport.leftSupport (star T) ∧
      V*star V=SynchronousBinary.OperatorSupport.leftSupport T := by
  exact SynchronousBinary.OperatorSupport.polar_decomposition M T hT

open scoped ComplexOrder in
theorem von_neumann_range_replacement_with_trace_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ X Y, τ (X*Y)=τ (Y*X))
    (D G : M.toStarSubalgebra) (hD : IsStarProjection D) (hG : IsStarProjection G) :
    ∃ R : M.toStarSubalgebra,
      (R : H →L[ℂ] H)=SynchronousBinary.OperatorSupport.leftSupport ((D : H →L[ℂ] H)*(G : H →L[ℂ] H)) ∧
      IsStarProjection R ∧ R≤D ∧ R*G=D*G ∧ (τ R).re≤(τ G).re ∧
      (R : H →L[ℂ] H).range=((D : H →L[ℂ] H)*(G : H →L[ℂ] H)).range.topologicalClosure ∧
      (∀ E : M.toStarSubalgebra, IsStarProjection E → E*(D*G)=D*G → R≤E) ∧
      (∀ E : M.toStarSubalgebra, IsStarProjection E → R≤E → E≤D → τ E=τ G →
        E*G=D*G ∧ (Real.sqrt (τ (star (G-E)*(G-E))).re)^2=2*(τ ((1-D)*G)).re) := by
  exact SynchronousBinary.OperatorSupport.range_replacement_with_trace_bound M τ htr D G hD hG

open scoped ComplexOrder in
theorem diffuse_projection_trace_interval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (hdiff : VonNeumannProjection.Diffuse M) (hnormal : VonNeumannProjection.NormalOnProjections M τ)
    (R D : M.toStarSubalgebra) (hR : IsStarProjection R) (hD : IsStarProjection D) (hRD : R≤D)
    (t : ℝ) (hlo : (τ R).re≤t) (hhi : t≤(τ D).re) :
    ∃ E : M.toStarSubalgebra, IsStarProjection E ∧ R≤E ∧ E≤D ∧ τ E=(t : ℂ) := by
  exact VonNeumannProjection.exists_projection_between M τ hdiff hnormal R D hR hD hRD t hlo hhi

open scoped ComplexOrder in
theorem diffuse_supported_replacement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ X Y, τ (X*Y)=τ (Y*X))
    (hdiff : VonNeumannProjection.Diffuse M) (hnormal : VonNeumannProjection.NormalOnProjections M τ)
    (D G : M.toStarSubalgebra) (hD : IsStarProjection D) (hG : IsStarProjection G)
    (htrace : (τ G).re≤(τ D).re) :
    ∃ E : M.toStarSubalgebra, IsStarProjection E ∧ E≤D ∧ τ E=τ G ∧ E*G=D*G ∧
      (Real.sqrt (τ (star (G-E)*(G-E))).re)^2=2*(τ ((1-D)*G)).re := by
  exact VonNeumannProjection.exists_supported_replacement M τ htr hdiff hnormal D G hD hG htrace

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
open scoped ComplexOrder in
open SynchronousBinary.ClockCoordinates in
theorem clock_diffuse_replacement {n : ℕ} {J H : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (P : SynchronousBinary.ClockInterval.Partition n J) (x : Fin (n+1) → ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (b η : ℝ) (hb : 0<b) (hinterior : ∀ i, i≠P.first (P.label i) → b≤1-x i)
    (M : VonNeumannAlgebra (Space (Fin (n+1)) H))
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ R T, τ (R*T)=τ (T*R))
    (hfaith : ∀ R, τ (star R*R)=0 → R=0)
    (hdiff : VonNeumannProjection.Diffuse M)
    (hnormal : VonNeumannProjection.NormalOnProjections M τ)
    (Q₀ Q₁ D G : M.toStarSubalgebra)
    (hQ₀ : (Q₀ : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=q x (Equiv.refl _))
    (hQ₁ : (Q₁ : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=q x (finRotate (n+1)).symm)
    (hD : (D : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=ClockSubspace.projection P.label x)
    (hG : IsStarProjection G) (htrace : τ G=1) (hsize : 1≤(τ D).re)
    (hzero : τ (Q₀*G)=0) (hupper : (τ (Q₁*G)).re≤η) :
    Q₀*G=0 ∧ 0≤(τ ((1-D)*G)).re ∧
    (τ ((1-D)*G)).re≤(4*(n+1:ℝ)^2/b)*η ∧
    ∃ E : M.toStarSubalgebra, ∃ g : Fiber J H →L[ℂ] Fiber J H,
      IsStarProjection E ∧ E≤D ∧ τ E=1 ∧ E*G=D*G ∧
      (Real.sqrt (τ (star (G-E)*(G-E))).re)^2=2*(τ ((1-D)*G)).re ∧
      (Real.sqrt (τ (star (G-E)*(G-E))).re)^2≤(8*(n+1:ℝ)^2/b)*η ∧
      IsStarProjection g ∧
      g=(ClockSubspace.embedding P.label x).adjoint.comp
        ((E : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H).comp (ClockSubspace.embedding P.label x)) ∧
      (ClockSubspace.embedding P.label x).comp (g.comp (ClockSubspace.embedding P.label x).adjoint)=
        (E : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) := by
  exact ClockInterval.exists_clock_replacement P x hx hx1 b η hb hinterior M τ htr hfaith hdiff hnormal Q₀ Q₁ D G hQ₀ hQ₁ hD hG htrace hsize hzero hupper

open scoped Topology in
theorem von_neumann_projection_join_limit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (s : Set (VonNeumannProjection.Projection M))
    (hs : s.Nonempty) (hd : DirectedOn (· ≤ ·) s) :
    ∀ u : H, Filter.Tendsto (fun P : s => (P.val.val : H →L[ℂ] H) u) Filter.atTop
      (𝓝 (((VonNeumannProjection.join M s).val : H →L[ℂ] H) u)) := by
  exact fun u => VonNeumannProjection.join_strong_limit M s u

open scoped ComplexOrder in
theorem von_neumann_vector_functional {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (Ω : H)
    (hcyclic : DenseRange (fun T : M.commutant.toStarSubalgebra => (T : H →L[ℂ] H) Ω)) :
    VonNeumannProjection.NormalOnProjections M (VonNeumannProjection.vectorTrace M Ω) ∧
      (∀ T : M.toStarSubalgebra, VonNeumannProjection.vectorTrace M Ω (star T*T)=0 → T=0) ∧
      VonNeumannProjection.vectorTrace M Ω 1=((‖Ω‖^2 : ℝ) : ℂ) := by
  exact VonNeumannProjection.vector_functional_normal_faithful M Ω hcyclic

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
open scoped ComplexOrder in
open SynchronousBinary.ClockCoordinates in
theorem clock_vector_replacement {n : ℕ} {J H : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (P : ClockInterval.Partition n J) (x : Fin (n+1) → ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (b η : ℝ) (hb : 0<b) (hinterior : ∀ i, i≠P.first (P.label i) → b≤1-x i)
    (M : VonNeumannAlgebra (Space (Fin (n+1)) H))
    (Ω : Space (Fin (n+1)) H)
    (hcyclic : DenseRange (fun T : M.commutant.toStarSubalgebra =>
      (T : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) Ω))
    (htr : ∀ R T, (VonNeumannProjection.vectorTrace M Ω) (R*T)=(VonNeumannProjection.vectorTrace M Ω) (T*R))
    (hdiff : VonNeumannProjection.Diffuse M)
    (Q₀ Q₁ D G : M.toStarSubalgebra)
    (hQ₀ : (Q₀ : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=q x (Equiv.refl _))
    (hQ₁ : (Q₁ : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=q x (finRotate (n+1)).symm)
    (hD : (D : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H)=ClockSubspace.projection P.label x)
    (hG : IsStarProjection G) (htrace : (VonNeumannProjection.vectorTrace M Ω) G=1) (hsize : 1≤((VonNeumannProjection.vectorTrace M Ω) D).re)
    (hzero : (VonNeumannProjection.vectorTrace M Ω) (Q₀*G)=0) (hupper : ((VonNeumannProjection.vectorTrace M Ω) (Q₁*G)).re≤η) :
    Q₀*G=0 ∧ 0≤((VonNeumannProjection.vectorTrace M Ω) ((1-D)*G)).re ∧
    ((VonNeumannProjection.vectorTrace M Ω) ((1-D)*G)).re≤(4*(n+1:ℝ)^2/b)*η ∧
    ∃ E : M.toStarSubalgebra, ∃ g : Fiber J H →L[ℂ] Fiber J H,
      IsStarProjection E ∧ E≤D ∧ (VonNeumannProjection.vectorTrace M Ω) E=1 ∧ E*G=D*G ∧
      (Real.sqrt ((VonNeumannProjection.vectorTrace M Ω) (star (G-E)*(G-E))).re)^2=2*((VonNeumannProjection.vectorTrace M Ω) ((1-D)*G)).re ∧
      (Real.sqrt ((VonNeumannProjection.vectorTrace M Ω) (star (G-E)*(G-E))).re)^2≤(8*(n+1:ℝ)^2/b)*η ∧
      IsStarProjection g ∧
      g=(ClockSubspace.embedding P.label x).adjoint.comp
        ((E : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H).comp (ClockSubspace.embedding P.label x)) ∧
      (ClockSubspace.embedding P.label x).comp (g.comp (ClockSubspace.embedding P.label x).adjoint)=
        (E : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H) := by
  exact ClockInterval.exists_vector_clock_replacement P x hx hx1 b η hb hinterior M Ω hcyclic htr hdiff Q₀ Q₁ D G hQ₀ hQ₁ hD hG htrace hsize hzero hupper

open scoped ComplexOrder in
theorem finite_von_neumann_trace_extension {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a)) :
    ∃ (M : VonNeumannAlgebra τ.GNS) (ν : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (π : A →⋆ₐ[ℂ] M.toStarSubalgebra),
      ν 1=τ 1 ∧ (∀ a b, ν (a*b)=ν (b*a)) ∧
      (∀ a, ν (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnProjections M ν ∧
      (∀ V : M.toStarSubalgebra, star V*V=1 → V*star V=1) ∧
      (∀ a, ν (π a)=τ a) ∧ ((∀ a, τ (star a*a)=0 → a=0) → Function.Injective π) := by
  exact TracialGNS.exists_finite_vonNeumann_extension τ htr

set_option maxHeartbeats 1000000 in
open scoped ComplexOrder in
theorem finite_von_neumann_word_realization {ι : Type*} (f : List ι → ℂ)
    (hf : TracialWords.IsTracialWordState f) :
    ∃ (M : VonNeumannAlgebra (TracialWords.gnsTrace f hf).GNS) (ν : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (P : ι → M.toStarSubalgebra),
      ν 1=1 ∧ (∀ a b, ν (a*b)=ν (b*a)) ∧
      (∀ a, ν (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnProjections M ν ∧
      (∀ V : M.toStarSubalgebra, star V*V=1 → V*star V=1) ∧
      (∀ i, IsStarProjection (P i)) ∧ (∀ w : List ι, ν (w.map P).prod=f w) := by
  exact TracialWords.exists_vonNeumann_word_realization f hf

set_option maxHeartbeats 1000000 in
open scoped ComplexOrder in
open SynchronousBinary.CommutingStrategy in
theorem synchronous_commuting_finite_realization {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E F : ι → H →L[ℂ] H) (Ω : H) (hΩ : ‖Ω‖=1)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i))
    (hc : ∀ i j, Commute (E i) (F j))
    (hs : ∀ i a b, a≠b → table E F Ω i i a b=0) :
    ∃ r : TracialWords.FiniteVonNeumannRealization (fun w : List ι => @inner ℂ H (@InnerProductSpace.toInner ℂ H _ _ _) Ω ((w.map E).prod Ω)),
      ∀ i j a b, (r.trace (outcome (r.projections i) a*outcome (r.projections j) b)).re=
        table E F Ω i j a b := by
  exact CommutingStrategy.exists_finite_tracial_realization E F Ω hΩ hE hF hc hs

set_option maxHeartbeats 1000000 in
open scoped ComplexOrder in
open SynchronousBinary.CommutingStrategy in
theorem tracial_commuting_strategy {ι A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (P : ι → A) (hP : ∀ i, IsStarProjection (P i)) :
    ∃ (Ω : τ.GNS) (E F : ι → τ.GNS →L[ℂ] τ.GNS),
      ‖Ω‖=1 ∧ (∀ i, IsStarProjection (E i)) ∧ (∀ i, IsStarProjection (F i)) ∧
      (∀ i j, Commute (E i) (F j)) ∧
      (∀ i a b, a≠b → table E F Ω i i a b=0) ∧
      (∀ i j a b, table E F Ω i j a b=(τ (outcome (P i) a*outcome (P j) b)).re) := by
  exact CommutingStrategy.exists_commuting_strategy τ hτ htr P hP

set_option maxHeartbeats 1000000 in
open SynchronousBinary.CommutingStrategy in
theorem four_question_commuting_matrix_approximation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E F : Fin 4 → H →L[ℂ] H) (Ω : H) (hΩ : ‖Ω‖=1)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i))
    (hc : ∀ i j, Commute (E i) (F j))
    (hs : ∀ i a b, a≠b → table E F Ω i i a b=0) (ε : ℝ) (hε : 0<ε) :
    ∃ m : Moments (Fin 4), MatrixRealizable m ∧
      ∀ i j a b, |table E F Ω i j a b-binaryTable m i j a b|<ε := by
  exact CommutingStrategy.four_question_matrix_approximation E F Ω hΩ hE hF hc hs ε hε

open SynchronousBinary.GrowthAnalysis SynchronousBinary.CommutingStrategy in
theorem matrix_tensor_realization {ι : Type*} {d : ℕ} (hd : 0<d)
    (P : ι → Matrix (Fin d) (Fin d) ℂ) (hP : ∀ i, IsStarProjection (P i)) :
    ∃ (E F : ι → LocalSpace d →L[ℂ] LocalSpace d) (ψ : BipartiteSpace d d),
      (∀ i, IsStarProjection (E i)) ∧ (∀ i, IsStarProjection (F i)) ∧ ‖ψ‖=1 ∧
      ∀ i j a b, inner ℂ ψ (TensorProduct.mapL (outcome (E i) a) (outcome (F j) b) ψ)=
        (outcome (P i) a*outcome (P j) b).trace/(d:ℂ) := by
  exact QuantumCorrelations.exists_matrix_tensor_realization hd P hP

open SynchronousBinary.QuantumCorrelations in
theorem four_question_finite_tensor_approximation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E F : Fin 4 → H →L[ℂ] H) (Ω : H) (hΩ : ‖Ω‖=1)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i))
    (hc : ∀ i j, Commute (E i) (F j))
    (hs : ∀ i a b, a≠b → CommutingStrategy.table E F Ω i i a b=0) (ε : ℝ) (hε : 0<ε) :
    ∃ q : Table (Fin 4), FiniteTensorRealizable q ∧ SynchronousTable q ∧
      ∀ i j a b, |CommutingStrategy.table E F Ω i j a b-q i j a b|<ε := by
  exact QuantumCorrelations.four_question_finiteTensor_approximation E F Ω hΩ hE hF hc hs ε hε

open SynchronousBinary.QuantumCorrelations in
theorem four_question_quantum_closure {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E F : Fin 4 → H →L[ℂ] H) (Ω : H) (hΩ : ‖Ω‖=1)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i))
    (hc : ∀ i j, Commute (E i) (F j))
    (hs : ∀ i a b, a≠b → CommutingStrategy.table E F Ω i i a b=0) :
    CommutingStrategy.table E F Ω ∈ closure {p : Table (Fin 4) | FiniteTensorRealizable p} := by
  exact QuantumCorrelations.four_question_mem_quantum_closure E F Ω hΩ hE hF hc hs

open SynchronousBinary.QuantumCorrelations SynchronousBinary.CommutingStrategy in
open scoped TensorProduct in
theorem finite_tensor_strategy_coordinates {ι H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [CompleteSpace K]
    (E : ι → H →L[ℂ] H) (F : ι → K →L[ℂ] K) (ψ : H ⊗[ℂ] K)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i)) (hψ : ‖ψ‖=1) :
    FiniteTensorRealizable (fun i j a b =>
      (inner ℂ ψ (TensorProduct.mapL (outcome (E i) a) (outcome (F j) b) ψ)).re) := by
  exact QuantumCorrelations.finiteTensorRealizable_of_strategy E F ψ hE hF hψ

open SynchronousBinary.QuantumCorrelations in
theorem quantum_closure_commuting_model {ι : Type} (p : Table ι)
    (hp : p ∈ closure {q : Table ι | FiniteTensorRealizable q})
    (hs : ∀ i a b, a≠b → p i i a b=0) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      ∃ (E F : ι → H →L[ℂ] H) (Ω : H),
        ‖Ω‖=1 ∧ (∀ i, IsStarProjection (E i)) ∧ (∀ i, IsStarProjection (F i)) ∧
        (∀ i j, Commute (E i) (F j)) ∧ CommutingStrategy.table E F Ω=p := by
  exact QuantumCorrelations.quantum_closure_commuting_realizable hp hs

open SynchronousBinary.QuantumCorrelations in
theorem four_question_quantum_commuting_equality (p : Table (Fin 4))
    (hs : ∀ i a b, a≠b → p i i a b=0) :
    CommutingRealizable p ↔ p ∈ closure {q : Table (Fin 4) | FiniteTensorRealizable q} := by
  exact QuantumCorrelations.four_question_quantum_iff_commuting p hs

open SynchronousBinary.QuantumCorrelations in
theorem four_question_quantum_closure_synchronous_approximation (p : Table (Fin 4))
    (hp : p ∈ closure {q : Table (Fin 4) | FiniteTensorRealizable q})
    (hs : ∀ i a b, a≠b → p i i a b=0) (ε : ℝ) (hε : 0<ε) :
    ∃ q : Table (Fin 4), FiniteTensorRealizable q ∧ SynchronousTable q ∧
      ∀ i j a b, |p i j a b-q i j a b|<ε := by
  exact QuantumCorrelations.four_question_quantum_closure_synchronous_approximation p hp hs ε hε

open SynchronousBinary.QuantumCorrelations in
theorem synchronous_quantum_approximation {ι : Type*} [Fintype ι] (p : Table ι)
    (hp : p ∈ closure {q : Table ι | FiniteTensorRealizable q})
    (hs : ∀ i a b, a≠b → p i i a b=0) (ε : ℝ) (hε : 0<ε) :
    ∃ q : Table ι, FiniteTensorRealizable q ∧ SynchronousTable q ∧
      ∀ i j a b, |p i j a b-q i j a b|<ε := by
  exact QuantumCorrelations.quantum_closure_synchronous_approximation hp hs ε hε

open SynchronousBinary.QuantumCorrelations in
theorem synchronous_quantum_matrix_closure {ι : Type*} [Fintype ι] :
    {p : Table ι | p ∈ closure {q : Table ι | FiniteTensorRealizable q} ∧ SynchronousTable p}=
    binaryTable '' closure {m : Moments ι | MatrixRealizable m} := by
  exact QuantumCorrelations.synchronous_quantum_closure_eq_matrix_closure

open SynchronousBinary.QuantumCorrelations in
theorem synchronous_quantum_moment_bijection {ι : Type*} [Fintype ι] :
    Set.BijOn (@tableMoments ι)
      {p : Table ι | p ∈ closure {q : Table ι | FiniteTensorRealizable q} ∧ SynchronousTable p}
      (closure {m : Moments ι | MatrixRealizable m}) := by
  exact QuantumCorrelations.synchronous_quantum_closure_moment_bijection

open SynchronousBinary.TracialWords in
theorem faithful_tracial_moments_convex {ι : Type*} :
    Convex ℝ {m : Moments ι | ∃ (f : List ι → ℂ) (r : FaithfulTracialRealization f),
      (fun i j => (r.trace (r.projections i*r.projections j)).re)=m} := by
  exact TracialWords.faithful_tracial_moments_convex

open SynchronousBinary.QuantumCorrelations in
theorem finite_synchronous_density_equivalence {ι : Type*} (p : Table ι) :
    (FiniteTensorRealizable p ∧ ∀ i a b, a≠b → p i i a b=0) ↔ FiniteDensityRealizable p := by
  exact QuantumCorrelations.finiteTensor_synchronous_iff_density p

open SynchronousBinary.GrowthAnalysis SynchronousBinary.CommutingStrategy in
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator in
theorem density_tensor_realization {ι : Type*} {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : 0≤ρ) (htr : ρ.trace=1) (P : ι → Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ i, IsStarProjection (P i)) (hc : ∀ i, Commute (P i) ρ) :
    ∃ (E F : ι → LocalSpace d →L[ℂ] LocalSpace d) (ψ : BipartiteSpace d d),
      (∀ i, IsStarProjection (E i)) ∧ (∀ i, IsStarProjection (F i)) ∧ ‖ψ‖=1 ∧
      ∀ i j a b, inner ℂ ψ (TensorProduct.mapL (outcome (E i) a) (outcome (F j) b) ψ)=
        (outcome (P i) a*outcome (P j) b*ρ).trace := by
  exact QuantumCorrelations.exists_density_tensor_realization ρ hρ htr P hP hc

open SynchronousBinary.QuantumCorrelations SynchronousBinary.CommutingStrategy in
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator in
theorem finite_synchronous_tracial_matrix_algebra {ι : Type*} (p : Table ι)
    (hp : FiniteTensorRealizable p) (hs : ∀ i a b, a≠b → p i i a b=0) :
    ∃ (d : ℕ), 0<d ∧ ∃ S : StarSubalgebra ℂ (Matrix (Fin d) (Fin d) ℂ),
      FiniteDimensional ℂ S ∧ IsClosed (S : Set (Matrix (Fin d) (Fin d) ℂ)) ∧
      ∃ (τ : S →ₚ[ℂ] ℂ) (P : ι → S), τ 1=1 ∧ (∀ X Y : S, τ (X*Y)=τ (Y*X)) ∧
        (∀ i, IsStarProjection (P i)) ∧
        ∀ i j a b, p i j a b=(τ (outcome (P i) a*outcome (P j) b)).re := by
  exact QuantumCorrelations.finiteTensor_synchronous_tracial_algebra hp hs

open scoped ComplexOrder in
theorem finite_dimensional_faithful_trace_extension {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a)) :
    ∃ (M : VonNeumannAlgebra τ.GNS) (ν : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (π : A →⋆ₐ[ℂ] M.toStarSubalgebra),
      FiniteDimensional ℂ τ.GNS ∧ FiniteDimensional ℂ M.toStarSubalgebra ∧
      ν 1=τ 1 ∧ (∀ a b, ν (a*b)=ν (b*a)) ∧
      (∀ a, ν (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnProjections M ν ∧
      (∀ a, ν (π a)=τ a) := by
  exact TracialGNS.exists_finiteDimensional_faithful_extension τ htr

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator in
theorem finite_matrix_faithful_trace_extension {d : ℕ}
    (S : StarSubalgebra ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hS : IsClosed (S : Set (Matrix (Fin d) (Fin d) ℂ)))
    (τ : S →ₚ[ℂ] ℂ) (htr : ∀ X Y : S, τ (X*Y)=τ (Y*X)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      ∃ (M : VonNeumannAlgebra H) (ν : M.toStarSubalgebra →ₚ[ℂ] ℂ)
        (π : S →⋆ₐ[ℂ] M.toStarSubalgebra),
        FiniteDimensional ℂ H ∧ FiniteDimensional ℂ M.toStarSubalgebra ∧
        ν 1=τ 1 ∧ (∀ X Y, ν (X*Y)=ν (Y*X)) ∧
        (∀ X, ν (star X*X)=0 → X=0) ∧ VonNeumannProjection.NormalOnProjections M ν ∧
        (∀ X, ν (π X)=τ X) := by
  exact QuantumCorrelations.finite_matrix_trace_faithful_extension S hS τ htr

open SynchronousBinary.QuantumCorrelations SynchronousBinary.CommutingStrategy in
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator in
theorem finite_synchronous_faithful_von_neumann_model {ι : Type*} (p : Table ι)
    (hp : FiniteTensorRealizable p) (hs : ∀ i a b, a≠b → p i i a b=0) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      ∃ (M : VonNeumannAlgebra H) (ν : M.toStarSubalgebra →ₚ[ℂ] ℂ) (P : ι → M.toStarSubalgebra),
        FiniteDimensional ℂ H ∧ FiniteDimensional ℂ M.toStarSubalgebra ∧
        ν 1=1 ∧ (∀ X Y, ν (X*Y)=ν (Y*X)) ∧
        (∀ X, ν (star X*X)=0 → X=0) ∧ VonNeumannProjection.NormalOnProjections M ν ∧
        (∀ i, IsStarProjection (P i)) ∧
        ∀ i j a b, p i j a b=(ν (outcome (P i) a*outcome (P j) b)).re := by
  exact QuantumCorrelations.finiteTensor_synchronous_faithful_realization hp hs

open scoped ComplexOrder in
theorem finite_trace_central_density {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    (σ τ : A →ₚ[ℂ] ℂ)
    (hσ : ∀ a b, σ (a*b)=σ (b*a)) (hτ : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, σ (star a*a)=0 → a=0) :
    ∃ D : A, 0≤D ∧ (∀ a, Commute D a) ∧ ∀ a, σ (D*a)=τ a := by
  exact SynchronousBinary.finite_trace_density σ τ hσ hτ hfaith

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator in
theorem finite_tracial_matrix_model {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a)) :
    ∃ (d : ℕ), 0<d ∧ ∃ (π : A →⋆ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
      (ρ : Matrix (Fin d) (Fin d) ℂ),
      0≤ρ ∧ ρ.trace=1 ∧ (∀ a, Commute (π a) ρ) ∧ ∀ a, (π a*ρ).trace=τ a := by
  exact QuantumCorrelations.finite_tracial_matrix_representation τ hτ htr

open SynchronousBinary.QuantumCorrelations SynchronousBinary.CommutingStrategy in
open scoped ComplexOrder in
theorem finite_synchronous_tracial_equivalence {ι : Type*} (p : Table ι) :
    (FiniteTensorRealizable p ∧ ∀ i a b, a≠b → p i i a b=0) ↔
      ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
        (_ : FiniteDimensional ℂ A) (τ : A →ₚ[ℂ] ℂ) (P : ι → A),
        τ 1=1 ∧ (∀ a b, τ (a*b)=τ (b*a)) ∧ (∀ i, IsStarProjection (P i)) ∧
        ∀ i j a b, p i j a b=(τ (outcome (P i) a*outcome (P j) b)).re := by
  exact QuantumCorrelations.finiteTensor_synchronous_iff_finite_tracial p

open SynchronousBinary.QuantumCorrelations in
theorem finite_moment_affine_bijection {ι : Type*} :
    Set.BijOn (@tableMoments ι)
      {p : Table ι | FiniteTensorRealizable p ∧ SynchronousTable p}
      {m : Moments ι | FiniteTracialRealizable m} ∧
    (∀ (p q : Table ι) (t : ℝ), tableMoments (t • p+(1-t) • q)=
      t • tableMoments p+(1-t) • tableMoments q) ∧
    (∀ (m n : Moments ι) (t : ℝ), binaryTable (t • m+(1-t) • n)=
      t • binaryTable m+(1-t) • binaryTable n) := by
  exact QuantumCorrelations.finite_synchronous_moment_affine_bijection

theorem finite_tracial_moments_convex {ι : Type*} :
    Convex ℝ {m : Moments ι | FiniteTracialRealizable m} := by
  exact SynchronousBinary.finiteTracialRealizable_convex

theorem finite_tracial_matrix_closure {ι : Type*} [Fintype ι] :
    closure {m : Moments ι | FiniteTracialRealizable m}=
      closure {m : Moments ι | MatrixRealizable m} := by
  exact QuantumCorrelations.finite_tracial_closure_eq_matrix_closure

open SynchronousBinary.QuantumCorrelations in
theorem quantum_closure_finite_moment_bijection {ι : Type*} [Fintype ι] :
    Set.BijOn (@tableMoments ι)
      {p : Table ι | p ∈ closure {q : Table ι | FiniteTensorRealizable q} ∧ SynchronousTable p}
      (closure {m : Moments ι | FiniteTracialRealizable m}) := by
  exact QuantumCorrelations.synchronous_quantum_closure_finite_tracial_bijection

open scoped ComplexOrder in
theorem finite_moment_faithful_von_neumann {ι : Type*} (m : Moments ι) :
    FiniteTracialRealizable m ↔
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
        ∃ (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (P : ι → M.toStarSubalgebra),
          FiniteDimensional ℂ H ∧ FiniteDimensional ℂ M.toStarSubalgebra ∧
          τ 1=1 ∧ (∀ a b, τ (a*b)=τ (b*a)) ∧
          (∀ a, τ (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnProjections M τ ∧
          (∀ i, IsStarProjection (P i)) ∧ ∀ i j, m i j=(τ (P i*P j)).re := by
  exact QuantumCorrelations.finiteTracial_iff_faithful_vonNeumann m

open scoped ComplexOrder Topology in
theorem positive_monotone_strong_supremum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (T : ι → M.toStarSubalgebra) (hT : ∀ i, 0≤T i) (hm : Monotone T)
    (C : ℝ) (hC : 0≤C) (hb : ∀ i, ‖T i‖≤C) :
    ∃ S : M.toStarSubalgebra, 0≤S ∧ IsLUB (Set.range T) S ∧
      ∀ x, Filter.Tendsto (fun i => (T i : H →L[ℂ] H) x) Filter.atTop
        (𝓝 ((S : H →L[ℂ] H) x)) := by
  exact VonNeumannProjection.bounded_positive_strong_supremum M T hT hm C hC hb

open scoped ComplexOrder in
theorem vector_functional_positive_normality
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (Ω : H) :
    VonNeumannProjection.NormalOnPositive M (VonNeumannProjection.vectorTrace M Ω) := by
  exact VonNeumannProjection.vectorTrace_normal_positive M Ω

open scoped ComplexOrder in
theorem positive_normality_projection_bridge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : VonNeumannProjection.NormalOnPositive M τ) :
    VonNeumannProjection.NormalOnProjections M τ := by
  exact VonNeumannProjection.positive_normality_implies_projection_normality M τ hτ

open scoped ComplexOrder in
theorem normal_tracial_gns_extension {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a)) :
    ∃ (M : VonNeumannAlgebra τ.GNS) (ν : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (π : A →⋆ₐ[ℂ] M.toStarSubalgebra),
      ν 1=τ 1 ∧ (∀ a b, ν (a*b)=ν (b*a)) ∧
      (∀ a, ν (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnPositive M ν ∧
      VonNeumannProjection.NormalOnProjections M ν ∧
      (∀ V : M.toStarSubalgebra, star V*V=1 → V*star V=1) ∧
      (∀ a, ν (π a)=τ a) ∧ ((∀ a, τ (star a*a)=0 → a=0) → Function.Injective π) ∧
      (FiniteDimensional ℂ A → FiniteDimensional ℂ τ.GNS ∧ FiniteDimensional ℂ M.toStarSubalgebra) := by
  exact TracialGNS.exists_normal_finite_vonNeumann_extension τ htr

open scoped ComplexOrder in
theorem finite_moment_normal_von_neumann {ι : Type*} (m : Moments ι) :
    FiniteTracialRealizable m ↔
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
        ∃ (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (P : ι → M.toStarSubalgebra),
          FiniteDimensional ℂ H ∧ FiniteDimensional ℂ M.toStarSubalgebra ∧
          τ 1=1 ∧ (∀ a b, τ (a*b)=τ (b*a)) ∧
          (∀ a, τ (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnPositive M τ ∧
          (∀ i, IsStarProjection (P i)) ∧ ∀ i j, m i j=(τ (P i*P j)).re := by
  exact QuantumCorrelations.finiteTracial_iff_normal_faithful_vonNeumann m

open scoped ComplexOrder in
theorem normal_tracial_complex_moments {ι : Type} {m : Moments ι}
    (r : NormalTracialRealization m) (i j : ι) :
    r.trace (r.projections i*r.projections j)=(m i j : ℂ) := by
  exact NormalTracialRealization.complex_moments r i j

open SynchronousBinary.QuantumCorrelations in
theorem synchronous_tracial_characterization {ι : Type} [Fintype ι] :
    Set.BijOn (@tableMoments ι)
      {p : Table ι | FiniteTensorRealizable p ∧ ∀ i a b, a≠b → p i i a b=0}
      (finiteNormalTracialMomentSet ι) ∧
    Set.BijOn (@tableMoments ι)
      {p : Table ι | p∈closure {q : Table ι | FiniteTensorRealizable q} ∧ ∀ i a b, a≠b → p i i a b=0}
      (closure (finiteNormalTracialMomentSet ι)) ∧
    Set.BijOn (@tableMoments ι)
      {p : Table ι | CommutingRealizable p ∧ ∀ i a b, a≠b → p i i a b=0}
      (normalTracialMomentSet ι) ∧
    (∀ p : Table ι,
      (FiniteTensorRealizable p ∨ p∈closure {q : Table ι | FiniteTensorRealizable q} ∨ CommutingRealizable p) →
      (∀ i a b, a≠b → p i i a b=0) → binaryTable (tableMoments p)=p) ∧
    (∀ m : Moments ι, tableMoments (binaryTable m)=m) ∧
    (∀ (p q : Table ι) (t : ℝ), tableMoments (t • p+(1-t) • q)=
      t • tableMoments p+(1-t) • tableMoments q) ∧
    (∀ (m n : Moments ι) (t : ℝ), binaryTable (t • m+(1-t) • n)=
      t • binaryTable m+(1-t) • binaryTable n) ∧
    Convex ℝ (finiteNormalTracialMomentSet ι) ∧ Convex ℝ (normalTracialMomentSet ι) ∧
    IsCompact (normalTracialMomentSet ι) ∧
    closure (finiteNormalTracialMomentSet ι)=closure {m : Moments ι | MatrixRealizable m} := by
  exact QuantumCorrelations.synchronous_tracial_characterization

open ClockScalar in
open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem scalar_clock_identities {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ)
    (hr : 1<r) (hx : ∀ i, 0<x i) (hx1 : ∀ i, x i≤1) (hi : Function.Injective x)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1) :
    IsStarProjection (p x (Equiv.refl I)) ∧ IsStarProjection (q x (Equiv.refl I)) ∧
    IsStarProjection (p x π) ∧ IsStarProjection (q x π) ∧
    IsStarProjection (B e) ∧ IsStarProjection (Z x π e i₀) ∧
    (J x π).conjTranspose*J x π=1 ∧ J x π*(J x π).conjTranspose=q x π ∧
    endpoint i₀=Matrix.diagonal (fun j => if Y x j j=1 then 1 else 0) ∧
    p x (Equiv.refl I)-q x (Equiv.refl I)=A x (Equiv.refl I)-Y x ∧
    p x π-q x π=A x π-Y x ∧
    A x π=(2:ℂ) • A x (Equiv.refl I)-(r:ℂ) • B e ∧
    Z x π e i₀≤q x π ∧ trace (B e*Z x π e i₀)=trace (B e*q x π) ∧
    trace (Z x π e i₀)=trace (B e)+1/(2*Fintype.card I:ℂ) ∧
    trace (Z x π e i₀*(A x π+Y x))=trace (B e*A x π)+1/(2*Fintype.card I:ℂ) := by
  exact ClockScalar.scalar_clock_identities x π e r hr hx hx1 hi hrec i₀ h₀

open OperatorSupport in
open scoped ComplexOrder in
theorem corner_isUnit_iff {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (B b : A) (hB : IsStarProjection B)
    (hBb : B*b=b) (hbB : b*B=b) :
    IsUnit (b+(1-B)) ↔ ∃ C : A, B*C=C ∧ C*B=C ∧ b*C=B ∧ C*b=B := by
  exact ProjectionCorner.corner_isUnit_iff B b hB hBb hbB

open OperatorSupport in
open scoped ComplexOrder in
theorem clock_range_comparison {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0)
    (B X : A) (hB : IsStarProjection B) (hX : 0≤X) (hX1 : X≤1)
    (hinv : ∃ C : A, B*C=C ∧ C*B=C ∧ (B*(1-X)*B)*C=B ∧ C*(B*(1-X)*B)=B) :
    ∃ a : A, IsStarProjection a ∧
      π a=leftSupport (CFC.sqrt (1-π X)*π B) ∧
      (π a).range=(CFC.sqrt (1-π X)*π B).range ∧
      a*(CFC.sqrt (1-X)*B)=CFC.sqrt (1-X)*B ∧
      (∃ C : A, (CFC.sqrt (1-X)*B)*C=a) ∧ τ a=τ B ∧
      τ (a*X)≤τ (B*X) ∧
      (τ (a*X)=τ (B*X) ↔ Commute B X) ∧ (Commute B X → a=B) := by
  exact ProjectionCorner.clock_range_comparison π τ htr hfaith B X hB hX hX1 hinv

open scoped ComplexOrder CStarAlgebra in
theorem projection_difference_square_trace {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (p q : A) (hp : IsStarProjection p) (hq : IsStarProjection q) (he : τ p=τ q) :
    τ ((p-q)⁺*(p-q)⁺)=τ ((p-q)⁻*(p-q)⁻) ∧
      τ ((p-q)⁻*(p-q)⁻)=(1/2:ℂ)*τ ((p-q)*(p-q)) := by
  exact ProjectionDifference.square_trace_balance τ htr p q hp hq he

open scoped ComplexOrder CStarAlgebra in
theorem matched_clock_negative_part {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Fintype I] [DecidableEq I] (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (P : Fin 5 → A) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 0≤r)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.firstFive x π e i*ClockScalar.firstFive x π e j)) :
    (P 0-P 1)⁻=(P 2-P 3)⁻ ∧
    (P 0-P 1)⁻= -((2:ℂ) • (P 0-P 1)-(P 2-P 3)-(r:ℂ) • P 4) ∧
    (P 2-P 3)⁺=(2:ℂ) • (P 0-P 1)⁺-(r:ℂ) • P 4 ∧
    (P 0-P 1)⁺=(P 2-P 3)-(P 0-P 1)+(r:ℂ) • P 4 ∧
    (P 0-P 1)⁻=(P 0-P 1)⁺-(P 0-P 1) := by
  exact ProjectionDifference.matched_clock_negative_part τ htr hf P hP x π e r hr hx hx1 hrec hmatch

open scoped ComplexOrder CStarAlgebra in
open OperatorSupport in
theorem projection_difference_support_trace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a))
    (p q : M.toStarSubalgebra) (hp : IsStarProjection p) (hq : IsStarProjection q) :
    ∃ E F : M.toStarSubalgebra, IsStarProjection E ∧ IsStarProjection F ∧
      (E : H →L[ℂ] H)=leftSupport (((p-q)⁺ : M.toStarSubalgebra) : H →L[ℂ] H) ∧
      (F : H →L[ℂ] H)=leftSupport (((p-q)⁻ : M.toStarSubalgebra) : H →L[ℂ] H) ∧
      τ E-τ F=τ p-τ q := by
  exact ⟨VonNeumannOrder.support M (p-q)⁺,VonNeumannOrder.support M (p-q)⁻,
    VonNeumannOrder.support_isProjection M _,VonNeumannOrder.support_isProjection M _,
    rfl,rfl,ProjectionDifference.support_trace_difference M τ htr p q hp hq⟩

open scoped ComplexOrder CStarAlgebra in
open OperatorSupport in
theorem matched_clock_common
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype I] [DecidableEq I] (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (P : Fin 5 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 0<r)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.firstFive x π e i*ClockScalar.firstFive x π e j)) :
    (P 0-P 1)⁻=(P 2-P 3)⁻ ∧
    (P 2-P 3)⁺=(2:ℂ) • (P 0-P 1)⁺-(r:ℂ) • P 4 ∧
    (P 0-P 1)⁺=(P 2-P 3)-(P 0-P 1)+(r:ℂ) • P 4 ∧
    (P 0-P 1)⁻=(P 0-P 1)⁺-(P 0-P 1) ∧
    ∃ E F : M.toStarSubalgebra, IsStarProjection E ∧ IsStarProjection F ∧
      (E : H →L[ℂ] H)=leftSupport (((P 0-P 1)⁺ : M.toStarSubalgebra) : H →L[ℂ] H) ∧
      (E : H →L[ℂ] H)=leftSupport (((P 2-P 3)⁺ : M.toStarSubalgebra) : H →L[ℂ] H) ∧
      (F : H →L[ℂ] H)=leftSupport (((P 0-P 1)⁻ : M.toStarSubalgebra) : H →L[ℂ] H) ∧
      E*F=0 ∧ τ E=τ F ∧ P 4≤E := by
  exact ProjectionDifference.matched_clock_common M τ htr hf P hP x π e r hr hx hx1 hrec hmatch

open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder in
theorem polar_intertwining
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (T A B : M.toStarSubalgebra)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hTA : T*A=B*T) :
    ∃ V : M.toStarSubalgebra, V*CFC.abs T=T ∧
      star V*V=support M (star T) ∧ V*star V=support M T ∧
      V*support M (star T)=V ∧ V*A=B*V ∧ V*A*star V=B*support M T := by
  exact VonNeumannOrder.polar_intertwining M T A B hA hB hTA

open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder in
theorem pair_polar_blocks
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (p q : M.toStarSubalgebra)
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    let D := p-q
    let E := support M D⁺
    let F := support M D⁻
    IsStarProjection (E+F) ∧ Commute (E+F) p ∧ Commute (E+F) q ∧ D*(E+F)=D ∧
    ∃ V : M.toStarSubalgebra,
      star V*V=support M (E-D⁺*D⁺) ∧ V*star V=support M (F-D⁻*D⁻) ∧
      V*E=V ∧ F*V=V ∧ V*D⁺=D⁻*V ∧ V*D⁺*star V=D⁻*support M (F-D⁻*D⁻) ∧
      (p+q-1)*(E+F)=CFC.sqrt (E-D⁺*D⁺)*star V+V*CFC.sqrt (E-D⁺*D⁺) := by
  exact ProjectionDifference.pair_polar_blocks M p q hp hq

open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder in
theorem positive_endpoint_defect
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (A E : M.toStarSubalgebra)
    (hA : 0≤A) (hE : IsStarProjection E) (hEA : E*A=A) :
    E-support M (E-A*A)=1-support M (1-A) ∧
    IsStarProjection (1-support M (1-A)) ∧
    ∀ T : M.toStarSubalgebra, A*T=T ↔ (1-support M (1-A))*T=T := by
  exact ⟨VonNeumannOrder.endpoint_defect M A E hA hE hEA,
    VonNeumannOrder.eigen_one_projection M A hA.isSelfAdjoint⟩

open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder in
theorem pair_endpoint_traces
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (p q : M.toStarSubalgebra) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : τ p=τ q) :
    τ (1-support M (1-(p-q)⁺))=τ (1-support M (1-(p-q)⁻)) := by
  exact ProjectionDifference.pair_endpoint_traces M τ htr p q hp hq hpq

open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor in
theorem factor_corner_partial_isometry
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (P Q : M.toStarSubalgebra) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hP0 : P≠0) (hQ0 : Q≠0) :
    ∃ V : M.toStarSubalgebra, V≠0 ∧ IsStarProjection (star V*V) ∧
      IsStarProjection (V*star V) ∧ star V*V≤Q ∧ V*star V≤P ∧ V*(star V*V)=V := by
  exact VonNeumannFactor.nonzero_corner_partial_isometry M hfactor P Q hP hQ hP0 hQ0

open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor in
theorem factor_projection_equivalence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0)
    (P Q : M.toStarSubalgebra) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : τ P=τ Q) :
    ∃ V : M.toStarSubalgebra, star V*V=Q ∧ V*star V=P ∧ V*(star V*V)=V := by
  exact VonNeumannFactor.equal_trace_projection_equivalence M hfactor τ htr hfaith P Q hP hQ hPQ

open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor in
theorem equal_trace_pair_decomposition
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0)
    (p q : M.toStarSubalgebra) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : τ p=τ q) :
    let D := p-q
    let E := support M D⁺
    let F := support M D⁻
    τ (D⁻*D⁻)=(1/2:ℂ)*τ (D*D) ∧ E*F=0 ∧
    IsStarProjection (E+F) ∧ Commute (E+F) p ∧ Commute (E+F) q ∧
    D*(E+F)=D ∧ D*E=D⁺ ∧ D*F= -D⁻ ∧
    ∃ V : M.toStarSubalgebra, star V*V=E ∧ V*star V=F ∧ V*D⁺*star V=D⁻ ∧
      (p+q-1)*(E+F)=CFC.sqrt (E-D⁺*D⁺)*star V+V*CFC.sqrt (E-D⁺*D⁺) := by
  exact ProjectionDifference.equal_trace_pair_decomposition M hfactor τ htr hfaith p q hp hq hpq

open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference in
theorem equal_trace_pair_column
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0)
    (p q : M.toStarSubalgebra) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : τ p=τ q) :
    let D := p-q
    let E := support M D⁺
    let F := support M D⁻
    ∃ V : M.toStarSubalgebra, star V*V=E ∧ V*star V=F ∧ V*D⁺*star V=D⁻ ∧
      let J := pairColumn E D⁺ V
      J*E=J ∧ (E+F)*J=J ∧ star J*J=E ∧
      q*(E+F)=J*star J ∧ star J*(D⁺+D⁻)*J=D⁺ ∧
      q*E=Real.sqrt (1/2) • (J*CFC.sqrt (E-D⁺)) := by
  exact ProjectionDifference.equal_trace_pair_column M hfactor τ htr hfaith p q hp hq hpq

open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference in
theorem clock_corner_isUnit
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (E X B : A) (hE : IsStarProjection E)
    (hB : IsStarProjection B) (hBE : B≤E) (r : ℝ) (hr : 1<r)
    (hgap : X+r • B≤(2:ℝ) • E) :
    IsUnit (B*(1-X)*B+(1-B)) := by
  exact ProjectionCorner.clock_corner_isUnit E X B hE hB hBE r hr hgap

open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference in
theorem clock_column_spectral_endpoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (E F X V q B Z : M.toStarSubalgebra) (hE : IsStarProjection E) (hF : IsStarProjection F)
    (hEF : E*F=0) (hX : 0≤X) (hXE : X≤E)
    (hVi : star V*V=E) (hVf : V*star V=F)
    (hq : IsStarProjection q) (hB : IsStarProjection B) (hZ : IsStarProjection Z)
    (hBE : B≤E) (hZq : Z≤q) (hZB : (q-Z)*B=0)
    (hqC : q*(E+F)=pairColumn E X V*star (pairColumn E X V))
    (r : ℝ) (hr : 1<r) (hgap : X+r • B≤(2:ℝ) • E)
    (d : ℂ) (htZ : τ Z=τ B+d) (hwZ : τ (Z*(X+V*X*star V))=τ (B*X)+d) :
    Commute B X ∧ ∃ R : M.toStarSubalgebra, IsStarProjection R ∧
      Z=pairColumn E X V*B*star (pairColumn E X V)+R ∧
      (pairColumn E X V*B*star (pairColumn E X V))*R=0 ∧
      τ R=d ∧ R≤1-VonNeumannOrder.support M (1-V*X*star V) := by
  exact ProjectionDifference.clock_column_spectral_endpoint M τ htr hf E F X V q B Z hE hF hEF hX hXE hVi hVf hq hB hZ hBE hZq hZB hqC r hr hgap d htZ hwZ

open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference in
theorem matched_clock_endpoint_data
    {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Fintype I] [DecidableEq I] (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (P : Fin 6 → A) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    let X := (2:ℂ) • (P 2-P 3)-(2:ℂ) • (P 0-P 1)+(r:ℂ) • P 4
    let Y := (P 2-P 3)-(2:ℂ) • (P 0-P 1)+(r:ℂ) • P 4
    τ (P 2)=τ (P 3) ∧ P 5≤P 3 ∧ (P 3-P 5)*P 4=0 ∧
      τ (P 5)=τ (P 4)+1/(2*Fintype.card I:ℂ) ∧
      τ (P 5*(X+Y))=τ (P 4*X)+1/(2*Fintype.card I:ℂ) := by
  exact ProjectionDifference.matched_clock_endpoint_data τ htr hf P hP x π e r hr hx hx1 hrec i₀ h₀ hmatch

open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference in
theorem matched_clock_endpoint
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype I] [DecidableEq I] (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    let X := (P 2-P 3)⁺
    let Y := (P 0-P 1)⁻
    let E := support M X
    let F := support M Y
    Commute (P 4) X ∧
      ∃ V : M.toStarSubalgebra, star V*V=E ∧ V*star V=F ∧ V*X*star V=Y ∧
        let J := pairColumn E X V
        ∃ R : M.toStarSubalgebra, IsStarProjection R ∧ P 5=J*P 4*star J+R ∧
          (J*P 4*star J)*R=0 ∧ τ R=1/(2*Fintype.card I:ℂ) ∧
          R≤1-support M (1-Y) := by
  exact ProjectionDifference.matched_clock_endpoint M hfactor τ htr hf P hP x π e r hr hx hx1 hrec i₀ h₀ hmatch

open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference in
theorem clock_eigen_digit
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (E B A₀ X S : A) (hE : IsStarProjection E) (hB : IsStarProjection B)
    (hBE : B≤E) (hX : 0≤X) (hXE : X≤E) (hc : Commute B X)
    (r x y : ℝ) (hr : 1<r) (hy : 0<y) (hy1 : y≤1) (digit : Bool)
    (hscalar : y=2*x-r*(if digit then 1 else 0))
    (hrec : X=(2:ℝ) • A₀-r • B) (hES : E*S=S) (hAS : A₀*S=x • S) :
    B*S=(if digit then S else 0) ∧ X*S=y • S := by
  exact ClockDynamics.clock_eigen_digit τ hf E B A₀ X S hE hB hBE hX hXE hc r x y hr hy hy1 digit hscalar hrec hES hAS

open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference in
theorem matched_clock_transition
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype I] [DecidableEq I] (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    let A₀ := (P 0-P 1)⁺
    let X := (P 2-P 3)⁺
    let Y := (P 0-P 1)⁻
    let E := support M A₀
    let F := support M Y
    A₀≤E ∧ X≤E ∧ P 4≤E ∧ Commute (P 4) X ∧ X=(2:ℝ) • A₀-r • P 4 ∧
      E*F=0 ∧ τ E=τ F ∧
      ∃ V₀ V₁ U L : M.toStarSubalgebra,
        star V₀*V₀=E ∧ V₀*star V₀=F ∧ V₀*A₀*star V₀=Y ∧
        P 1*(E+F)=pairColumn E A₀ V₀*star (pairColumn E A₀ V₀) ∧
        star V₁*V₁=E ∧ V₁*star V₁=F ∧ V₁*X*star V₁=Y ∧
        P 3*(E+F)=pairColumn E X V₁*star (pairColumn E X V₁) ∧
        U=star V₀*V₁+(1-E) ∧ star U*U=1 ∧ U*star U=1 ∧ Commute U E ∧ A₀*U=U*X ∧
        IsStarProjection L ∧ L≤E ∧ A₀*L=L ∧ τ L=1/(2*Fintype.card I:ℂ) ∧
        P 5=pairColumn E X V₁*P 4*star (pairColumn E X V₁)+V₀*L*star V₀ := by
  exact ProjectionDifference.matched_clock_transition M hfactor τ htr hf P hP x π e r hr hx hx1 hrec i₀ h₀ hmatch

open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference in
theorem matched_clock_resolution
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype I] [DecidableEq I] (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0<x i) (hx1 : ∀ i, x i≤1) (hlevels : Function.Injective x)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hcycle : Function.Injective (fun n : Fin (Fintype.card I) => (π.symm^(n:ℕ)) i₀))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    let A₀ := (P 0-P 1)⁺
    let X := (P 2-P 3)⁺
    let Y := (P 0-P 1)⁻
    let E := support M A₀
    let F := support M Y
    ∃ V₀ V₁ U L : M.toStarSubalgebra,
      star V₀*V₀=E ∧ V₀*star V₀=F ∧ V₀*A₀*star V₀=Y ∧
      star V₁*V₁=E ∧ V₁*star V₁=F ∧ V₁*X*star V₁=Y ∧
      U=star V₀*V₁+(1-E) ∧ star U*U=1 ∧ U*star U=1 ∧
      IsStarProjection L ∧ L≤E ∧ A₀*L=L ∧ τ L=1/(2*Fintype.card I:ℂ) ∧
      P 1=pairColumn E A₀ V₀*star (pairColumn E A₀ V₀) ∧
      P 3=pairColumn E X V₁*star (pairColumn E X V₁) ∧
      P 5=pairColumn E X V₁*P 4*star (pairColumn E X V₁)+V₀*L*star V₀ ∧
      let Q := fun n : Fin (Fintype.card I) => U^(n:ℕ)*L*star (U^(n:ℕ))
      (∀ n, IsStarProjection (Q n) ∧ Q n≤E ∧
        A₀*Q n=x ((π.symm^(n:ℕ)) i₀) • Q n ∧
        P 4*Q n=(if e ((π.symm^(n:ℕ)) i₀) then Q n else 0) ∧
        τ (Q n)=1/(2*Fintype.card I:ℂ)) ∧
      (∀ i j, i≠j → Q i*Q j=0) ∧ (∑ n, Q n)=E ∧ E+F=1 ∧
      A₀=∑ n : Fin (Fintype.card I), x ((π.symm^(n:ℕ)) i₀) • Q n ∧
      P 4=∑ n : Fin (Fintype.card I), if e ((π.symm^(n:ℕ)) i₀) then Q n else 0 := by
  exact ProjectionDifference.matched_clock_resolution M hfactor τ htr hf hτ P hP x π e r hr hx hx1 hlevels hrec i₀ h₀ hcycle hmatch

open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference ProjectionCorner in
theorem exists_corner_matrix_equiv
    {A I : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Fintype I] [DecidableEq I] (L : A) (hL : IsStarProjection L) (W : I → A)
    (hWL : ∀ i, W i*L=W i)
    (hgram : ∀ i j, star (W i)*W j=if i=j then L else 0)
    (hsum : (∑ i, W i*star (W i))=1) :
    ∃ Φ : A ≃⋆ₐ[ℂ] Matrix I I (Corner L hL),
      (∀ a i j, (Φ a i j:A)=star (W i)*a*W j) ∧
      (∀ c, Φ.symm c=∑ i, ∑ j, W i*(c i j:A)*star (W j)) := by
  exact MatrixFrame.exists_corner_matrix_equiv L hL W hWL hgram hsum

open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference ProjectionCorner in
theorem normalized_corner_trace
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (L : A) (hL : IsStarProjection L) (n : ℕ) (hn : n≠0) (htL : τ L=1/(n:ℂ)) :
    ∃ σ : Corner L hL →ₗ[ℂ] ℂ,
      (∀ a, σ a=(n:ℂ)*τ (a:A)) ∧ σ 1=1 ∧
      (∀ a b, σ (a*b)=σ (b*a)) ∧
      (∀ a, 0≤σ (star a*a)) ∧ (∀ a, σ (star a*a)=0 → a=0) := by
  exact ProjectionCorner.normalized_corner_trace τ htr hf L hL n hn htL

open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference ProjectionCorner in
theorem matched_clock_matrix_coordinates
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype I] [DecidableEq I] (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0<x i) (hx1 : ∀ i, x i≤1) (hlevels : Function.Injective x)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hcycle : Function.Injective (fun n : Fin (Fintype.card I) => (π.symm^(n:ℕ)) i₀))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    let A₀ := (P 0-P 1)⁺
    let X := (P 2-P 3)⁺
    let Y := (P 0-P 1)⁻
    let E := support M A₀
    let F := support M Y
    ∃ (V₀ V₁ U L : M.toStarSubalgebra) (hL : IsStarProjection L)
      (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ]
        Matrix (Fin (Fintype.card I) ⊕ Fin (Fintype.card I))
          (Fin (Fintype.card I) ⊕ Fin (Fintype.card I)) (Corner L hL))
      (σ : Corner L hL →ₗ[ℂ] ℂ),
      star V₀*V₀=E ∧ V₀*star V₀=F ∧ V₀*A₀*star V₀=Y ∧
      star V₁*V₁=E ∧ V₁*star V₁=F ∧ V₁*X*star V₁=Y ∧
      U=star V₀*V₁+(1-E) ∧ star U*U=1 ∧ U*star U=1 ∧
      L≤E ∧ A₀*L=L ∧ τ L=1/(2*Fintype.card I:ℂ) ∧ E+F=1 ∧
      P 1=pairColumn E A₀ V₀*star (pairColumn E A₀ V₀) ∧
      P 3=pairColumn E X V₁*star (pairColumn E X V₁) ∧
      P 5=pairColumn E X V₁*P 4*star (pairColumn E X V₁)+V₀*L*star V₀ ∧
      let W : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → M.toStarSubalgebra :=
        Sum.elim (fun i => U^(i:ℕ)*L) (fun i => V₀*(U^(i:ℕ)*L))
      (∀ a i j, (Φ a i j:M.toStarSubalgebra)=star (W i)*a*W j) ∧
      (∀ c, Φ.symm c=∑ i, ∑ j, W i*(c i j:M.toStarSubalgebra)*star (W j)) ∧
      Φ A₀=Matrix.diagonal (Sum.elim
        (fun i : Fin (Fintype.card I) => (x ((π.symm^(i:ℕ)) i₀):ℂ) • (1:Corner L hL))
        (fun _ => 0)) ∧
      Φ (P 4)=Matrix.diagonal (Sum.elim
        (fun i : Fin (Fintype.card I) => if e ((π.symm^(i:ℕ)) i₀) then (1:Corner L hL) else 0)
        (fun _ => 0)) ∧
      (∀ z : Corner L hL, (∀ a : Corner L hL, Commute z a) →
        ∃ c : ℂ, z=c • (1:Corner L hL)) ∧
      (∀ a, σ a=(2*Fintype.card I:ℂ)*τ (a:M.toStarSubalgebra)) ∧ σ 1=1 ∧
      (∀ a b, σ (a*b)=σ (b*a)) ∧
      (∀ a, 0≤σ (star a*a)) ∧ (∀ a, σ (star a*a)=0 → a=0) ∧
      (∀ a, τ a=1/(2*Fintype.card I:ℂ)*(∑ i, σ (Φ a i i))) := by
  exact ProjectionDifference.matched_clock_matrix_coordinates M hfactor τ htr hf hτ P hP x π e r hr hx hx1 hlevels hrec i₀ h₀ hcycle hmatch

set_option maxHeartbeats 4000000 in
open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference ProjectionCorner OperatorCorner VonNeumannProjection in
theorem exists_von_neumann_corner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (L : M.toStarSubalgebra) (hL : IsStarProjection L) :
    let K := (L:H →L[ℂ] H).range.topologicalClosure
    ∃ (N : VonNeumannAlgebra K) (Ψ : Corner L hL ≃⋆ₐ[ℂ] N.toStarSubalgebra),
      K.starProjection=(L:H →L[ℂ] H) ∧
      ∀ a, extend K (Ψ a:K →L[ℂ] K)=((a:M.toStarSubalgebra):H →L[ℂ] H) := by
  exact OperatorCorner.exists_von_neumann_corner M L hL

set_option maxHeartbeats 4000000 in
open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference ProjectionCorner OperatorCorner VonNeumannProjection in
theorem normal_positive_of_zero_extension
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (K : Submodule ℂ H) [CompleteSpace K] (N : VonNeumannAlgebra K)
    (f : N.toStarSubalgebra →ₚ[ℂ] M.toStarSubalgebra)
    (hf : ∀ b, (f b:H →L[ℂ] H)=extend K (b:K →L[ℂ] K))
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (hτ : NormalOnPositive M τ)
    (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (c : ℝ) (hc : 0≤c)
    (hρ : ∀ b, ρ b=(c:ℂ)*τ (f b)) : NormalOnPositive N ρ := by
  exact OperatorCorner.normal_positive_of_zero_extension M K N f hf τ hτ ρ c hc hρ

set_option maxHeartbeats 4000000 in
open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference ProjectionCorner OperatorCorner VonNeumannProjection in
theorem matched_clock_von_neumann_coordinates
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype I] [DecidableEq I] (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (hnormal : VonNeumannProjection.NormalOnPositive M τ)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0<x i) (hx1 : ∀ i, x i≤1) (hlevels : Function.Injective x)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hcycle : Function.Injective (fun n : Fin (Fintype.card I) => (π.symm^(n:ℕ)) i₀))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    let A₀ := (P 0-P 1)⁺
    let X := (P 2-P 3)⁺
    let Y := (P 0-P 1)⁻
    let E := support M A₀
    let F := support M Y
    ∃ (V₀ V₁ U L : M.toStarSubalgebra) (_hL : IsStarProjection L),
      let K := (L:H →L[ℂ] H).range.topologicalClosure
      ∃ (N : VonNeumannAlgebra K)
        (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ]
          Matrix (Fin (Fintype.card I) ⊕ Fin (Fintype.card I))
            (Fin (Fintype.card I) ⊕ Fin (Fintype.card I)) N.toStarSubalgebra)
        (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
        IsFactor N ∧ VonNeumannProjection.NormalOnPositive N ρ ∧ ρ 1=1 ∧
        (∀ a b, ρ (a*b)=ρ (b*a)) ∧ (∀ a, ρ (star a*a)=0 → a=0) ∧
        K.starProjection=(L:H →L[ℂ] H) ∧
        star V₀*V₀=E ∧ V₀*star V₀=F ∧ V₀*A₀*star V₀=Y ∧
        star V₁*V₁=E ∧ V₁*star V₁=F ∧ V₁*X*star V₁=Y ∧
        U=star V₀*V₁+(1-E) ∧ star U*U=1 ∧ U*star U=1 ∧
        L≤E ∧ A₀*L=L ∧ τ L=1/(2*Fintype.card I:ℂ) ∧ E+F=1 ∧
        P 1=pairColumn E A₀ V₀*star (pairColumn E A₀ V₀) ∧
        P 3=pairColumn E X V₁*star (pairColumn E X V₁) ∧
        P 5=pairColumn E X V₁*P 4*star (pairColumn E X V₁)+V₀*L*star V₀ ∧
        let W : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → M.toStarSubalgebra :=
          Sum.elim (fun i => U^(i:ℕ)*L) (fun i => V₀*(U^(i:ℕ)*L))
        (∀ a i j, extend K (Φ a i j:K →L[ℂ] K)=
          (star (W i)*a*W j:M.toStarSubalgebra)) ∧
        Φ A₀=Matrix.diagonal (Sum.elim
          (fun i : Fin (Fintype.card I) => (x ((π.symm^(i:ℕ)) i₀):ℂ) • (1:N.toStarSubalgebra))
          (fun _ => 0)) ∧
        Φ (P 4)=Matrix.diagonal (Sum.elim
          (fun i : Fin (Fintype.card I) => if e ((π.symm^(i:ℕ)) i₀) then (1:N.toStarSubalgebra) else 0)
          (fun _ => 0)) ∧
        (∀ a, τ a=1/(2*Fintype.card I:ℂ)*(∑ i, ρ (Φ a i i))) := by
  exact ProjectionDifference.matched_clock_von_neumann_coordinates M hfactor τ htr hf hτ hnormal P hP x π e r hr hx hx1 hlevels hrec i₀ h₀ hcycle hmatch

set_option maxHeartbeats 4000000 in
open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference ProjectionCorner OperatorCorner in
theorem matched_clock_pair_columns
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype I] [DecidableEq I] (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0<x i) (hx1 : ∀ i, x i≤1) (hlevels : Function.Injective x)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hcycle : Function.Injective (fun n : Fin (Fintype.card I) => (π.symm^(n:ℕ)) i₀))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    let A₀ := (P 0-P 1)⁺
    let X := (P 2-P 3)⁺
    let Y := (P 0-P 1)⁻
    let E := support M A₀
    let F := support M Y
    ∃ V₀ V₁ U L : M.toStarSubalgebra,
      star V₀*V₀=E ∧ V₀*star V₀=F ∧ V₀*A₀*star V₀=Y ∧
      star V₁*V₁=E ∧ V₁*star V₁=F ∧ V₁*X*star V₁=Y ∧
      U=star V₀*V₁+(1-E) ∧ star U*U=1 ∧ U*star U=1 ∧
      IsStarProjection L ∧ L≤E ∧ A₀*L=L ∧ τ L=1/(2*Fintype.card I:ℂ) ∧
      P 1=pairColumn E A₀ V₀*star (pairColumn E A₀ V₀) ∧
      P 3=pairColumn E X V₁*star (pairColumn E X V₁) ∧
      P 5=pairColumn E X V₁*P 4*star (pairColumn E X V₁)+V₀*L*star V₀ ∧
      let Q := fun n : Fin (Fintype.card I) => U^(n:ℕ)*L*star (U^(n:ℕ))
      (∀ n, IsStarProjection (Q n) ∧ Q n≤E ∧
        A₀*Q n=x ((π.symm^(n:ℕ)) i₀) • Q n ∧
        P 4*Q n=(if e ((π.symm^(n:ℕ)) i₀) then Q n else 0) ∧
        τ (Q n)=1/(2*Fintype.card I:ℂ)) ∧
      (∀ i j, i≠j → Q i*Q j=0) ∧ (∑ n, Q n)=E ∧ E+F=1 ∧
      A₀=∑ n : Fin (Fintype.card I), x ((π.symm^(n:ℕ)) i₀) • Q n ∧
      P 4=(∑ n : Fin (Fintype.card I), if e ((π.symm^(n:ℕ)) i₀) then Q n else 0) ∧
      let z : Fin (Fintype.card I) → ℝ := fun i => x ((π.symm^(i:ℕ)) i₀)
      P 0=∑ i, (Real.sqrt ((1+z i)/2) • Q i+Real.sqrt ((1-z i)/2) • (V₀*Q i))*
        star (Real.sqrt ((1+z i)/2) • Q i+Real.sqrt ((1-z i)/2) • (V₀*Q i)) ∧
      P 1=∑ i, (Real.sqrt ((1-z i)/2) • Q i+Real.sqrt ((1+z i)/2) • (V₀*Q i))*
        star (Real.sqrt ((1-z i)/2) • Q i+Real.sqrt ((1+z i)/2) • (V₀*Q i)) := by
  exact ProjectionDifference.matched_clock_pair_columns M hfactor τ htr hf hτ P hP x π e r hr hx hx1 hlevels hrec i₀ h₀ hcycle hmatch

set_option maxHeartbeats 4000000 in
open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference ProjectionCorner OperatorCorner in
theorem matched_clock_first_pair_coordinates
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype I] [DecidableEq I] (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0<x i) (hx1 : ∀ i, x i≤1) (hlevels : Function.Injective x)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hcycle : Function.Injective (fun n : Fin (Fintype.card I) => (π.symm^(n:ℕ)) i₀))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    let A₀ := (P 0-P 1)⁺
    let X := (P 2-P 3)⁺
    let Y := (P 0-P 1)⁻
    let E := support M A₀
    let F := support M Y
    ∃ (V₀ V₁ U L : M.toStarSubalgebra) (hL : IsStarProjection L)
      (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ]
        Matrix (Fin (Fintype.card I) ⊕ Fin (Fintype.card I))
          (Fin (Fintype.card I) ⊕ Fin (Fintype.card I)) (Corner L hL))
      (σ : Corner L hL →ₗ[ℂ] ℂ),
      star V₀*V₀=E ∧ V₀*star V₀=F ∧ V₀*A₀*star V₀=Y ∧
      star V₁*V₁=E ∧ V₁*star V₁=F ∧ V₁*X*star V₁=Y ∧
      U=star V₀*V₁+(1-E) ∧ star U*U=1 ∧ U*star U=1 ∧
      L≤E ∧ A₀*L=L ∧ τ L=1/(2*Fintype.card I:ℂ) ∧ E+F=1 ∧
      P 1=pairColumn E A₀ V₀*star (pairColumn E A₀ V₀) ∧
      P 3=pairColumn E X V₁*star (pairColumn E X V₁) ∧
      P 5=pairColumn E X V₁*P 4*star (pairColumn E X V₁)+V₀*L*star V₀ ∧
      let W : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → M.toStarSubalgebra :=
        Sum.elim (fun i => U^(i:ℕ)*L) (fun i => V₀*(U^(i:ℕ)*L))
      (∀ a i j, (Φ a i j:M.toStarSubalgebra)=star (W i)*a*W j) ∧
      (∀ c, Φ.symm c=∑ i, ∑ j, W i*(c i j:M.toStarSubalgebra)*star (W j)) ∧
      Φ A₀=Matrix.diagonal (Sum.elim
        (fun i : Fin (Fintype.card I) => (x ((π.symm^(i:ℕ)) i₀):ℂ) • (1:Corner L hL))
        (fun _ => 0)) ∧
      Φ (P 4)=Matrix.diagonal (Sum.elim
        (fun i : Fin (Fintype.card I) => if e ((π.symm^(i:ℕ)) i₀) then (1:Corner L hL) else 0)
        (fun _ => 0)) ∧
      (∀ z : Corner L hL, (∀ a : Corner L hL, Commute z a) →
        ∃ c : ℂ, z=c • (1:Corner L hL)) ∧
      (∀ a, σ a=(2*Fintype.card I:ℂ)*τ (a:M.toStarSubalgebra)) ∧ σ 1=1 ∧
      (∀ a b, σ (a*b)=σ (b*a)) ∧
      (∀ a, 0≤σ (star a*a)) ∧ (∀ a, σ (star a*a)=0 → a=0) ∧
      (∀ a, τ a=1/(2*Fintype.card I:ℂ)*(∑ i, σ (Φ a i i))) ∧
      let z : Fin (Fintype.card I) → ℝ := fun i => x ((π.symm^(i:ℕ)) i₀)
      Φ (P 0)=(fun i j => ClockScalar.p z (Equiv.refl _) i j • (1:Corner L hL)) ∧
      Φ (P 1)=(fun i j => ClockScalar.q z (Equiv.refl _) i j • (1:Corner L hL)) := by
  exact ProjectionDifference.matched_clock_first_pair_coordinates M hfactor τ htr hf hτ P hP x π e r hr hx hx1 hlevels hrec i₀ h₀ hcycle hmatch

set_option maxHeartbeats 4000000 in
open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference ProjectionCorner OperatorCorner in
theorem matched_clock_first_pair_von_neumann_coordinates
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype I] [DecidableEq I] (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (hnormal : VonNeumannProjection.NormalOnPositive M τ)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0<x i) (hx1 : ∀ i, x i≤1) (hlevels : Function.Injective x)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hcycle : Function.Injective (fun n : Fin (Fintype.card I) => (π.symm^(n:ℕ)) i₀))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    let A₀ := (P 0-P 1)⁺
    let X := (P 2-P 3)⁺
    let Y := (P 0-P 1)⁻
    let E := support M A₀
    let F := support M Y
    ∃ (V₀ V₁ U L : M.toStarSubalgebra) (_hL : IsStarProjection L),
      let K := (L:H →L[ℂ] H).range.topologicalClosure
      ∃ (N : VonNeumannAlgebra K)
        (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ]
          Matrix (Fin (Fintype.card I) ⊕ Fin (Fintype.card I))
            (Fin (Fintype.card I) ⊕ Fin (Fintype.card I)) N.toStarSubalgebra)
        (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
        IsFactor N ∧ VonNeumannProjection.NormalOnPositive N ρ ∧ ρ 1=1 ∧
        (∀ a b, ρ (a*b)=ρ (b*a)) ∧ (∀ a, ρ (star a*a)=0 → a=0) ∧
        K.starProjection=(L:H →L[ℂ] H) ∧
        star V₀*V₀=E ∧ V₀*star V₀=F ∧ V₀*A₀*star V₀=Y ∧
        star V₁*V₁=E ∧ V₁*star V₁=F ∧ V₁*X*star V₁=Y ∧
        U=star V₀*V₁+(1-E) ∧ star U*U=1 ∧ U*star U=1 ∧
        L≤E ∧ A₀*L=L ∧ τ L=1/(2*Fintype.card I:ℂ) ∧ E+F=1 ∧
        P 1=pairColumn E A₀ V₀*star (pairColumn E A₀ V₀) ∧
        P 3=pairColumn E X V₁*star (pairColumn E X V₁) ∧
        P 5=pairColumn E X V₁*P 4*star (pairColumn E X V₁)+V₀*L*star V₀ ∧
        let W : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → M.toStarSubalgebra :=
          Sum.elim (fun i => U^(i:ℕ)*L) (fun i => V₀*(U^(i:ℕ)*L))
        (∀ a i j, extend K (Φ a i j:K →L[ℂ] K)=
          (star (W i)*a*W j:M.toStarSubalgebra)) ∧
        Φ A₀=Matrix.diagonal (Sum.elim
          (fun i : Fin (Fintype.card I) => (x ((π.symm^(i:ℕ)) i₀):ℂ) • (1:N.toStarSubalgebra))
          (fun _ => 0)) ∧
        Φ (P 4)=Matrix.diagonal (Sum.elim
          (fun i : Fin (Fintype.card I) => if e ((π.symm^(i:ℕ)) i₀) then (1:N.toStarSubalgebra) else 0)
          (fun _ => 0)) ∧
        (∀ a, τ a=1/(2*Fintype.card I:ℂ)*(∑ i, ρ (Φ a i i))) ∧
        let z : Fin (Fintype.card I) → ℝ := fun i => x ((π.symm^(i:ℕ)) i₀)
        Φ (P 0)=(fun i j => ClockScalar.p z (Equiv.refl _) i j • (1:N.toStarSubalgebra)) ∧
        Φ (P 1)=(fun i j => ClockScalar.q z (Equiv.refl _) i j • (1:N.toStarSubalgebra)) := by
  exact ProjectionDifference.matched_clock_first_pair_von_neumann_coordinates M hfactor τ htr hf hτ hnormal P hP x π e r hr hx hx1 hlevels hrec i₀ h₀ hcycle hmatch

set_option maxHeartbeats 4000000 in
open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference ProjectionCorner OperatorCorner in
theorem matched_clock_second_pair_columns
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype I] [DecidableEq I] (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0<x i) (hx1 : ∀ i, x i≤1) (hlevels : Function.Injective x)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hcycle : Function.Injective (fun n : Fin (Fintype.card I) => (π.symm^(n:ℕ)) i₀))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    let A₀ := (P 0-P 1)⁺
    let X := (P 2-P 3)⁺
    let Y := (P 0-P 1)⁻
    let E := support M A₀
    let F := support M Y
    ∃ V₀ V₁ U L : M.toStarSubalgebra,
      star V₀*V₀=E ∧ V₀*star V₀=F ∧ V₀*A₀*star V₀=Y ∧
      star V₁*V₁=E ∧ V₁*star V₁=F ∧ V₁*X*star V₁=Y ∧
      U=star V₀*V₁+(1-E) ∧ star U*U=1 ∧ U*star U=1 ∧
      IsStarProjection L ∧ L≤E ∧ A₀*L=L ∧ τ L=1/(2*Fintype.card I:ℂ) ∧
      P 1=pairColumn E A₀ V₀*star (pairColumn E A₀ V₀) ∧
      P 3=pairColumn E X V₁*star (pairColumn E X V₁) ∧
      P 5=pairColumn E X V₁*P 4*star (pairColumn E X V₁)+V₀*L*star V₀ ∧
      let Q := fun n : Fin (Fintype.card I) => U^(n:ℕ)*L*star (U^(n:ℕ))
      (∀ n, IsStarProjection (Q n) ∧ Q n≤E ∧
        A₀*Q n=x ((π.symm^(n:ℕ)) i₀) • Q n ∧
        P 4*Q n=(if e ((π.symm^(n:ℕ)) i₀) then Q n else 0) ∧
        τ (Q n)=1/(2*Fintype.card I:ℂ)) ∧
      (∀ i j, i≠j → Q i*Q j=0) ∧ (∑ n, Q n)=E ∧ E+F=1 ∧
      A₀=∑ n : Fin (Fintype.card I), x ((π.symm^(n:ℕ)) i₀) • Q n ∧
      P 4=(∑ n : Fin (Fintype.card I), if e ((π.symm^(n:ℕ)) i₀) then Q n else 0) ∧
      let z : Fin (Fintype.card I) → ℝ := fun i => x ((π.symm^(i:ℕ)) i₀)
      P 0=∑ i, (Real.sqrt ((1+z i)/2) • Q i+Real.sqrt ((1-z i)/2) • (V₀*Q i))*
        star (Real.sqrt ((1+z i)/2) • Q i+Real.sqrt ((1-z i)/2) • (V₀*Q i)) ∧
      P 1=∑ i, (Real.sqrt ((1-z i)/2) • Q i+Real.sqrt ((1+z i)/2) • (V₀*Q i))*
        star (Real.sqrt ((1-z i)/2) • Q i+Real.sqrt ((1+z i)/2) • (V₀*Q i)) ∧
      let t : Fin (Fintype.card I) → ℝ := fun i => x ((π.symm^((i:ℕ)+1)) i₀)
      P 2=∑ i, (Real.sqrt ((1+t i)/2) • Q i+Real.sqrt ((1-t i)/2) • (V₁*Q i))*
        star (Real.sqrt ((1+t i)/2) • Q i+Real.sqrt ((1-t i)/2) • (V₁*Q i)) ∧
      P 3=∑ i, (Real.sqrt ((1-t i)/2) • Q i+Real.sqrt ((1+t i)/2) • (V₁*Q i))*
        star (Real.sqrt ((1-t i)/2) • Q i+Real.sqrt ((1+t i)/2) • (V₁*Q i)) ∧
      P 5=(∑ i : Fin (Fintype.card I), if e ((π.symm^(i:ℕ)) i₀) then
        (Real.sqrt ((1-t i)/2) • Q i+Real.sqrt ((1+t i)/2) • (V₁*Q i))*
        star (Real.sqrt ((1-t i)/2) • Q i+Real.sqrt ((1+t i)/2) • (V₁*Q i)) else 0)+
          V₀*L*star V₀ ∧
      V₀*U=V₁ ∧ U^Fintype.card I*L*star (U^Fintype.card I)=L ∧
      (π.symm^Fintype.card I) i₀=i₀ ∧
      e ((π.symm^(Fintype.card I-1)) i₀)=false ∧
      ∀ n : Fin (Fintype.card I), (n:ℕ)+1=Fintype.card I →
        let C := Real.sqrt ((1+t n)/2) • Q n+Real.sqrt ((1-t n)/2) • (V₁*Q n)
        let D := Real.sqrt ((1-t n)/2) • Q n+Real.sqrt ((1+t n)/2) • (V₁*Q n)
        C*star C=Q n ∧ D*star D=V₀*L*star V₀ ∧
          (if e ((π.symm^(n:ℕ)) i₀) then D*star D else 0)=0 := by
  exact ProjectionDifference.matched_clock_second_pair_columns M hfactor τ htr hf hτ P hP x π e r hr hx hx1 hlevels hrec i₀ h₀ hcycle hmatch

set_option maxHeartbeats 4000000 in
open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference ProjectionCorner OperatorCorner in
theorem matched_clock_six_coordinates
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype I] [DecidableEq I] (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0<x i) (hx1 : ∀ i, x i≤1) (hlevels : Function.Injective x)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hcycle : Function.Injective (fun n : Fin (Fintype.card I) => (π.symm^(n:ℕ)) i₀))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    let A₀ := (P 0-P 1)⁺
    let X := (P 2-P 3)⁺
    let Y := (P 0-P 1)⁻
    let E := support M A₀
    let F := support M Y
    ∃ (V₀ V₁ U L : M.toStarSubalgebra) (hL : IsStarProjection L)
      (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ]
        Matrix (Fin (Fintype.card I) ⊕ Fin (Fintype.card I))
          (Fin (Fintype.card I) ⊕ Fin (Fintype.card I)) (Corner L hL))
      (σ : Corner L hL →ₗ[ℂ] ℂ),
      star V₀*V₀=E ∧ V₀*star V₀=F ∧ V₀*A₀*star V₀=Y ∧
      star V₁*V₁=E ∧ V₁*star V₁=F ∧ V₁*X*star V₁=Y ∧
      U=star V₀*V₁+(1-E) ∧ star U*U=1 ∧ U*star U=1 ∧
      L≤E ∧ A₀*L=L ∧ τ L=1/(2*Fintype.card I:ℂ) ∧ E+F=1 ∧
      P 1=pairColumn E A₀ V₀*star (pairColumn E A₀ V₀) ∧
      P 3=pairColumn E X V₁*star (pairColumn E X V₁) ∧
      P 5=pairColumn E X V₁*P 4*star (pairColumn E X V₁)+V₀*L*star V₀ ∧
      let W : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → M.toStarSubalgebra :=
        Sum.elim (fun i => U^(i:ℕ)*L) (fun i => V₀*(U^(i:ℕ)*L))
      (∀ a i j, (Φ a i j:M.toStarSubalgebra)=star (W i)*a*W j) ∧
      (∀ c, Φ.symm c=∑ i, ∑ j, W i*(c i j:M.toStarSubalgebra)*star (W j)) ∧
      Φ A₀=Matrix.diagonal (Sum.elim
        (fun i : Fin (Fintype.card I) => (x ((π.symm^(i:ℕ)) i₀):ℂ) • (1:Corner L hL))
        (fun _ => 0)) ∧
      Φ (P 4)=Matrix.diagonal (Sum.elim
        (fun i : Fin (Fintype.card I) => if e ((π.symm^(i:ℕ)) i₀) then (1:Corner L hL) else 0)
        (fun _ => 0)) ∧
      (∀ z : Corner L hL, (∀ a : Corner L hL, Commute z a) →
        ∃ c : ℂ, z=c • (1:Corner L hL)) ∧
      (∀ a, σ a=(2*Fintype.card I:ℂ)*τ (a:M.toStarSubalgebra)) ∧ σ 1=1 ∧
      (∀ a b, σ (a*b)=σ (b*a)) ∧
      (∀ a, 0≤σ (star a*a)) ∧ (∀ a, σ (star a*a)=0 → a=0) ∧
      (∀ a, τ a=1/(2*Fintype.card I:ℂ)*(∑ i, σ (Φ a i i))) ∧
      let z : Fin (Fintype.card I) → ℝ := fun i => x ((π.symm^(i:ℕ)) i₀)
      Φ (P 0)=(fun i j => ClockScalar.p z (Equiv.refl _) i j • (1:Corner L hL)) ∧
      Φ (P 1)=(fun i j => ClockScalar.q z (Equiv.refl _) i j • (1:Corner L hL)) ∧
      Φ (P 2)=(fun i j => ClockScalar.p z (finRotate (Fintype.card I)).symm i j • (1:Corner L hL)) ∧
      Φ (P 3)=(fun i j => ClockScalar.q z (finRotate (Fintype.card I)).symm i j • (1:Corner L hL)) ∧
      Φ (P 5)=(fun i j => ClockScalar.Z z (finRotate (Fintype.card I)).symm
        (fun i => e ((π.symm^(i:ℕ)) i₀)) ⟨0,Fintype.card_pos_iff.mpr ⟨i₀⟩⟩ i j • (1:Corner L hL)) := by
  exact ProjectionDifference.matched_clock_six_coordinates M hfactor τ htr hf hτ P hP x π e r hr hx hx1 hlevels hrec i₀ h₀ hcycle hmatch

set_option maxHeartbeats 4000000 in
open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference ProjectionCorner OperatorCorner in
theorem matched_clock_six_von_neumann_coordinates
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype I] [DecidableEq I] (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (hnormal : VonNeumannProjection.NormalOnPositive M τ)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0<x i) (hx1 : ∀ i, x i≤1) (hlevels : Function.Injective x)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hcycle : Function.Injective (fun n : Fin (Fintype.card I) => (π.symm^(n:ℕ)) i₀))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    let A₀ := (P 0-P 1)⁺
    let X := (P 2-P 3)⁺
    let Y := (P 0-P 1)⁻
    let E := support M A₀
    let F := support M Y
    ∃ (V₀ V₁ U L : M.toStarSubalgebra) (_hL : IsStarProjection L),
      let K := (L:H →L[ℂ] H).range.topologicalClosure
      ∃ (N : VonNeumannAlgebra K)
        (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ]
          Matrix (Fin (Fintype.card I) ⊕ Fin (Fintype.card I))
            (Fin (Fintype.card I) ⊕ Fin (Fintype.card I)) N.toStarSubalgebra)
        (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
        IsFactor N ∧ VonNeumannProjection.NormalOnPositive N ρ ∧ ρ 1=1 ∧
        (∀ a b, ρ (a*b)=ρ (b*a)) ∧ (∀ a, ρ (star a*a)=0 → a=0) ∧
        K.starProjection=(L:H →L[ℂ] H) ∧
        star V₀*V₀=E ∧ V₀*star V₀=F ∧ V₀*A₀*star V₀=Y ∧
        star V₁*V₁=E ∧ V₁*star V₁=F ∧ V₁*X*star V₁=Y ∧
        U=star V₀*V₁+(1-E) ∧ star U*U=1 ∧ U*star U=1 ∧
        L≤E ∧ A₀*L=L ∧ τ L=1/(2*Fintype.card I:ℂ) ∧ E+F=1 ∧
        P 1=pairColumn E A₀ V₀*star (pairColumn E A₀ V₀) ∧
        P 3=pairColumn E X V₁*star (pairColumn E X V₁) ∧
        P 5=pairColumn E X V₁*P 4*star (pairColumn E X V₁)+V₀*L*star V₀ ∧
        let W : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → M.toStarSubalgebra :=
          Sum.elim (fun i => U^(i:ℕ)*L) (fun i => V₀*(U^(i:ℕ)*L))
        (∀ a i j, extend K (Φ a i j:K →L[ℂ] K)=
          (star (W i)*a*W j:M.toStarSubalgebra)) ∧
        Φ A₀=Matrix.diagonal (Sum.elim
          (fun i : Fin (Fintype.card I) => (x ((π.symm^(i:ℕ)) i₀):ℂ) • (1:N.toStarSubalgebra))
          (fun _ => 0)) ∧
        Φ (P 4)=Matrix.diagonal (Sum.elim
          (fun i : Fin (Fintype.card I) => if e ((π.symm^(i:ℕ)) i₀) then (1:N.toStarSubalgebra) else 0)
          (fun _ => 0)) ∧
        (∀ a, τ a=1/(2*Fintype.card I:ℂ)*(∑ i, ρ (Φ a i i))) ∧
        let z : Fin (Fintype.card I) → ℝ := fun i => x ((π.symm^(i:ℕ)) i₀)
        Φ (P 0)=(fun i j => ClockScalar.p z (Equiv.refl _) i j • (1:N.toStarSubalgebra)) ∧
        Φ (P 1)=(fun i j => ClockScalar.q z (Equiv.refl _) i j • (1:N.toStarSubalgebra)) ∧
        Φ (P 2)=(fun i j => ClockScalar.p z (finRotate (Fintype.card I)).symm i j • (1:N.toStarSubalgebra)) ∧
        Φ (P 3)=(fun i j => ClockScalar.q z (finRotate (Fintype.card I)).symm i j • (1:N.toStarSubalgebra)) ∧
        Φ (P 5)=(fun i j => ClockScalar.Z z (finRotate (Fintype.card I)).symm
          (fun i => e ((π.symm^(i:ℕ)) i₀)) ⟨0,Fintype.card_pos_iff.mpr ⟨i₀⟩⟩ i j • (1:N.toStarSubalgebra)) := by
  exact ProjectionDifference.matched_clock_six_von_neumann_coordinates M hfactor τ htr hf hτ hnormal P hP x π e r hr hx hx1 hlevels hrec i₀ h₀ hcycle hmatch

set_option maxHeartbeats 4000000 in
open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference BinaryWord in
theorem matched_clock_original_coordinates
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype I] [DecidableEq I] (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (hnormal : VonNeumannProjection.NormalOnPositive M τ)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0<x i) (hx1 : ∀ i, x i≤1) (hlevels : Function.Injective x)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hcycle : Function.Injective (fun n : Fin (Fintype.card I) => (π.symm^(n:ℕ)) i₀))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    ∃ (L : M.toStarSubalgebra) (_hL : IsStarProjection L),
      let K := (L:H →L[ℂ] H).range.topologicalClosure
      ∃ (N : VonNeumannAlgebra K)
        (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Matrix (I ⊕ I) (I ⊕ I) N.toStarSubalgebra)
        (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
        IsFactor N ∧ VonNeumannProjection.NormalOnPositive N ρ ∧ ρ 1=1 ∧
        (∀ a b, ρ (a*b)=ρ (b*a)) ∧ (∀ a, ρ (star a*a)=0 → a=0) ∧
        (∀ a, τ a=1/(2*Fintype.card I:ℂ)*(∑ i, ρ (Φ a i i))) ∧
        (∀ a : Fin 6, Φ (P a)=(fun i j => ClockScalar.allSix x π e i₀ a i j • (1:N.toStarSubalgebra))) := by
  exact ProjectionDifference.matched_clock_original_coordinates M hfactor τ htr hf hτ hnormal P hP x π e r hr hx hx1 hlevels hrec i₀ h₀ hcycle hmatch

set_option maxHeartbeats 4000000 in
open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference BinaryWord in
theorem primitive_cyclic_scalar_data (k : ℕ) (e : Fin k → Bool)
    (hp : Primitive k (finRotate k) e)
    (hzero : ∃ i, e i=false) (hone : ∃ i, e i=true) :
    ∃ (r : ℝ) (x : Fin k → ℝ) (i₀ : Fin k),
      r=((2^k-1:ℕ):ℝ)/(numeral (orbitWord k (finRotate k) e i₀):ℝ) ∧
      (∀ i, x i=(numeral (orbitWord k (finRotate k) e i):ℝ)/
        (numeral (orbitWord k (finRotate k) e i₀):ℝ)) ∧
      1<r ∧ r<2 ∧ (∀ i, 0<x i) ∧ (∀ i, x i≤1) ∧ Function.Injective x ∧
      (∀ i, x (finRotate k i)=2*x i-r*(if e i then 1 else 0)) ∧ x i₀=1 ∧
      Function.Injective (fun n : Fin k => (finRotate k^(n:ℕ)) i₀) := by
  exact BinaryWord.primitive_cyclic_scalar_data k e hp hzero hone

set_option maxHeartbeats 4000000 in
open scoped ComplexOrder CStarAlgebra in
open VonNeumannOrder VonNeumannFactor ProjectionDifference BinaryWord in
theorem primitive_word_clock_rigidity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (k : ℕ) (e : Fin k → Bool)
    (hp : Primitive k (finRotate k) e)
    (hzero : ∃ i, e i=false) (hone : ∃ i, e i=true) :
    ∃ (r : ℝ) (x : Fin k → ℝ) (i₀ : Fin k),
      r=((2^k-1:ℕ):ℝ)/(numeral (orbitWord k (finRotate k) e i₀):ℝ) ∧
      (∀ i, x i=(numeral (orbitWord k (finRotate k) e i):ℝ)/
        (numeral (orbitWord k (finRotate k) e i₀):ℝ)) ∧
      1<r ∧ r<2 ∧ (∀ i, 0<x i) ∧ (∀ i, x i≤1) ∧ Function.Injective x ∧
      (∀ i, x (finRotate k i)=2*x i-r*(if e i then 1 else 0)) ∧ x i₀=1 ∧
      ∀ (M : VonNeumannAlgebra H), IsFactor M →
        ∀ (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ),
        (∀ a b, τ (a*b)=τ (b*a)) → (∀ a, τ (star a*a)=0 → a=0) → τ 1=1 →
        VonNeumannProjection.NormalOnPositive M τ →
        ∀ (P : Fin 6 → M.toStarSubalgebra), (∀ i, IsStarProjection (P i)) →
        (∀ i j, τ (P i*P j)=ClockScalar.trace
          (ClockScalar.allSix x (finRotate k).symm e i₀ i*ClockScalar.allSix x (finRotate k).symm e i₀ j)) →
        ∃ (L : M.toStarSubalgebra) (_hL : IsStarProjection L),
          let K := (L:H →L[ℂ] H).range.topologicalClosure
          ∃ (N : VonNeumannAlgebra K)
            (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) N.toStarSubalgebra)
            (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
            IsFactor N ∧ VonNeumannProjection.NormalOnPositive N ρ ∧ ρ 1=1 ∧
            (∀ a b, ρ (a*b)=ρ (b*a)) ∧ (∀ a, ρ (star a*a)=0 → a=0) ∧
            (∀ a, τ a=1/(2*k:ℂ)*(∑ i, ρ (Φ a i i))) ∧
            (∀ a : Fin 6, Φ (P a)=(fun i j =>
              ClockScalar.allSix x (finRotate k).symm e i₀ a i j • (1:N.toStarSubalgebra))) := by
  exact ProjectionDifference.primitive_word_clock_rigidity k e hp hzero hone

open Filter in
open scoped Topology in
theorem dyadic_kernel :
    (∀ d : ℕ, Tendsto (fun y : ℝ => Real.sqrt (y*((1/2:ℝ)^d*y))*
      weightKernel 256 y ((1/2:ℝ)^d*y)) (𝓝[>] 0) (𝓝 (dyadicKernelLimit d))) ∧
    dyadicKernelLimit 8 > dyadicKernelLimit 0 ∧ dyadicKernelLimit 0 > 0 ∧
    Tendsto dyadicKernelLimit atTop (𝓝 0) := by
  exact SynchronousBinary.dyadic_kernel

open Filter in
open scoped Topology in
open PeriodicKernel in
theorem period_pairings (a b : ℕ) :
    Tendsto (fun N : ℕ => Real.sqrt (level (N+a)*level (N+b))*pairing (N+a) (N+b))
      atTop (𝓝 (dyadicKernelLimit (Nat.dist a b))) := by
  exact PeriodicKernel.period_pairings a b

open PeriodicKernel in
theorem kernel_inertia (p : ℕ) (hp : 0<p) :
    ∃ (S : Finset ℕ) (Vpos Vneg : Submodule ℝ AtomicFunctional),
      (∀ l∈S, 3≤l) ∧ Vpos≤orbitSpan S ∧ Vneg≤orbitSpan S ∧
      Module.finrank ℝ Vpos=p ∧ Module.finrank ℝ Vneg=p ∧
      (∀ μ∈Vpos, μ≠0 → 0<kernelForm μ μ) ∧
      (∀ μ∈Vneg, μ≠0 → kernelForm μ μ<0) := by
  exact PeriodicKernel.kernel_inertia p hp

open scoped BigOperators in
open PeriodicKernel in
theorem weight_mixtures (m : ℕ) (Q : Fin m → Fin m → ℝ) (hQ : ∀ i j, Q i j=Q j i) :
    ∃ (S : Finset ℕ) (a : Fin m → S → ℝ) (z c₀ α : ℝ),
      S.Nonempty ∧ (∀ l∈S, 3≤l) ∧ (∀ j l, 0<a j l) ∧ (∀ j, ∑ l, a j l=1) ∧
      0<z ∧ 0<α ∧ (∀ j, mixture S (a j) (fun x => 1+rho x)=z) ∧
      (∀ i j, kernelForm (mixture S (a i)) (mixture S (a j))/z^2=c₀+α*Q i j) := by
  exact PeriodicKernel.weight_mixtures m Q hQ

open BinaryWord in
theorem periodic_fraction_common_prefix (p v w : List Bool)
    (hv : 0<(p++v).length) (hw : 0<(p++w).length) :
    |periodicFraction (p++v)-periodicFraction (p++w)|≤1/(2:ℝ)^p.length := by
  exact BinaryWord.periodicFraction_common_prefix p v w hv hw

open scoped BigOperators in
open IntervalWord in
theorem interval_word_lengths (m : ℕ) (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 0<l) (hp : ∀ j l, l∈S → 0≤p j l)
    (hsum : ∀ j, ∑ l∈S, p j l=1) :
    ∀ R : ℕ, (true∈word m S p R ∧ false∈word m S p R) ∧
      (∀ j : Fin m, |((interval S (p j) R (j.val == 0)).length:ℝ)-(R:ℝ)^2|≤
        3*(R:ℝ)+7+∑ l∈S, (l:ℝ)) ∧
      |((word m S p R).length:ℝ)-(m:ℝ)*(R:ℝ)^2|≤
        (m:ℝ)*(3*(R:ℝ)+7+∑ l∈S, (l:ℝ)) := by
  intro R
  exact ⟨IntervalWord.word_mixed m hm S p R,
    fun j => IntervalWord.interval_length_error S (p j) R _ hS (hp j) (hsum j),
    IntervalWord.word_length_error m S p R hS hp hsum⟩

open Filter in
open scoped Topology BigOperators in
open IntervalWord in
theorem interval_word_block_proportions (S : Finset ℕ) (p : ℕ → ℝ) (first : Bool)
    (hS : ∀ l∈S, 0<l) (hp : ∀ l∈S, 0≤p l) (hsum : ∑ l∈S, p l=1) :
    Tendsto (fun R : ℕ => ((interval S p R first).length:ℝ)/(R:ℝ)^2) atTop (𝓝 1) ∧
    ∀ l∈S, Tendsto (fun R : ℕ => ((repetitions (p l) l R:ℝ)*l)/(interval S p R first).length)
      atTop (𝓝 (p l)) := by
  exact ⟨IntervalWord.interval_length_ratio S p first hS hp hsum,
    fun l hl => IntervalWord.period_block_interval_ratio S p first hS hp hsum l hl⟩

open BinaryWord IntervalWord in
theorem interval_word_marker_bounds :
    (∀ (R : ℕ) (t : List Bool),
      |periodicFraction (markerPrefix R++t)-23/28|≤1/(2:ℝ)^(3+3*R)) ∧
    (∀ (a b : Bool) (t : List Bool), (a≠true ∨ b≠true) →
      periodicFraction (a::b::t)≤3/4) := by
  exact ⟨IntervalWord.markerPrefix_fraction_error,IntervalWord.nonmarker_fraction_bound⟩

open IntervalWord BinaryWord in
theorem interval_word_primitivity (m : ℕ) (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ) :
    Primitive (word m S p R).length (finRotate (word m S p R).length) (word m S p R).get ∧
      true∈word m S p R ∧ false∈word m S p R := by
  exact ⟨IntervalWord.word_primitive m hm S p R hS,IntervalWord.word_mixed m hm S p R⟩

open Filter in
open scoped Topology in
open IntervalWord BinaryWord in
theorem interval_word_maximum (m : ℕ) (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) :
    (∀ R : ℕ, 25/32≤periodicFraction (word m S p R) ∧ periodicFraction (word m S p R)≤1 ∧
      (∀ i : Fin (word m S p R).length,
        periodicFraction ((word m S p R).rotate i.val)≤periodicFraction (word m S p R)) ∧
      (∀ i : Fin (word m S p R).length, i.val≠0 →
        periodicFraction ((word m S p R).rotate i.val)<periodicFraction (word m S p R))) ∧
    (∀ R : ℕ, |periodicFraction (word m S p R)-23/28|≤1/(2:ℝ)^(3+3*R)) ∧
    Tendsto (fun R : ℕ => periodicFraction (word m S p R)) atTop (𝓝 (23/28)) := by
  refine ⟨?_,IntervalWord.word_maximum_error m hm S p,IntervalWord.word_maximum_limit m hm S p⟩
  intro R
  obtain ⟨hlo,hhi⟩ := IntervalWord.word_maximum_bounds m hm S p R
  exact ⟨hlo,hhi,fun i => IntervalWord.word_rotation_le m hm S p R hS i.val i.isLt,
    fun i hi => IntervalWord.word_unique_maximum m hm S p R hS i.val (Nat.pos_of_ne_zero hi) i.isLt⟩

open IntervalWord BinaryWord in
theorem interval_word_endpoints (m : ℕ) (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ) :
    (∀ j : Fin m, start S p R j<(word m S p R).length ∧
      1-periodicFraction ((word m S p R).rotate (start S p R j))/periodicFraction (word m S p R)≤
        3/(2:ℝ)^(3+3*R)) ∧
    (∀ i : Fin (word m S p R).length, (∀ j : Fin m, i.val≠start S p R j) →
      1/25≤1-periodicFraction ((word m S p R).rotate i.val)/periodicFraction (word m S p R)) := by
  exact IntervalWord.word_endpoints m hm S p hS R

open IntervalWord BinaryWord in
theorem interval_word_positive_support (m : ℕ) (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) :
    0<1/(2:ℝ)^(7+S.sup id) ∧ ∀ (R : ℕ) (i : Fin (word m S p R).length),
      1/(2:ℝ)^(7+S.sup id)≤
        periodicFraction ((word m S p R).rotate i.val)/periodicFraction (word m S p R) ∧
      periodicFraction ((word m S p R).rotate i.val)/periodicFraction (word m S p R)≤1 := by
  exact IntervalWord.word_uniform_positive_support m hm S p hS

open BinaryWord in
theorem periodic_fraction_repeat (w : List Bool) (hw : 0<w.length) (n : ℕ) (hn : 0<n) :
    periodicFraction (List.replicate n w).flatten=periodicFraction w := by
  exact BinaryWord.periodicFraction_repeat w hw n hn

open scoped BigOperators in
open BinaryWord IntervalWord in
theorem periodic_word_distribution (l : ℕ) (hl : 0<l) (f : ℝ → ℝ) :
    (1/(l:ℝ))*(∑ j : Fin l, f (periodicFraction ((period l).rotate j.val)/(23/28)))=
      PeriodicKernel.sigma l f ∧
    ∀ n : ℕ, (∑ i∈Finset.range (List.replicate n (period l)).flatten.length,
      f (periodicFraction ((List.replicate n (period l)).flatten.rotate i)/(23/28)))=
        ((n*l:ℕ):ℝ)*PeriodicKernel.sigma l f := by
  exact ⟨SynchronousBinary.sigma_cyclic_readings l hl f,
    fun n => SynchronousBinary.repeated_period_cyclic_sum l hl n f⟩

open IntervalWord BinaryWord in
theorem normalized_periodic_block_error (m : ℕ) (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) (a b w : List Bool) (n i d : ℕ)
    (hword : word m S p R=a++((List.replicate n w).flatten++b))
    (hi : i<(List.replicate n w).flatten.length)
    (hd : d≤(List.replicate n w).flatten.length-i) :
    |periodicFraction ((word m S p R).rotate (a.length+i))/periodicFraction (word m S p R)-
      periodicFraction (w.rotate i)/(23/28)|≤2*(1/(2:ℝ)^d+1/(2:ℝ)^(3+3*R)) := by
  exact IntervalWord.normalized_periodic_block_error m hm S p R a b w n i d hword hi hd

open scoped Topology BigOperators in
open IntervalWord BinaryWord Filter in
theorem interval_word_weak_convergence {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 3≤l) (hp : ∀ j l, l∈S → 0≤p j l)
    (hsum : ∀ j, ∑ l∈S, p j l=1) (j : Fin m) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    Tendsto (fun R : ℕ => empirical S p R j f) atTop
      (𝓝 (∑ l∈S, p j l*PeriodicKernel.sigma l f)) := by
  exact IntervalWord.empirical_tendsto S p hS hp hsum j f hf

open scoped Topology BigOperators in
open IntervalWord BinaryWord Filter in
theorem interval_word_distributions (m : ℕ) (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 3≤l) (hp : ∀ j l, l∈S → 0≤p j l)
    (hsum : ∀ j, ∑ l∈S, p j l=1) :
    (∀ R, true∈word m S p R ∧ false∈word m S p R ∧
      Primitive (word m S p R).length (finRotate (word m S p R).length) (word m S p R).get ∧
      |((word m S p R).length:ℝ)-(m:ℝ)*(R:ℝ)^2|≤
        (m:ℝ)*(3*(R:ℝ)+7+∑ l∈S, (l:ℝ)) ∧
      (∀ i : Fin (word m S p R).length,
        periodicFraction ((word m S p R).rotate i.val)≤periodicFraction (word m S p R)) ∧
      (∀ j : Fin m, start S p R j<(word m S p R).length ∧
        1-normalizedRead S p R (start S p R j)≤3/(2:ℝ)^(3+3*R)) ∧
      (∀ i : Fin (word m S p R).length, (∀ j : Fin m, i.val≠start S p R j) →
        1/25≤1-normalizedRead S p R i.val)) ∧
    (0<1/(2:ℝ)^(7+S.sup id) ∧ ∀ (R : ℕ) (i : Fin (word m S p R).length),
      1/(2:ℝ)^(7+S.sup id)≤normalizedRead S p R i.val ∧ normalizedRead S p R i.val≤1) ∧
    Tendsto (fun R : ℕ => periodicFraction (word m S p R)) atTop (𝓝 (23/28)) ∧
    (∀ (j : Fin m) (f : ℝ → ℝ), ContinuousOn f (Set.Icc 0 1) →
      Tendsto (fun R : ℕ => empirical S p R j f) atTop
        (𝓝 (∑ l∈S, p j l*PeriodicKernel.sigma l f))) := by
  exact IntervalWord.interval_distributions m hm S p hS hp hsum

open scoped Topology BigOperators in
open IntervalWord BinaryWord Filter PeriodicKernel in
theorem interval_word_kernel_limit {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 3≤l) (hp : ∀ j l, l∈S → 0≤p j l)
    (hsum : ∀ j, ∑ l∈S, p j l=1) (i j : Fin m) :
    Tendsto (fun R : ℕ => kernelForm (empiricalFunctional S p R i) (empiricalFunctional S p R j))
      atTop (𝓝 (kernelForm (periodMixture S (p i)) (periodMixture S (p j)))) := by
  exact IntervalWord.empirical_kernel_tendsto S p hS hp hsum i j

open scoped Topology BigOperators in
open IntervalWord BinaryWord Filter PeriodicKernel in
theorem binary_word_encoding (m : ℕ) (hm : 0<m) (Q : Fin m → Fin m → ℝ)
    (hQ : ∀ i j, Q i j=Q j i) :
    ∃ (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (z c₀ α : ℝ),
      S.Nonempty ∧ (∀ l∈S, 3≤l) ∧ (∀ j l, l∈S → 0≤p j l) ∧
      (∀ j, ∑ l∈S, p j l=1) ∧ 0<z ∧ 0<α ∧
      (∀ R, true∈word m S p R ∧ false∈word m S p R ∧
        Primitive (word m S p R).length (finRotate (word m S p R).length) (word m S p R).get ∧
        |((word m S p R).length:ℝ)-(m:ℝ)*(R:ℝ)^2|≤
          (m:ℝ)*(3*(R:ℝ)+7+∑ l∈S, (l:ℝ)) ∧
        (∀ i : Fin (word m S p R).length,
          periodicFraction ((word m S p R).rotate i.val)≤periodicFraction (word m S p R)) ∧
        (∀ j : Fin m, start S p R j<(word m S p R).length ∧
          1-normalizedRead S p R (start S p R j)≤3/(2:ℝ)^(3+3*R)) ∧
        (∀ i : Fin (word m S p R).length, (∀ j : Fin m, i.val≠start S p R j) →
          1/25≤1-normalizedRead S p R i.val)) ∧
      (0<1/(2:ℝ)^(7+S.sup id) ∧ ∀ (R : ℕ) (i : Fin (word m S p R).length),
        1/(2:ℝ)^(7+S.sup id)≤normalizedRead S p R i.val ∧ normalizedRead S p R i.val≤1) ∧
      Tendsto (fun R : ℕ => periodicFraction (word m S p R)) atTop (𝓝 (23/28)) ∧
      (∀ R j, 1 ≤ intervalNormalization S p R j) ∧
      (∀ j, Tendsto (fun R : ℕ => intervalNormalization S p R j) atTop (𝓝 z)) ∧
      Tendsto (maxWeightError hm S p Q c₀ α) atTop (𝓝 0) := by
  exact IntervalWord.exists_encoding_word m hm Q hQ

universe wordCoord

open scoped Topology BigOperators ComplexOrder in
open IntervalWord BinaryWord Filter PeriodicKernel ClockCoordinates Matrix in
theorem interval_word_operator_weights {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) :
    ∃ e : Position S p R ≃ Fin (word m S p R).length,
      (∀ i, (e i).val=start S p R i.1+i.2.val) ∧
      (∀ j, ClockPartition.mass (positionLabel S p R) (positionLevel S p R) j=
        ((interval S (p j) R (j.val == 0)).length:ℝ)*intervalNormalization S p R j) ∧
      (∀ j l, ClockPartition.weight (positionLabel S p R) (positionLevel S p R) 256 j l=
        intervalWeight S p R j l) := by
  exact IntervalWord.actual_partition_weights S p R

open scoped Topology BigOperators ComplexOrder in
open IntervalWord BinaryWord Filter PeriodicKernel ClockCoordinates Matrix in
theorem interval_word_cycle_estimates {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ) :
    ∃ (n : ℕ) (e : Position S p R ≃ Fin (n+1)) (P : ClockInterval.Partition n (Fin m)),
      n+1=(word m S p R).length ∧
      (∀ i, (e i).val=start S p R i.1+i.2.val) ∧
      (∀ i, P.label (e i)=positionLabel S p R i) ∧
      (∀ j, (P.first j).val=start S p R j) ∧
      (∀ (H : Type wordCoord) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        let x := fun i : Fin (n+1) => normalizedRead S p R i.val
        let D : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H := ClockSubspace.projection P.label x
        IsStarProjection D ∧
        (∀ v, D v=v → ‖q x (finRotate (n+1)).symm v‖^2≤
          (6/(2:ℝ)^(3+3*R))*‖v‖^2) ∧
        (∀ v, q x (Equiv.refl _) v=0 → ‖v-D v‖^2≤
          (100*(n+1:ℝ)^2)*‖q x (finRotate (n+1)).symm v‖^2)) := by
  exact IntervalWord.actual_cycle_estimates hm S p hS R

open scoped Topology BigOperators ComplexOrder in
open IntervalWord BinaryWord Filter PeriodicKernel ClockCoordinates Matrix in
theorem binary_word_quadratic_encoding (m : ℕ) (hm : 0<m) (Q : Fin m → Fin m → ℝ)
    (hQ : ∀ i j, Q i j=Q j i) :
    ∃ (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (c₀ α : ℝ),
      S.Nonempty ∧ (∀ l∈S, 3≤l) ∧ (∀ j l, l∈S → 0≤p j l) ∧
      (∀ j, ∑ l∈S, p j l=1) ∧ 0<α ∧
      (∀ R, true∈word m S p R ∧ false∈word m S p R ∧
        Primitive (word m S p R).length (finRotate (word m S p R).length) (word m S p R).get ∧
        |((word m S p R).length:ℝ)-(m:ℝ)*(R:ℝ)^2|≤
          (m:ℝ)*(3*(R:ℝ)+7+∑ l∈S, (l:ℝ)) ∧
        (∀ i : Fin (word m S p R).length,
          periodicFraction ((word m S p R).rotate i.val)≤periodicFraction (word m S p R)) ∧
        (∀ j : Fin m, start S p R j<(word m S p R).length ∧
          1-normalizedRead S p R (start S p R j)≤3/(2:ℝ)^(3+3*R)) ∧
        (∀ i : Fin (word m S p R).length, (∀ j : Fin m, i.val≠start S p R j) →
          1/25≤1-normalizedRead S p R i.val)) ∧
      (0<1/(2:ℝ)^(7+S.sup id) ∧ ∀ (R : ℕ) (i : Fin (word m S p R).length),
        1/(2:ℝ)^(7+S.sup id)≤normalizedRead S p R i.val ∧ normalizedRead S p R i.val≤1) ∧
      Tendsto (fun R : ℕ => periodicFraction (word m S p R)) atTop (𝓝 (23/28)) ∧
      Tendsto (maxWeightError hm S p Q c₀ α) atTop (𝓝 0) ∧
      (∀ (R : ℕ) (A : Type wordCoord) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        (τ : A →ₚ[ℂ] ℂ), (∀ a b, τ (a*b)=τ (b*a)) →
        ∀ (g : Matrix (Fin m) (Fin m) A), IsStarProjection g → (∑ j, τ (g j j))=1 →
        let V : Matrix (Position S p R ⊕ Position S p R) (Fin m) A :=
          ClockPartition.columns (positionLabel S p R) (positionLevel S p R)
        let G := ClockPartition.compression (positionLabel S p R) (positionLevel S p R) g
        Vᴴ*V=1 ∧ IsStarProjection G ∧ (∑ i, τ (G i i))=1 ∧
        |ClockPartition.quadratic τ 256 (positionLevel S p R) G-
          (c₀+α*∑ j, ∑ l, Q j l*(Real.sqrt (τ (star (g j l)*g j l)).re)^2)|≤
          maxWeightError hm S p Q c₀ α R) := by
  exact IntervalWord.exists_quadratic_word m hm Q hQ

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.UnitaryConjugation
open scoped ComplexOrder CStarAlgebra

theorem positive_part_trace_maximum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (X : M.toStarSubalgebra) (hX : IsSelfAdjoint X) :
    ∃ P : M.toStarSubalgebra, IsStarProjection P ∧ P*X=X⁺ ∧
      (∀ Q : M.toStarSubalgebra, IsStarProjection Q → (τ (Q*X)).re≤(τ X⁺).re) := by
  exact SynchronousBinary.TracialPositivePart.positive_part_trace_maximum M τ htr X hX

theorem positive_part_trace_lipschitz {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (X Y : M.toStarSubalgebra) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    |(τ X⁺).re-(τ Y⁺).re|≤(τ 1).re*‖X-Y‖ := by
  exact SynchronousBinary.TracialPositivePart.positive_part_trace_lipschitz M τ htr X Y hX hY

theorem unitary_affine_cubic_remainder {A : Type*} [CStarAlgebra A]
    (K H U : A) (hK : star K= -K) (t : ℝ) :
    ‖orbit K (H+t • U) t-
      (H+t • (U+(K*H-H*K))+
        t^2 • ((K*U-U*K)+(1/2:ℝ) • (K*(K*H-H*K)-(K*H-H*K)*K)))‖≤
      (8*‖K‖^3*‖H‖+4*‖K‖^2*‖U‖)*|t|^3 := by
  exact SynchronousBinary.UnitaryConjugation.affine_orbit_remainder K H U hK t

theorem positive_part_conjugation_remainder {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (M : VonNeumannAlgebra V)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (K H U : M.toStarSubalgebra) (hK : star K= -K)
    (hH : IsSelfAdjoint H) (hU : IsSelfAdjoint U) (hUnorm : ‖U‖≤1) (t : ℝ) :
    |(τ (H+t • U)⁺).re-
      (τ (H+t • (U+(K*H-H*K))+
        t^2 • ((K*U-U*K)+(1/2:ℝ) • (K*(K*H-H*K)-(K*H-H*K)*K)))⁺).re|≤
      ((τ 1).re*(8*‖K‖^3*‖H‖+4*‖K‖^2))*|t|^3 := by
  exact SynchronousBinary.TracialPositivePart.affine_positive_part_remainder M τ htr K H U hK hH hU hUnorm t

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.FiniteSpectral SynchronousBinary.UnitaryConjugation
open scoped ComplexOrder CStarAlgebra BigOperators

theorem finite_spectral_generators {A I : Type*} [CStarAlgebra A] [Fintype I]
    (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (hsum : (∑ i, e i)=1)
    (ν : I → ℝ) (hν : ∀ i, ν i≠0) (U : A) (hU : IsSelfAdjoint U) (hUnorm : ‖U‖≤1) :
    let E := positiveProjection e ν
    let H := operator e ν
    let D := diagonalPart E U
    let O := crossPart E U
    let K := sylvester e ν U
    let L := sylvester e ν (K*D-D*K)
    let C := (1/2:ℝ) • (K*O-O*K)
    IsStarProjection E ∧ IsSelfAdjoint H ∧ IsSelfAdjoint D ∧ IsSelfAdjoint C ∧
      D+O=U ∧ E*D=D*E ∧ E*C=C*E ∧ star K= -K ∧ star L= -L ∧
      K*H-H*K= -O ∧ L*H-H*L= -(K*D-D*K) ∧
      ‖K‖≤sylvesterBound ν ∧ ‖L‖≤4*(sylvesterBound ν)^2 ∧ ‖D‖≤2 := by
  exact SynchronousBinary.FiniteSpectral.two_stage_generators e he horth hsum ν hν U hU hUnorm

theorem finite_spectral_diagonal_approximation {A I : Type*} [CStarAlgebra A] [Fintype I]
    (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (hsum : (∑ i, e i)=1)
    (ν : I → ℝ) (hν : ∀ i, ν i≠0) (U : A) (hU : IsSelfAdjoint U) (hUnorm : ‖U‖≤1) :
    let E := positiveProjection e ν
    let H := operator e ν
    let D := diagonalPart E U
    let O := crossPart E U
    let K := sylvester e ν U
    let L := sylvester e ν (K*D-D*K)
    let C := (1/2:ℝ) • (K*O-O*K)
    IsSelfAdjoint D ∧ IsSelfAdjoint C ∧ E*D=D*E ∧ E*C=C*E ∧
      ‖D‖≤2 ∧ ‖C‖≤3*sylvesterBound ν ∧
      ∀ t : ℝ, |t|≤1 →
        ‖orbit L (orbit K (H+t • U) t) (t^2)-(H+t • D+t^2 • C)‖≤normalFormBound ν*|t|^3 := by
  exact SynchronousBinary.FiniteSpectral.two_stage_diagonal_approximation e he horth hsum ν hν U hU hUnorm

theorem finite_spectral_positive_part_normal_form {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Fintype I]
    (M : VonNeumannAlgebra V)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (e : I → M.toStarSubalgebra) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (hsum : (∑ i, e i)=1)
    (ν : I → ℝ) (hν : ∀ i, ν i≠0) (U : M.toStarSubalgebra)
    (hU : IsSelfAdjoint U) (hUnorm : ‖U‖≤1) :
    let E := positiveProjection e ν
    let H := operator e ν
    let D := diagonalPart E U
    let K := sylvester e ν U
    let O := crossPart E U
    let C := (1/2:ℝ) • (K*O-O*K)
    IsSelfAdjoint D ∧ IsSelfAdjoint C ∧ E*D=D*E ∧ E*C=C*E ∧
      ‖D‖≤2 ∧ ‖C‖≤3*sylvesterBound ν ∧
      ∀ t : ℝ, |t|≤1 →
        |(τ (H+t • U)⁺).re-(τ (H+t • D+t^2 • C)⁺).re|≤
          ((τ 1).re*normalFormBound ν)*|t|^3 := by
  exact SynchronousBinary.FiniteSpectral.positive_part_normal_form M τ htr e he horth hsum ν hν U hU hUnorm

theorem finite_spectral_normal_form_positive_part {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype I] (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (hsum : (∑ i, e i)=1)
    (ν : I → ℝ) (hν : ∀ i, ν i≠0) (D C : A)
    (hD : IsSelfAdjoint D) (hC : IsSelfAdjoint C)
    (hED : positiveProjection e ν*D=D*positiveProjection e ν)
    (hEC : positiveProjection e ν*C=C*positiveProjection e ν)
    (hDn : ‖D‖≤2) (hCn : ‖C‖≤3*sylvesterBound ν)
    (t : ℝ) (ht : |t|<expansionRadius ν) :
    (operator e ν+t • D+t^2 • C)⁺=
      positiveProjection e ν*(operator e ν+t • D+t^2 • C)*positiveProjection e ν := by
  exact SynchronousBinary.FiniteSpectral.normal_form_positive_part e he horth hsum ν hν D C hD hC hED hEC hDn hCn t ht

theorem finite_spectral_trace_coefficient {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype I] (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (ν : I → ℝ) (U : A) (hU : IsSelfAdjoint U) :
    let E := positiveProjection e ν
    let K := sylvester e ν U
    let O := crossPart E U
    let C := (1/2:ℝ) • (K*O-O*K)
    (τ (E*C)).re=spectralQuadratic τ e ν U := by
  exact SynchronousBinary.FiniteSpectral.normal_form_trace_coefficient τ htr e he horth ν U hU

theorem finite_spectral_trace_expansion {V I : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [Fintype I]
    (M : VonNeumannAlgebra V)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (e : I → M.toStarSubalgebra) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (hsum : (∑ i, e i)=1)
    (ν : I → ℝ) (hν : ∀ i, ν i≠0) (U : M.toStarSubalgebra)
    (hU : IsSelfAdjoint U) (hUnorm : ‖U‖≤1) :
    0<expansionRadius ν ∧ ∀ t : ℝ, |t|<expansionRadius ν →
      |(τ (operator e ν+t • U)⁺).re-
        ((τ (operator e ν)⁺).re+t*(τ (positiveProjection e ν*U)).re+
          t^2*spectralQuadratic τ e ν U)|≤
        ((τ 1).re*normalFormBound ν)*|t|^3 := by
  exact SynchronousBinary.FiniteSpectral.positive_part_trace_expansion M τ htr e he horth hsum ν hν U hU hUnorm

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixSpectral SynchronousBinary.HilbertMatrix
open scoped ComplexOrder CStarAlgebra BigOperators

theorem scalar_matrix_spectral_resolution {I : Type*} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} (hH : H.IsHermitian) (hinv : IsUnit H) :
    (∀ r : Level hH, IsStarProjection (projection hH r.val)) ∧
      (∀ r s : Level hH, r≠s → projection hH r.val*projection hH s.val=0) ∧
      (∑ r : Level hH, projection hH r.val)=1 ∧
      (∑ r : Level hH, (r.val:ℂ) • projection hH r.val)=H ∧
      (∀ r : Level hH, r.val≠0) := by
  exact SynchronousBinary.MatrixSpectral.grouped_spectral_resolution hH hinv

theorem concrete_matrix_amplification {I H : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (N : VonNeumannAlgebra H) :
    ∃ (M : VonNeumannAlgebra (Space I H))
      (Φ : Matrix I I N.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra),
      ∀ X i j, entry (Φ X).val i j=(X i j:H →L[ℂ] H) := by
  exact SynchronousBinary.HilbertMatrix.exists_matrix_amplification N

theorem represented_amplified_trace_expansion {V I A : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [Fintype I] [DecidableEq I]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (M : VonNeumannAlgebra V) (Φ : Matrix I I A ≃⋆ₐ[ℂ] M.toStarSubalgebra)
    (ρ : A →ₚ[ℂ] ℂ) (hρ : ρ 1=1) (htr : ∀ a b, ρ (a*b)=ρ (b*a))
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (hinv : IsUnit H)
    (U : M.toStarSubalgebra) (hU : IsSelfAdjoint U) (hUnorm : ‖U‖≤1) :
    let T := representedTrace Φ ρ
    let φ := Φ.toStarAlgHom.comp (scalarEmbedding (A := A))
    let ν : Level hH → ℝ := fun r => r.val
    0<FiniteSpectral.expansionRadius ν ∧
      ∀ t : ℝ, |t|<FiniteSpectral.expansionRadius ν →
        |(T (φ H+t • U)⁺).re-
          ((T (φ H)⁺).re+t*(T (φ (positiveProjection hH)*U)).re+
            t^2*amplifiedQuadratic ρ hH (Φ.symm U))|≤
          ((Fintype.card I:ℝ)*FiniteSpectral.normalFormBound ν)*|t|^3 := by
  exact SynchronousBinary.MatrixSpectral.represented_amplified_expansion M Φ ρ hρ htr H hH hinv U hU hUnorm

theorem matrix_amplification_trace_expansion {V I : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [Fintype I] [DecidableEq I]
    (N : VonNeumannAlgebra V) (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (htr : ∀ a b, ρ (a*b)=ρ (b*a))
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (hinv : IsUnit H) :
    let M := HilbertMatrix.amplification (I := I) N
    let Φ := HilbertMatrix.amplificationEquiv (I := I) N
    let T := representedTrace Φ ρ
    let φ := Φ.toStarAlgHom.comp (scalarEmbedding (A := N.toStarSubalgebra))
    let ν : Level hH → ℝ := fun r => r.val
    0<FiniteSpectral.expansionRadius ν ∧
      0≤(Fintype.card I:ℝ)*FiniteSpectral.normalFormBound ν ∧
      T 1=(Fintype.card I:ℂ) ∧
      (∀ a b, T (a*b)=T (b*a)) ∧
      ∀ U : M.toStarSubalgebra, IsSelfAdjoint U → ‖U‖≤1 →
        ∀ t : ℝ, |t|<FiniteSpectral.expansionRadius ν →
          |(T (φ H+t • U)⁺).re-
            ((T (φ H)⁺).re+t*(T (φ (positiveProjection hH)*U)).re+
              t^2*amplifiedQuadratic ρ hH (Φ.symm U))|≤
            ((Fintype.card I:ℝ)*FiniteSpectral.normalFormBound ν)*|t|^3 := by
  exact SynchronousBinary.MatrixSpectral.matrix_amplification_trace_expansion N ρ hρ htr H hH hinv

end PaperChecks

namespace PaperChecks
universe uClockTrace
open SynchronousBinary SynchronousBinary.MatrixSpectral SynchronousBinary.ClockTrace
open SynchronousBinary.IntervalWord SynchronousBinary.BinaryWord Filter Matrix
open scoped Topology ComplexOrder CStarAlgebra BigOperators
set_option maxHeartbeats 4000000

theorem clock_hamiltonian_identity {I : Type*} [Fintype I] [DecidableEq I] (γ : ℝ) (x : I → ℝ) :
    hamiltonian γ x=γ • ClockScalar.A x (Equiv.refl I)-ClockScalar.Y x := by
  exact SynchronousBinary.ClockTrace.hamiltonian_eq_clock γ x

theorem amplified_diagonal_coefficient {V I A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Fintype I] [DecidableEq I] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (M : VonNeumannAlgebra V)
    (Φ : Matrix I I A ≃⋆ₐ[ℂ] M.toStarSubalgebra)
    (ρ : A →ₚ[ℂ] ℂ) (hρ : ρ 1=1) (htr : ∀ a b, ρ (a*b)=ρ (b*a))
    (ν : I → ℝ) (hν : ∀ i, ν i≠0) (U : M.toStarSubalgebra)
    (hU : IsSelfAdjoint U) (hUnorm : ‖U‖≤1) :
    amplifiedQuadratic ρ (scalarDiagonal_hermitian ν) (Φ.symm U)=
      diagonalQuadratic ρ ν (Φ.symm U) := by
  exact SynchronousBinary.MatrixSpectral.amplifiedQuadratic_diagonal M Φ ρ hρ htr ν hν U hU hUnorm

theorem clock_partition_trace_expansion {V I J : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    (N : VonNeumannAlgebra V) (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (htr : ∀ a b, ρ (a*b)=ρ (b*a))
    (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0<x i) (hx1 : ∀ i, x i≤1) (γ : ℝ) (hγ : 0<γ)
    (g : Matrix J J N.toStarSubalgebra) (hg : IsStarProjection g) :
    let Φ := HilbertMatrix.amplificationEquiv (I := I ⊕ I) N
    let T := representedTrace Φ ρ
    let G := Φ (ClockPartition.compression p x g)
    let H := Φ (scalarEmbedding (hamiltonian γ x))
    let E := Φ (scalarEmbedding (horizontal (I := I)))
    let Q := ∑ j, ∑ l, ClockPartition.weight p x γ j l*
      (Real.sqrt (ρ (star (g j l)*g j l)).re)^2
    IsStarProjection G ∧ T G=(∑ j, ρ (g j j)) ∧
      amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels γ x))
        (ClockPartition.compression p x g)=Q ∧
      0<FiniteSpectral.expansionRadius (levels γ x) ∧
      ∀ t : ℝ, |t|<FiniteSpectral.expansionRadius (levels γ x) →
        |(T (H+t • G)⁺).re-((T H⁺).re+t*(T (E*G)).re+t^2*Q)|≤
          ((Fintype.card (I ⊕ I):ℝ)*FiniteSpectral.normalFormBound (levels γ x))*|t|^3 := by
  exact SynchronousBinary.ClockTrace.partition_trace_expansion N ρ hρ htr p hp x hx hx1 γ hγ g hg

theorem binary_word_trace_encoding (m : ℕ) (hm : 0<m) (Q : Fin m → Fin m → ℝ)
    (hQ : ∀ i j, Q i j=Q j i) :
    ∃ (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (c₀ α : ℝ),
      S.Nonempty ∧ (∀ l∈S, 3≤l) ∧ (∀ j l, l∈S → 0≤p j l) ∧
      (∀ j, ∑ l∈S, p j l=1) ∧ 0<α ∧
      (∀ R, true∈word m S p R ∧ false∈word m S p R ∧
        Primitive (word m S p R).length (finRotate (word m S p R).length) (word m S p R).get ∧
        |((word m S p R).length:ℝ)-(m:ℝ)*(R:ℝ)^2|≤
          (m:ℝ)*(3*(R:ℝ)+7+∑ l∈S, (l:ℝ)) ∧
        (∀ i : Fin (word m S p R).length,
          periodicFraction ((word m S p R).rotate i.val)≤periodicFraction (word m S p R)) ∧
        (∀ j : Fin m, start S p R j<(word m S p R).length ∧
          1-normalizedRead S p R (start S p R j)≤3/(2:ℝ)^(3+3*R)) ∧
        (∀ i : Fin (word m S p R).length, (∀ j : Fin m, i.val≠start S p R j) →
          1/25≤1-normalizedRead S p R i.val)) ∧
      (0<1/(2:ℝ)^(7+S.sup id) ∧ ∀ (R : ℕ) (i : Fin (word m S p R).length),
        1/(2:ℝ)^(7+S.sup id)≤normalizedRead S p R i.val ∧ normalizedRead S p R i.val≤1) ∧
      Tendsto (fun R : ℕ => periodicFraction (word m S p R)) atTop (𝓝 (23/28)) ∧
      Tendsto (maxWeightError hm S p Q c₀ α) atTop (𝓝 0) ∧
      (∀ (R : ℕ) (V : Type uClockTrace) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (N : VonNeumannAlgebra V) (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ), ρ 1=1 →
        (∀ a b, ρ (a*b)=ρ (b*a)) →
        ∀ g : Matrix (Fin m) (Fin m) N.toStarSubalgebra,
        IsStarProjection g → (∑ j, ρ (g j j))=1 →
        let I := Position S p R
        let Φ := HilbertMatrix.amplificationEquiv (I := I ⊕ I) N
        let T := MatrixSpectral.representedTrace Φ ρ
        let X := ClockPartition.compression (positionLabel S p R) (positionLevel S p R) g
        let G := Φ X
        let H := Φ (MatrixSpectral.scalarEmbedding (ClockTrace.hamiltonian 256 (positionLevel S p R)))
        let E := Φ (MatrixSpectral.scalarEmbedding (ClockTrace.horizontal (I := I)))
        let q := MatrixSpectral.amplifiedQuadratic ρ
          (MatrixSpectral.scalarDiagonal_hermitian (ClockTrace.levels 256 (positionLevel S p R))) X
        let W : Matrix (I ⊕ I) (Fin m) N.toStarSubalgebra :=
          ClockPartition.columns (positionLabel S p R) (positionLevel S p R)
        Wᴴ*W=1 ∧ IsStarProjection G ∧ T G=1 ∧
        |q-(c₀+α*∑ j, ∑ l, Q j l*(Real.sqrt (ρ (star (g j l)*g j l)).re)^2)|≤
          maxWeightError hm S p Q c₀ α R ∧
        0<FiniteSpectral.expansionRadius (ClockTrace.levels 256 (positionLevel S p R)) ∧
        ∀ t : ℝ, |t|<FiniteSpectral.expansionRadius (ClockTrace.levels 256 (positionLevel S p R)) →
          |(T (H+t • G)⁺).re-((T H⁺).re+t*(T (E*G)).re+t^2*q)|≤
            ((Fintype.card (I ⊕ I):ℝ)*
              FiniteSpectral.normalFormBound (ClockTrace.levels 256 (positionLevel S p R)))*|t|^3) := by
  exact SynchronousBinary.IntervalWord.exists_trace_encoding_word m hm Q hQ

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixSpectral SynchronousBinary.ClockTrace
open scoped ComplexOrder CStarAlgebra BigOperators

theorem diagonal_quadratic_lipschitz {I A : Type*} [Fintype I] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (ρ : A →ₚ[ℂ] ℂ) (ν : I → ℝ)
    (d : ℝ) (hd : 0<d) (hgap : ∀ i j, 0<ν i → ν j<0 → d≤ν i-ν j)
    (X Y : Matrix I I A) :
    |diagonalQuadratic ρ ν X-diagonalQuadratic ρ ν Y|≤
      (matrixTraceNorm ρ X+matrixTraceNorm ρ Y)/d*matrixTraceNorm ρ (X-Y) := by
  exact SynchronousBinary.MatrixSpectral.diagonalQuadratic_lipschitz ρ ν d hd hgap X Y

theorem clock_projection_coefficient_error {I A : Type*} [Fintype I] [DecidableEq I] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (ρ : A →ₚ[ℂ] ℂ) (c : ℝ) (hc : 0<c)
    (x : I → ℝ) (hx : ∀ i, c≤x i)
    (X Y : Matrix (I ⊕ I) (I ⊕ I) A)
    (hX : IsStarProjection X) (hY : IsStarProjection Y)
    (htX : (∑ i, ρ (X i i))=1) (htY : (∑ i, ρ (Y i i))=1) :
    |ClockPartition.quadratic ρ 256 x X-ClockPartition.quadratic ρ 256 x Y|≤
      2/(257*c)*matrixTraceNorm ρ (X-Y) := by
  exact SynchronousBinary.ClockTrace.clock_projection_coefficient_error ρ c hc x hx X Y hX hY htX htY

theorem diagonal_positive_trace {I A B : Type*} [Fintype I] [DecidableEq I] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (Φ : Matrix I I A ≃⋆ₐ[ℂ] B)
    (ρ : A →ₚ[ℂ] ℂ) (hρ : ρ 1=1) (ν : I → ℝ) (hν : ∀ i, ν i≠0) :
    ((representedTrace Φ ρ) (Φ (scalarEmbedding (scalarDiagonal ν)))⁺).re=
      ∑ i with 0<ν i, ν i := by
  exact SynchronousBinary.MatrixSpectral.diagonal_positive_trace Φ ρ hρ ν hν

theorem clock_horizontal_trace {I : Type*} [Fintype I] [DecidableEq I] {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Φ : Matrix (I ⊕ I) (I ⊕ I) A ≃⋆ₐ[ℂ] B)
    (τ : B →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (x : I → ℝ) (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (G : B) (hG : IsStarProjection G)
    (hker : Φ (scalarEmbedding (ClockScalar.q x (Equiv.refl I)))*G=0) :
    τ (Φ (scalarEmbedding (horizontal (I := I)))*G)=
      (1/2:ℂ)*(τ G+τ (Φ (scalarEmbedding (ClockScalar.A x (Equiv.refl I)))*G)+
        τ (Φ (scalarEmbedding (ClockScalar.Y x))*G)) := by
  exact SynchronousBinary.ClockTrace.horizontal_trace_of_kernel Φ τ htr x hx hx1 G hG hker

theorem clock_projection_comparison {I A B V W : Type*} [Fintype I] [DecidableEq I] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (M : VonNeumannAlgebra V) (N : VonNeumannAlgebra W)
    (Φ : Matrix (I ⊕ I) (I ⊕ I) A ≃⋆ₐ[ℂ] M.toStarSubalgebra)
    (Ψ : Matrix (I ⊕ I) (I ⊕ I) B ≃⋆ₐ[ℂ] N.toStarSubalgebra)
    (ρ : A →ₚ[ℂ] ℂ) (σ : B →ₚ[ℂ] ℂ) (hρ : ρ 1=1) (hσ : σ 1=1)
    (hρtr : ∀ a b, ρ (a*b)=ρ (b*a)) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (c : ℝ) (hc : 0<c) (x : I → ℝ) (hx : ∀ i, c≤x i)
    (hx1 : ∀ i, x i≤1)
    (G : M.toStarSubalgebra) (U U' P : N.toStarSubalgebra)
    (hG : IsStarProjection G) (hU : IsStarProjection U)
    (hU' : IsStarProjection U') (hP : IsStarProjection P)
    (t ε : ℝ) (ht : 0<t) (hsmall : t<FiniteSpectral.expansionRadius (levels 256 x)) :
    let T := representedTrace Φ ρ
    let S := representedTrace Ψ σ
    let H := Φ (scalarEmbedding (hamiltonian 256 x))
    let K := Ψ (scalarEmbedding (hamiltonian 256 x))
    let P₀ := VonNeumannOrder.support M (H+t • G)⁺
    T G=1 → S U=1 → S U'=1 →
    Φ (scalarEmbedding (ClockScalar.q x (Equiv.refl I)))*G=0 →
    Ψ (scalarEmbedding (ClockScalar.q x (Equiv.refl I)))*U=0 →
    (Real.sqrt (S (star (U-U')*(U-U'))).re)^2≤ε →
    (T (P₀*H)).re=(S (P*K)).re →
    (T (P₀*G)).re=(S (P*U)).re →
    T (Φ (scalarEmbedding (ClockScalar.A x (Equiv.refl I)))*G)=
      S (Ψ (scalarEmbedding (ClockScalar.A x (Equiv.refl I)))*U) →
    T (Φ (scalarEmbedding (ClockScalar.Y x))*G)=S (Ψ (scalarEmbedding (ClockScalar.Y x))*U) →
    amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 x)) (Φ.symm G)-
      amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 x)) (Ψ.symm U')≤
      2/(257*c)*Real.sqrt ε+
        (2*(Fintype.card (I ⊕ I):ℝ)*FiniteSpectral.normalFormBound (levels 256 x))*t := by
  exact SynchronousBinary.ClockTrace.clock_projection_comparison M N Φ Ψ ρ σ hρ hσ hρtr hσtr c hc x hx hx1 G U U' P hG hU hU' hP t ε ht hsmall

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixSpectral
open SynchronousBinary.ClockTrace SynchronousBinary.ClockInterval Matrix
open scoped ComplexOrder CStarAlgebra
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

theorem represented_clock_q {I H : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (N : VonNeumannAlgebra H) (x : I → ℝ) (π : I ≃ I) :
    (amplificationEquiv N (scalarEmbedding (ClockScalar.q x π))).val=
      (ClockCoordinates.q x π : Space (I ⊕ I) H →L[ℂ] Space (I ⊕ I) H) := by
  exact SynchronousBinary.ClockTrace.represented_clock_q N x π

theorem represented_partition_compression {I J H : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (N : VonNeumannAlgebra H) (p : I → J) (x : I → ℝ)
    (g : Matrix J J N.toStarSubalgebra) :
    (amplificationEquiv N (ClockPartition.compression p x g)).val=
      (ClockSubspace.embedding p x).comp
        ((amplificationEquiv N g).val.comp (ClockSubspace.embedding p x).adjoint) := by
  exact SynchronousBinary.ClockTrace.represented_partition_compression N p x g

theorem clock_supported_matrix_pullback {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq J] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (ρ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, ρ (a*b)=ρ (b*a))
    (X : Matrix (I ⊕ I) (I ⊕ I) A) (hX : IsStarProjection X)
    (hs : ClockPartition.compression p x (1 : Matrix J J A)*X=X) :
    ∃ g : Matrix J J A, IsStarProjection g ∧
      g=(ClockPartition.columns (A := A) p x)ᴴ*X*ClockPartition.columns (A := A) p x ∧ ClockPartition.compression p x g=X ∧
      (∑ j, ρ (g j j))=∑ i, ρ (X i i) := by
  exact SynchronousBinary.ClockPartition.supported_matrix_pullback p hp x hx hx1 ρ htr X hX hs

theorem clock_original_projection_moments {n : ℕ} {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (P : Partition n J) (x : Fin (n+1) → ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (a b : ℝ) (hb : 0<b) (hstart : ∀ j, 1-x (P.first j)≤a)
    (hinterior : ∀ i, i≠P.first (P.label i) → b≤1-x i)
    (N : VonNeumannAlgebra H) (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, ρ (a*b)=ρ (b*a)) (hρ : ρ 1=1)
    (g : Matrix J J N.toStarSubalgebra) (hg : IsStarProjection g) (ht : (∑ j, ρ (g j j))=1) :
    let Φ := amplificationEquiv (I := Fin (n+1) ⊕ Fin (n+1)) N
    let T := representedTrace Φ ρ
    let Q₀ := Φ (scalarEmbedding (ClockScalar.q x (Equiv.refl _)))
    let Q₁ := Φ (scalarEmbedding (ClockScalar.q x (finRotate (n+1)).symm))
    let G := Φ (ClockPartition.compression P.label x g)
    IsStarProjection G ∧ T G=1 ∧ Q₀*G=0 ∧ T (Q₀*G)=0 ∧ (T (Q₁*G)).re≤2*a := by
  exact SynchronousBinary.ClockInterval.original_projection_moments P x hx hx1 a b hb hstart hinterior N ρ htr hρ g hg ht

theorem matched_amplified_clock_replacement {n : ℕ} {J H K : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (P : Partition n J) (x : Fin (n+1) → ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (a b : ℝ) (hb : 0<b) (hstart : ∀ j, 1-x (P.first j)≤a)
    (hinterior : ∀ i, i≠P.first (P.label i) → b≤1-x i)
    (N : VonNeumannAlgebra H) (L : VonNeumannAlgebra K)
    (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (σ : L.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hσ : σ 1=1)
    (hρtr : ∀ a b, ρ (a*b)=ρ (b*a)) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (g₀ : Matrix J J N.toStarSubalgebra) (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1) :
    let Φ := amplificationEquiv (I := Fin (n+1) ⊕ Fin (n+1)) N
    let Ψ := amplificationEquiv (I := Fin (n+1) ⊕ Fin (n+1)) L
    let T := representedTrace Φ ρ
    let S := representedTrace Ψ σ
    let M := amplification (I := Fin (n+1) ⊕ Fin (n+1)) L
    let G₀ := Φ (ClockPartition.compression P.label x g₀)
    let Q₀ := Φ (scalarEmbedding (ClockScalar.q x (Equiv.refl _)))
    let Q₁ := Φ (scalarEmbedding (ClockScalar.q x (finRotate (n+1)).symm))
    let R₀ := Ψ (scalarEmbedding (ClockScalar.q x (Equiv.refl _)))
    let R₁ := Ψ (scalarEmbedding (ClockScalar.q x (finRotate (n+1)).symm))
    let D := Ψ (ClockPartition.compression P.label x (1 : Matrix J J L.toStarSubalgebra))
    (∀ Z, S (star Z*Z)=0 → Z=0) →
    VonNeumannProjection.Diffuse M → VonNeumannProjection.NormalOnProjections M S →
    ∀ G : M.toStarSubalgebra, IsStarProjection G →
    S G=T G₀ → S (R₀*G)=T (Q₀*G₀) → S (R₁*G)=T (Q₁*G₀) →
    R₀*G=0 ∧ S G=1 ∧ ∃ g : Matrix J J L.toStarSubalgebra,
      IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
      let G' := Ψ (ClockPartition.compression P.label x g)
      IsStarProjection G' ∧ G'≤D ∧ S G'=1 ∧ G'*G=D*G ∧
      (Real.sqrt (S (star (G-G')*(G-G'))).re)^2=2*(S ((1-D)*G)).re ∧
      (Real.sqrt (S (star (G-G')*(G-G'))).re)^2≤16*a*(n+1:ℝ)^2/b := by
  exact SynchronousBinary.ClockInterval.matched_amplified_replacement P x hx hx1 a b hb hstart hinterior N L ρ σ hρ hσ hρtr hσtr g₀ hg₀ ht₀

theorem matched_clock_projection_comparison {n : ℕ} {J H K : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (P : Partition n J) (x : Fin (n+1) → ℝ)
    (c : ℝ) (hc : 0<c) (hx : ∀ i, c≤x i) (hx1 : ∀ i, x i≤1)
    (a b : ℝ) (hb : 0<b) (hstart : ∀ j, 1-x (P.first j)≤a)
    (hinterior : ∀ i, i≠P.first (P.label i) → b≤1-x i)
    (N : VonNeumannAlgebra H) (L : VonNeumannAlgebra K)
    (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (σ : L.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hσ : σ 1=1)
    (hρtr : ∀ a b, ρ (a*b)=ρ (b*a)) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (g₀ : Matrix J J N.toStarSubalgebra) (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1)
    (t : ℝ) (ht : 0<t) (hsmall : t<FiniteSpectral.expansionRadius (levels 256 x)) :
    let Φ := amplificationEquiv (I := Fin (n+1) ⊕ Fin (n+1)) N
    let Ψ := amplificationEquiv (I := Fin (n+1) ⊕ Fin (n+1)) L
    let T := representedTrace Φ ρ
    let S := representedTrace Ψ σ
    let M := amplification (I := Fin (n+1) ⊕ Fin (n+1)) L
    let G₀ := Φ (ClockPartition.compression P.label x g₀)
    let H₀ := Φ (scalarEmbedding (hamiltonian 256 x))
    let H₁ := Ψ (scalarEmbedding (hamiltonian 256 x))
    let Q₀ := Φ (scalarEmbedding (ClockScalar.q x (Equiv.refl _)))
    let Q₁ := Φ (scalarEmbedding (ClockScalar.q x (finRotate (n+1)).symm))
    let R₀ := Ψ (scalarEmbedding (ClockScalar.q x (Equiv.refl _)))
    let R₁ := Ψ (scalarEmbedding (ClockScalar.q x (finRotate (n+1)).symm))
    let P₀ := VonNeumannOrder.support (amplification N) (H₀+t • G₀)⁺
    (∀ Z, S (star Z*Z)=0 → Z=0) →
    VonNeumannProjection.Diffuse M → VonNeumannProjection.NormalOnProjections M S →
    ∀ G P₈ : M.toStarSubalgebra, IsStarProjection G → IsStarProjection P₈ →
    S G=T G₀ → S (R₀*G)=T (Q₀*G₀) → S (R₁*G)=T (Q₁*G₀) →
    (T (P₀*H₀)).re=(S (P₈*H₁)).re → (T (P₀*G₀)).re=(S (P₈*G)).re →
    T (Φ (scalarEmbedding (ClockScalar.A x (Equiv.refl _)))*G₀)=
      S (Ψ (scalarEmbedding (ClockScalar.A x (Equiv.refl _)))*G) →
    T (Φ (scalarEmbedding (ClockScalar.Y x))*G₀)=S (Ψ (scalarEmbedding (ClockScalar.Y x))*G) →
    ∃ g : Matrix J J L.toStarSubalgebra, IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
      let G' := Ψ (ClockPartition.compression P.label x g)
      IsStarProjection G' ∧ S G'=1 ∧
      (Real.sqrt (S (star (G-G')*(G-G'))).re)^2≤16*a*(n+1:ℝ)^2/b ∧
      amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 x))
          (ClockPartition.compression P.label x g₀)-
        amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 x))
          (ClockPartition.compression P.label x g)≤
        2/(257*c)*Real.sqrt (16*a*(n+1:ℝ)^2/b)+
          (2*(Fintype.card (Fin (n+1) ⊕ Fin (n+1)):ℝ)*
            FiniteSpectral.normalFormBound (levels 256 x))*t := by
  exact SynchronousBinary.ClockInterval.matched_clock_projection_comparison P x c hc hx hx1 a b hb hstart hinterior N L ρ σ hρ hσ hρtr hσtr g₀ hg₀ ht₀ t ht hsmall

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.IntervalWord SynchronousBinary.HilbertMatrix
open SynchronousBinary.MatrixSpectral SynchronousBinary.ClockTrace Filter Matrix
open scoped Topology ComplexOrder CStarAlgebra BigOperators
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

theorem cycle_partition_weight {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) (j l : Fin m) :
    ClockPartition.weight (cyclePartition hm S p R).label (cycleLevel S p R) 256 j l=
      intervalWeight S p R j l := by
  exact SynchronousBinary.IntervalWord.cycle_weight hm S p R j l

theorem cycle_spectral_coefficient_error {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (Q : Fin m → Fin m → ℝ) (c₀ α : ℝ) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (htr : ∀ a b, ρ (a*b)=ρ (b*a))
    (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra) (hg : IsStarProjection g)
    (ht : (∑ j, ρ (g j j))=1) :
    |amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
        (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)-
      (c₀+α*∑ j, ∑ l, Q j l*(Real.sqrt (ρ (star (g j l)*g j l)).re)^2)|≤
      maxWeightError hm S p Q c₀ α R := by
  exact SynchronousBinary.IntervalWord.cycle_spectral_error hm S p hS Q c₀ α R N ρ hρ htr g hg ht

theorem cycle_replacement_error_tendsto {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 0<l) (hp : ∀ j l, l∈S → 0≤p j l)
    (hsum : ∀ j, ∑ l∈S, p j l=1) :
    Tendsto (cycleReplacementError S p) atTop (𝓝 0) := by
  exact SynchronousBinary.IntervalWord.cycle_replacement_error_tendsto S p hS hp hsum

theorem cycle_comparison_error_tendsto {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 0<l) (hp : ∀ j l, l∈S → 0≤p j l)
    (hsum : ∀ j, ∑ l∈S, p j l=1) :
    Tendsto (cycleComparisonError S p) atTop (𝓝 0) := by
  exact SynchronousBinary.IntervalWord.cycle_comparison_error_tendsto S p hS hp hsum

theorem cycle_matched_replacement {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : VonNeumannAlgebra H) (L : VonNeumannAlgebra K)
    (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (σ : L.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hσ : σ 1=1)
    (hρtr : ∀ a b, ρ (a*b)=ρ (b*a)) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1) :
    let P := cyclePartition hm S p R
    let x := cycleLevel S p R
    let Φ := amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) N
    let Ψ := amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) L
    let T := representedTrace Φ ρ
    let U := representedTrace Ψ σ
    let M := amplification (I := Cycle S p R ⊕ Cycle S p R) L
    let G₀ := Φ (ClockPartition.compression P.label x g₀)
    let Q₀ := Φ (scalarEmbedding (ClockScalar.q x (Equiv.refl _)))
    let Q₁ := Φ (scalarEmbedding (ClockScalar.q x (finRotate ((word m S p R).length-1+1)).symm))
    let R₀ := Ψ (scalarEmbedding (ClockScalar.q x (Equiv.refl _)))
    let R₁ := Ψ (scalarEmbedding (ClockScalar.q x (finRotate ((word m S p R).length-1+1)).symm))
    let D := Ψ (ClockPartition.compression P.label x (1 : Matrix (Fin m) (Fin m) L.toStarSubalgebra))
    (∀ Z, U (star Z*Z)=0 → Z=0) →
    VonNeumannProjection.Diffuse M → VonNeumannProjection.NormalOnProjections M U →
    ∀ G : M.toStarSubalgebra, IsStarProjection G →
    U G=T G₀ → U (R₀*G)=T (Q₀*G₀) → U (R₁*G)=T (Q₁*G₀) →
    R₀*G=0 ∧ U G=1 ∧ ∃ g : Matrix (Fin m) (Fin m) L.toStarSubalgebra,
      IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
      let G' := Ψ (ClockPartition.compression P.label x g)
      IsStarProjection G' ∧ G'≤D ∧ U G'=1 ∧ G'*G=D*G ∧
      (Real.sqrt (U (star (G-G')*(G-G'))).re)^2=2*(U ((1-D)*G)).re ∧
      (Real.sqrt (U (star (G-G')*(G-G'))).re)^2≤cycleReplacementError S p R := by
  exact SynchronousBinary.IntervalWord.cycle_matched_replacement hm S p hS R N L ρ σ hρ hσ hρtr hσtr g₀ hg₀ ht₀

theorem cycle_projection_comparison {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : VonNeumannAlgebra H) (L : VonNeumannAlgebra K)
    (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (σ : L.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hσ : σ 1=1)
    (hρtr : ∀ a b, ρ (a*b)=ρ (b*a)) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1)
    (t : ℝ) (ht : 0<t) (hsmall : t<FiniteSpectral.expansionRadius (levels 256 (cycleLevel S p R))) :
    let P := cyclePartition hm S p R
    let x := cycleLevel S p R
    let Φ := amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) N
    let Ψ := amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) L
    let T := representedTrace Φ ρ
    let U := representedTrace Ψ σ
    let M := amplification (I := Cycle S p R ⊕ Cycle S p R) L
    let G₀ := Φ (ClockPartition.compression P.label x g₀)
    let H₀ := Φ (scalarEmbedding (hamiltonian 256 x))
    let H₁ := Ψ (scalarEmbedding (hamiltonian 256 x))
    let Q₀ := Φ (scalarEmbedding (ClockScalar.q x (Equiv.refl _)))
    let Q₁ := Φ (scalarEmbedding (ClockScalar.q x (finRotate ((word m S p R).length-1+1)).symm))
    let R₀ := Ψ (scalarEmbedding (ClockScalar.q x (Equiv.refl _)))
    let R₁ := Ψ (scalarEmbedding (ClockScalar.q x (finRotate ((word m S p R).length-1+1)).symm))
    let P₀ := VonNeumannOrder.support (amplification N) (H₀+t • G₀)⁺
    (∀ Z, U (star Z*Z)=0 → Z=0) →
    VonNeumannProjection.Diffuse M → VonNeumannProjection.NormalOnProjections M U →
    ∀ G P₈ : M.toStarSubalgebra, IsStarProjection G → IsStarProjection P₈ →
    U G=T G₀ → U (R₀*G)=T (Q₀*G₀) → U (R₁*G)=T (Q₁*G₀) →
    (T (P₀*H₀)).re=(U (P₈*H₁)).re → (T (P₀*G₀)).re=(U (P₈*G)).re →
    T (Φ (scalarEmbedding (ClockScalar.A x (Equiv.refl _)))*G₀)=
      U (Ψ (scalarEmbedding (ClockScalar.A x (Equiv.refl _)))*G) →
    T (Φ (scalarEmbedding (ClockScalar.Y x))*G₀)=U (Ψ (scalarEmbedding (ClockScalar.Y x))*G) →
    ∃ g : Matrix (Fin m) (Fin m) L.toStarSubalgebra, IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
      let G' := Ψ (ClockPartition.compression P.label x g)
      IsStarProjection G' ∧ U G'=1 ∧
      (Real.sqrt (U (star (G-G')*(G-G'))).re)^2≤cycleReplacementError S p R ∧
      amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 x))
          (ClockPartition.compression P.label x g₀)-
        amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 x))
          (ClockPartition.compression P.label x g)≤
        cycleComparisonError S p R+cycleRemainderConstant S p R*t := by
  exact SynchronousBinary.IntervalWord.cycle_projection_comparison hm S p hS R N L ρ σ hρ hσ hρtr hσtr g₀ hg₀ ht₀ t ht hsmall

theorem exists_cycle_separation_word (m : ℕ) (hm : 0<m) (Q : Fin m → Fin m → ℝ)
    (hQ : ∀ i j, Q i j=Q j i) (Δ : ℝ) (hΔ : 0<Δ) :
    ∃ (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (c₀ α : ℝ) (R : ℕ) (t : ℝ),
      S.Nonempty ∧ (∀ l∈S, 3≤l) ∧ (∀ j l, l∈S → 0≤p j l) ∧
      (∀ j, ∑ l∈S, p j l=1) ∧ 0<α ∧
      true∈word m S p R ∧ false∈word m S p R ∧
      BinaryWord.Primitive (word m S p R).length (finRotate (word m S p R).length) (word m S p R).get ∧
      0<t ∧ t<FiniteSpectral.expansionRadius (levels 256 (cycleLevel S p R)) ∧
      2*maxWeightError hm S p Q c₀ α R+cycleComparisonError S p R+cycleRemainderConstant S p R*t<α*Δ := by
  exact SynchronousBinary.IntervalWord.exists_cycle_separation_word m hm Q hQ Δ hΔ

theorem cycle_encoded_gap_obstruction {m : ℕ} (hm : 0<m)
    (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (hS : ∀ l∈S, 2≤l)
    (Q : Fin m → Fin m → ℝ) (c₀ α β Δ : ℝ) (hα : 0≤α) (R : ℕ) (t : ℝ)
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : VonNeumannAlgebra H) (L : VonNeumannAlgebra K)
    (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (σ : L.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hσ : σ 1=1)
    (hρtr : ∀ a b, ρ (a*b)=ρ (b*a)) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N.toStarSubalgebra) (g : Matrix (Fin m) (Fin m) L.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (hg : IsStarProjection g)
    (ht₀ : (∑ j, ρ (g₀ j j))=1) (ht : (∑ j, σ (g j j))=1)
    (hsep : β+Δ≤∑ j, ∑ l, Q j l*(Real.sqrt (ρ (star (g₀ j l)*g₀ j l)).re)^2)
    (hcomp : (∑ j, ∑ l, Q j l*(Real.sqrt (σ (star (g j l)*g j l)).re)^2)≤β)
    (hcompare :
      amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
          (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g₀)-
        amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
          (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)≤
        cycleComparisonError S p R+cycleRemainderConstant S p R*t) :
    α*Δ≤2*maxWeightError hm S p Q c₀ α R+cycleComparisonError S p R+cycleRemainderConstant S p R*t := by
  exact SynchronousBinary.IntervalWord.cycle_encoded_gap_obstruction hm S p hS Q c₀ α β Δ hα R t N L ρ σ hρ hσ hρtr hσtr g₀ g hg₀ hg ht₀ ht hsep hcomp hcompare

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.IntervalWord SynchronousBinary.BinaryWord
open SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixSpectral SynchronousBinary.ClockTrace
open SynchronousBinary.VonNeumannProjection SynchronousBinary.VonNeumannFactor SynchronousBinary.ClockScalar
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

theorem normalized_cyclic_scalar_data (w : List Bool) (hw : 0<w.length)
    (ht : true∈w) (hf : false∈w)
    (hmax : ∀ i : ℕ, 0 < i → i < w.length → periodicFraction (w.rotate i) < periodicFraction w) :
    let x := fun i : Fin w.length => periodicFraction (w.rotate i.val)/periodicFraction w
    let r := 1/periodicFraction w
    1<r ∧ r<2 ∧ (∀ i, 0<x i) ∧ (∀ i, x i≤1) ∧ Function.Injective x ∧
      (∀ i, x (finRotate w.length i)=2*x i-r*(if w.get i then 1 else 0)) ∧
      x ⟨0,hw⟩=1 ∧
      Function.Injective (fun n : Fin w.length => (finRotate w.length^(n:ℕ)) ⟨0,hw⟩) := by
  exact SynchronousBinary.BinaryWord.normalized_cyclic_scalar_data w hw ht hf hmax

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.IntervalWord SynchronousBinary.BinaryWord
open SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixSpectral SynchronousBinary.ClockTrace
open SynchronousBinary.VonNeumannProjection SynchronousBinary.VonNeumannFactor SynchronousBinary.ClockScalar
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

theorem cycle_clock_data {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ) :
    let r := 1/BinaryWord.periodicFraction (word m S p R)
    let x := cycleLevel S p R
    let k := (word m S p R).length-1+1
    1<r ∧ r<2 ∧ (∀ i, 0<x i) ∧ (∀ i, x i≤1) ∧ Function.Injective x ∧
      (∀ i, x (finRotate k i)=2*x i-r*(if cycleDigit S p R i then 1 else 0)) ∧
      x (cycleOrigin S p R)=1 ∧
      Function.Injective (fun n : Fin k => (finRotate k^(n:ℕ)) (cycleOrigin S p R)) := by
  exact SynchronousBinary.IntervalWord.cycle_clock_data hm S p hS R

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.IntervalWord SynchronousBinary.BinaryWord
open SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixSpectral SynchronousBinary.ClockTrace
open SynchronousBinary.VonNeumannProjection SynchronousBinary.VonNeumannFactor SynchronousBinary.ClockScalar
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

theorem cycle_clock_rigidity {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (hnormal : VonNeumannProjection.NormalOnPositive M τ)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace (cycleClock S p R i*cycleClock S p R j)) :
    ∃ (L : M.toStarSubalgebra) (_hL : IsStarProjection L),
      let K := (L:H →L[ℂ] H).range.topologicalClosure
      ∃ (N : VonNeumannAlgebra K)
        (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ]
          Matrix (Cycle S p R ⊕ Cycle S p R) (Cycle S p R ⊕ Cycle S p R) N.toStarSubalgebra)
        (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
        IsFactor N ∧ VonNeumannProjection.NormalOnPositive N ρ ∧ ρ 1=1 ∧
        (∀ a b, ρ (a*b)=ρ (b*a)) ∧ (∀ a, ρ (star a*a)=0 → a=0) ∧
        (∀ a, τ a=1/(2*(word m S p R).length:ℂ)*(∑ i, ρ (Φ a i i))) ∧
        (∀ a : Fin 6, Φ (P a)=(fun i j => cycleClock S p R a i j • (1:N.toStarSubalgebra))) := by
  exact SynchronousBinary.IntervalWord.cycle_clock_rigidity hm S p hS R M hfactor τ htr hf hτ hnormal P hP hmatch

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.IntervalWord SynchronousBinary.BinaryWord
open SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixSpectral SynchronousBinary.ClockTrace
open SynchronousBinary.VonNeumannProjection SynchronousBinary.VonNeumannFactor SynchronousBinary.ClockScalar
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
variable {H K I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [Fintype I] [DecidableEq I]

theorem canonical_amplification_trace_structure
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Matrix I I N.toStarSubalgebra)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (d : ℝ) (hd : 0<d)
    (htrace : ∀ a, τ a=1/(d:ℂ)*(∑ i, ρ (Φ a i i)))
    (hf : ∀ a, τ (star a*a)=0 → a=0) (hn : NormalOnPositive M τ) (hM : Diffuse M) :
    let Ψ := amplificationEquiv (I := I) N
    let F := Φ.trans Ψ
    let U := representedTrace Ψ ρ
    (∀ a, U (F a)=(d:ℂ)*τ a) ∧
    (∀ a, U (star a*a)=0 → a=0) ∧ Diffuse (amplification (I := I) N) ∧
      NormalOnPositive (amplification (I := I) N) U ∧
      NormalOnProjections (amplification (I := I) N) U := by
  exact SynchronousBinary.MatrixSpectral.canonical_amplification_trace_structure M N Φ τ ρ d hd htrace hf hn hM

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.IntervalWord SynchronousBinary.BinaryWord
open SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixSpectral SynchronousBinary.ClockTrace
open SynchronousBinary.VonNeumannProjection SynchronousBinary.VonNeumannFactor SynchronousBinary.ClockScalar
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem matched_clock_reconstructed_pairings
    {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (Φ : Matrix (I ⊕ I) (I ⊕ I) ℂ →ₐ[ℂ] A)
    (Ψ : Matrix (I ⊕ I) (I ⊕ I) ℂ →ₐ[ℂ] B)
    (T : A →ₗ[ℂ] ℂ) (U : B →ₗ[ℂ] ℂ) (G : A) (F : B)
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0)) (i₀ : I)
    (hmatch : ∀ i : Fin 6, T (Φ (allSix x π e i₀ i)*G)=U (Ψ (allSix x π e i₀ i)*F)) :
    T (Φ (ClockScalar.A x (Equiv.refl I))*G)=U (Ψ (ClockScalar.A x (Equiv.refl I))*F) ∧
    T (Φ (Y x)*G)=U (Ψ (Y x)*F) ∧
    ∀ γ : ℝ, T (Φ (ClockTrace.hamiltonian γ x)*G)=U (Ψ (ClockTrace.hamiltonian γ x)*F) := by
  exact SynchronousBinary.ClockScalar.matched_clock_reconstructed_pairings Φ Ψ T U G F x π e r hx hx1 hrec i₀ hmatch

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.IntervalWord SynchronousBinary.BinaryWord
open SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixSpectral SynchronousBinary.ClockTrace
open SynchronousBinary.VonNeumannProjection SynchronousBinary.VonNeumannFactor SynchronousBinary.ClockScalar
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

theorem cycle_clock_canonical_rigidity {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (hfactor : IsFactor M) (hdiffuse : Diffuse M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (hnormal : NormalOnPositive M τ)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace (cycleClock S p R i*cycleClock S p R j)) :
    ∃ (L : M.toStarSubalgebra) (_hL : IsStarProjection L),
      let K := (L:H →L[ℂ] H).range.topologicalClosure
      ∃ (N : VonNeumannAlgebra K)
        (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ]
          Matrix (Cycle S p R ⊕ Cycle S p R) (Cycle S p R ⊕ Cycle S p R) N.toStarSubalgebra)
        (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
        IsFactor N ∧ NormalOnPositive N ρ ∧ ρ 1=1 ∧
        (∀ a b, ρ (a*b)=ρ (b*a)) ∧ (∀ a, ρ (star a*a)=0 → a=0) ∧
        let Ψ := amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) N
        let F := Φ.trans Ψ
        let U := representedTrace Ψ ρ
        (∀ a, U (F a)=(2*(word m S p R).length:ℂ)*τ a) ∧
        (∀ a : Fin 6, F (P a)=Ψ (scalarEmbedding (cycleClock S p R a))) ∧
        (∀ a, U (star a*a)=0 → a=0) ∧ Diffuse (amplification (I := Cycle S p R ⊕ Cycle S p R) N) ∧
        NormalOnPositive (amplification (I := Cycle S p R ⊕ Cycle S p R) N) U ∧
        NormalOnProjections (amplification (I := Cycle S p R ⊕ Cycle S p R) N) U := by
  exact SynchronousBinary.IntervalWord.cycle_clock_canonical_rigidity hm S p hS R M hfactor hdiffuse τ htr hf hτ hnormal P hP hmatch

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.IntervalWord SynchronousBinary.BinaryWord
open SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixSpectral SynchronousBinary.ClockTrace
open SynchronousBinary.VonNeumannProjection SynchronousBinary.VonNeumannFactor SynchronousBinary.ClockScalar
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

theorem cycle_eight_projections {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra)
    (hg : IsStarProjection g) (t : ℝ) (i : Fin 8) :
    IsStarProjection (cycleEight hm S p R N g t i) := by
  exact SynchronousBinary.IntervalWord.cycleEight_isProjection hm S p hS R N g hg t i

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.IntervalWord SynchronousBinary.BinaryWord
open SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixSpectral SynchronousBinary.ClockTrace
open SynchronousBinary.VonNeumannProjection SynchronousBinary.VonNeumannFactor SynchronousBinary.ClockScalar
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

theorem cycle_eight_clock_moments {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (hρ : ρ 1=1)
    (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra) (t : ℝ) (i j : Fin 6) :
    1/(2*(word m S p R).length:ℂ)*
      representedTrace (amplificationEquiv N) ρ
        (cycleEight hm S p R N g t (i.castAdd 2)*cycleEight hm S p R N g t (j.castAdd 2))=
      ClockScalar.trace (cycleClock S p R i*cycleClock S p R j) := by
  exact SynchronousBinary.IntervalWord.cycleEight_clock_moments hm S p R N ρ hρ g t i j

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.IntervalWord SynchronousBinary.BinaryWord
open SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixSpectral SynchronousBinary.ClockTrace
open SynchronousBinary.VonNeumannProjection SynchronousBinary.VonNeumannFactor SynchronousBinary.ClockScalar
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

theorem cycle_eight_table_comparison {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : VonNeumannAlgebra H) (L : VonNeumannAlgebra K)
    (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (σ : L.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hσ : σ 1=1)
    (hρtr : ∀ a b, ρ (a*b)=ρ (b*a)) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1)
    (t : ℝ) (ht : 0<t) (hsmall : t<FiniteSpectral.expansionRadius (levels 256 (cycleLevel S p R))) :
    let Φ := amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) N
    let Ψ := amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) L
    let T := representedTrace Φ ρ
    let U := representedTrace Ψ σ
    (∀ Z, U (star Z*Z)=0 → Z=0) →
    Diffuse (amplification (I := Cycle S p R ⊕ Cycle S p R) L) →
    NormalOnProjections (amplification (I := Cycle S p R ⊕ Cycle S p R) L) U →
    ∀ P : Fin 8 → (amplification (I := Cycle S p R ⊕ Cycle S p R) L).toStarSubalgebra,
    (∀ i, IsStarProjection (P i)) →
    (∀ i : Fin 6, P (i.castAdd 2)=Ψ (scalarEmbedding (cycleClock S p R i))) →
    (∀ i j, U (P i*P j)=T (cycleEight hm S p R N g₀ t i*cycleEight hm S p R N g₀ t j)) →
    ∃ g : Matrix (Fin m) (Fin m) L.toStarSubalgebra, IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
      amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
          (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g₀)-
        amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
          (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)≤
        cycleComparisonError S p R+cycleRemainderConstant S p R*t := by
  exact SynchronousBinary.IntervalWord.cycle_eight_table_comparison hm S p hS R N L ρ σ hρ hσ hρtr hσtr g₀ hg₀ ht₀ t ht hsmall

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.IntervalWord SynchronousBinary.BinaryWord
open SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixSpectral SynchronousBinary.ClockTrace
open SynchronousBinary.VonNeumannProjection SynchronousBinary.VonNeumannFactor SynchronousBinary.ClockScalar
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

theorem cycle_raw_eight_comparison {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N₀ : VonNeumannAlgebra H) (ρ : N₀.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hρtr : ∀ a b, ρ (a*b)=ρ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N₀.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1)
    (t : ℝ) (ht : 0<t) (hsmall : t<FiniteSpectral.expansionRadius (levels 256 (cycleLevel S p R)))
    (M : VonNeumannAlgebra K) (hfactor : IsFactor M) (hdiffuse : Diffuse M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0) (hnormal : NormalOnPositive M τ)
    (P : Fin 8 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (hmatch : ∀ i j, τ (P i*P j)=1/(2*(word m S p R).length:ℂ)*
      representedTrace (amplificationEquiv N₀) ρ
        (cycleEight hm S p R N₀ g₀ t i*cycleEight hm S p R N₀ g₀ t j)) :
    ∃ (L : M.toStarSubalgebra) (_hL : IsStarProjection L),
      let V := (L:K →L[ℂ] K).range.topologicalClosure
      ∃ (N : VonNeumannAlgebra V) (σ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
        (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra),
        IsFactor N ∧ NormalOnPositive N σ ∧ σ 1=1 ∧
        (∀ a b, σ (a*b)=σ (b*a)) ∧ (∀ a, σ (star a*a)=0 → a=0) ∧
        IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
        amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g₀)-
          amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)≤
          cycleComparisonError S p R+cycleRemainderConstant S p R*t := by
  exact SynchronousBinary.IntervalWord.cycle_raw_eight_comparison hm S p hS R N₀ ρ hρ hρtr g₀ hg₀ ht₀ t ht hsmall M hfactor hdiffuse τ hτ htr hfaith hnormal P hP hmatch

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype I] [DecidableEq I]

theorem finite_vector_approximation (A : StarSubalgebra ℂ (H →L[ℂ] H)) (T : H →L[ℂ] H)
    (hT : T∈Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H))))
    (v : Space I H) (ε : ℝ) (hε : 0<ε) :
    ∃ a : A, ∀ i, ‖a.val (v i)-T (v i)‖<ε := by
  exact SynchronousBinary.Bicommutant.finite_vector_approximation A T hT v ε hε

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem wotClosed_bicommutant (A : StarSubalgebra ℂ (H →L[ℂ] H))
    (hclosed : IsClosed (ContinuousLinearMapWOT.ofCLM '' (A : Set (H →L[ℂ] H)))) :
    Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H)))=(A : Set (H →L[ℂ] H)) := by
  exact SynchronousBinary.Bicommutant.wotClosed_bicommutant A hclosed

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_normal_matrix_ultraproduct (dims : ℕ → ℕ) (hd : ∀ i, 0 < dims i)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ (M : VonNeumannAlgebra (MatrixTraceHilbert dims hd U))
      (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (F : MatrixTracialQuotient dims (U : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra),
      τ 1=1 ∧ (∀ a b, τ (a*b)=τ (b*a)) ∧
      (∀ a, τ (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnPositive M τ ∧
      ∀ x, τ (F x)=matrixUltratrace dims hd U x := by
  exact SynchronousBinary.MatrixAnalysis.exists_normal_matrix_ultraproduct dims hd U hU

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι : Type*} (dims : ι → ℕ) (L : Filter ι)

theorem matrixQuotient_projection_lift (x : MatrixTracialQuotient dims L)
    (hx : IsStarProjection x) :
    ∃ P : BoundedMatrixSequence dims, (∀ i, IsStarProjection (P.val i)) ∧
      matrixQuotientMk dims L P=x := by
  exact SynchronousBinary.MatrixAnalysis.matrixQuotient_projection_lift dims L x hx

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {κ ι : Type*} [Fintype ι]

theorem matrixQuotient_projection_moments_approximable (dims : κ → ℕ)
    (hd : ∀ n, 0 < dims n) (U : Ultrafilter κ)
    (Q : ι → MatrixTracialQuotient dims (U : Filter κ)) (hQ : ∀ i, IsStarProjection (Q i)) :
    MatrixApproximable (fun i j => (matrixUltratrace dims hd U (Q i*Q j)).re) := by
  exact SynchronousBinary.MatrixAnalysis.matrixQuotient_projection_moments_approximable dims hd U Q hQ

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι : Type*}

theorem projection_sequence_normal_realization (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (P : (n : ℕ) → ι → CMatrix (dims n)) (hP : ∀ n i, IsStarProjection (P n i))
    (m : Moments ι)
    (hm : ∀ i j, Tendsto (fun n => (normalizedTrace (P n i*P n j)).re)
      (U : Filter ℕ) (𝓝 (m i j))) :
    ∃ (M : VonNeumannAlgebra (MatrixTraceHilbert dims hd U))
      (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (F : MatrixTracialQuotient dims (U : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra)
      (Q : ι → M.toStarSubalgebra),
      τ 1=1 ∧ (∀ a b, τ (a*b)=τ (b*a)) ∧
      (∀ a, τ (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnPositive M τ ∧
      (∀ x, τ (F x)=matrixUltratrace dims hd U x) ∧
      (∀ i, IsStarProjection (Q i)) ∧ ∀ i j, (τ (Q i*Q j)).re=m i j := by
  exact SynchronousBinary.MatrixAnalysis.projection_sequence_normal_realization dims hd U hU P hP m hm

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι : Type*} [Fintype ι]

theorem matrixApproximable_iff_normal_matrix_ultraproduct (m : Moments ι) :
    MatrixApproximable m ↔
      ∃ (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
        (M : VonNeumannAlgebra (MatrixTraceHilbert dims hd (hyperfilter ℕ)))
        (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
        (F : MatrixTracialQuotient dims (hyperfilter ℕ : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra)
        (Q : ι → M.toStarSubalgebra),
        τ 1=1 ∧ (∀ a b, τ (a*b)=τ (b*a)) ∧
        (∀ a, τ (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnPositive M τ ∧
        (∀ x, τ (F x)=matrixUltratrace dims hd (hyperfilter ℕ) x) ∧
        (∀ i, IsStarProjection (Q i)) ∧ ∀ i j, (τ (Q i*Q j)).re=m i j := by
  exact SynchronousBinary.MatrixAnalysis.matrixApproximable_iff_normal_matrix_ultraproduct m

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

theorem matrixQuotient_center_scalar {ι : Type*} (dims : ι → ℕ) (hd : ∀ i, 0 < dims i)
    (U : Ultrafilter ι) (x : MatrixTracialQuotient dims (U : Filter ι))
    (hx : ∀ y, Commute x y) : x=matrixUltratrace dims hd U x • 1 := by
  exact SynchronousBinary.MatrixAnalysis.matrixQuotient_center_scalar dims hd U x hx

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

theorem exists_normal_matrix_ultraproduct_factor (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ (M : VonNeumannAlgebra (MatrixTraceHilbert dims hd U))
      (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (F : MatrixTracialQuotient dims (U : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra),
      VonNeumannFactor.IsFactor M ∧ τ 1=1 ∧ (∀ a b, τ (a*b)=τ (b*a)) ∧
      (∀ a, τ (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnPositive M τ ∧
      ∀ x, τ (F x)=matrixUltratrace dims hd U x := by
  exact SynchronousBinary.MatrixAnalysis.exists_normal_matrix_ultraproduct_factor dims hd U hU

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

theorem exists_matrixHalfRankProjection {d : ℕ} (hd : 0 < d) {P : CMatrix d}
    (hP : IsStarProjection P) :
    ∃ Q : CMatrix d, IsStarProjection Q ∧ Q≤P ∧
      |(normalizedTrace Q).re-(normalizedTrace P).re/2|≤1/(d : ℝ) := by
  exact SynchronousBinary.MatrixAnalysis.exists_matrixHalfRankProjection hd hP

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

theorem matrixQuotient_projection_half_trace {ι : Type*} (dims : ι → ℕ)
    (hd : ∀ i, 0 < dims i) (U : Ultrafilter ι)
    (hgrow : Tendsto dims (U : Filter ι) atTop)
    (x : MatrixTracialQuotient dims (U : Filter ι)) (hx : IsStarProjection x) :
    ∃ y : MatrixTracialQuotient dims (U : Filter ι), IsStarProjection y ∧ y*x=y ∧
      (matrixUltratrace dims hd U y).re=(matrixUltratrace dims hd U x).re/2 := by
  exact SynchronousBinary.MatrixAnalysis.matrixQuotient_projection_half_trace dims hd U hgrow x hx

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

theorem exists_diffuse_matrix_ultraproduct_factor (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hgrow : Tendsto dims (U : Filter ℕ) atTop) :
    ∃ (M : VonNeumannAlgebra (MatrixTraceHilbert dims hd U))
      (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (F : MatrixTracialQuotient dims (U : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra),
      VonNeumannFactor.IsFactor M ∧ VonNeumannProjection.Diffuse M ∧ τ 1=1 ∧
      (∀ a b, τ (a*b)=τ (b*a)) ∧ (∀ a, τ (star a*a)=0 → a=0) ∧
      VonNeumannProjection.NormalOnPositive M τ ∧
      ∀ x, τ (F x)=matrixUltratrace dims hd U x := by
  exact SynchronousBinary.MatrixAnalysis.exists_diffuse_matrix_ultraproduct_factor dims hd U hU hgrow

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
variable {ι : Type*}

theorem matrixApproximable_diffuse_factor_realization (m : Moments ι) (hm : MatrixApproximable m) :
    ∃ (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
      (M : VonNeumannAlgebra (MatrixTraceHilbert dims hd (hyperfilter ℕ)))
      (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (F : MatrixTracialQuotient dims (hyperfilter ℕ : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra)
      (Q : ι → M.toStarSubalgebra),
      VonNeumannFactor.IsFactor M ∧ VonNeumannProjection.Diffuse M ∧ τ 1=1 ∧
      (∀ a b, τ (a*b)=τ (b*a)) ∧ (∀ a, τ (star a*a)=0 → a=0) ∧
      VonNeumannProjection.NormalOnPositive M τ ∧
      (∀ x, τ (F x)=matrixUltratrace dims hd (hyperfilter ℕ) x) ∧
      (∀ i, IsStarProjection (Q i)) ∧ ∀ i j, (τ (Q i*Q j)).re=m i j := by
  exact SynchronousBinary.MatrixAnalysis.matrixApproximable_diffuse_factor_realization m hm

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
variable {ι : Type*}

theorem matrixQuotient_equiv_all_projection_moments {κ H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (dims : κ → ℕ) (hd : ∀ i, 0 < dims i) (U : Ultrafilter κ)
    (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (F : MatrixTracialQuotient dims (U : Filter κ) ≃⋆ₐ[ℂ] M.toStarSubalgebra)
    (hF : ∀ x, τ (F x)=matrixUltratrace dims hd U x)
    [Fintype ι] (Q : ι → M.toStarSubalgebra) (hQ : ∀ i, IsStarProjection (Q i)) :
    MatrixApproximable (fun i j => (τ (Q i*Q j)).re) := by
  exact SynchronousBinary.MatrixAnalysis.matrixQuotient_equiv_all_projection_moments dims hd U M τ F hF Q hQ

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

theorem matrixApproximable_scaled_projection_diffuse_realization {A ι : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ρ : A →ₚ[ℂ] ℂ) (hρtr : ∀ a b, ρ (a*b)=ρ (b*a))
    (X : ι → A) (hX : ∀ i, IsStarProjection (X i)) (c : ℝ)
    (hm : MatrixApproximable (fun i j => ((c : ℂ)*ρ (X i*X j)).re)) :
    ∃ (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
      (M : VonNeumannAlgebra (MatrixTraceHilbert dims hd (hyperfilter ℕ)))
      (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (F : MatrixTracialQuotient dims (hyperfilter ℕ : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra)
      (Q : ι → M.toStarSubalgebra),
      VonNeumannFactor.IsFactor M ∧ VonNeumannProjection.Diffuse M ∧ τ 1=1 ∧
      (∀ a b, τ (a*b)=τ (b*a)) ∧ (∀ a, τ (star a*a)=0 → a=0) ∧
      VonNeumannProjection.NormalOnPositive M τ ∧
      (∀ x, τ (F x)=matrixUltratrace dims hd (hyperfilter ℕ) x) ∧
      (∀ i, IsStarProjection (Q i)) ∧ ∀ i j, τ (Q i*Q j)=(c : ℂ)*ρ (X i*X j) := by
  exact SynchronousBinary.MatrixAnalysis.matrixApproximable_scaled_projection_diffuse_realization ρ hρtr X hX c hm

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

theorem matrixFinite_positive_contraction_lift (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (T : MatrixFiniteOperatorAlgebra dims hd U) (hT : 0≤T) (hT1 : T≤1) :
    ∃ B : BoundedMatrixSequence dims, (∀ n, 0≤B.val n ∧ B.val n≤1) ∧
      matrixFiniteEmbedding dims hd U (matrixQuotientMk dims (U : Filter ℕ) B)=T := by
  exact SynchronousBinary.MatrixAnalysis.matrixFinite_positive_contraction_lift dims hd U hU T hT hT1

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

theorem matrixFinite_povm_lift {I : Type*} [Fintype I] [Nonempty I]
    (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (T : I → MatrixFiniteOperatorAlgebra dims hd U)
    (hT : ∀ i, 0≤T i) (hs : ∑ i, T i=1) :
    ∃ B : I → BoundedMatrixSequence dims,
      (∀ i n, 0≤(B i).val n) ∧ (∀ n, ∑ i, (B i).val n=1) ∧
      ∀ i, matrixFiniteEmbedding dims hd U (matrixQuotientMk dims (U : Filter ℕ) (B i))=T i := by
  exact SynchronousBinary.MatrixAnalysis.matrixFinite_povm_lift dims hd U hU T hT hs

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

theorem normalize_corner_effects {I : Type*} [Fintype I] [Nonempty I] {d : ℕ}
    (E : CMatrix d) (hE : IsStarProjection E) (A : I → CMatrix d)
    (hA : ∀ i, 0≤A i) (hAE : ∀ i, A i≤E)
    (hEA : ∀ i, E*A i*E=A i) (r : ℕ) :
    ∃ C : I → CMatrix d, (∀ i, 0≤C i) ∧ (∑ i, C i=E) ∧
      (∀ i, E*C i*E=C i) ∧
      ∀ i, rectHSNorm r (C i-A i)≤2*rectHSNorm r ((∑ j, A j)-E) := by
  exact SynchronousBinary.MatrixAnalysis.normalize_corner_effects E hE A hA hAE hEA r

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

theorem matrixFinite_corner_povm_lift {I : Type*} [Fintype I] [Nonempty I]
    (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (E : MatrixFiniteOperatorAlgebra dims hd U) (hE : IsStarProjection E)
    (T : I → MatrixFiniteOperatorAlgebra dims hd U)
    (hT : ∀ i, 0≤T i) (hs : ∑ i, T i=E) (hET : ∀ i, E*T i*E=T i) :
    ∃ (P : BoundedMatrixSequence dims) (B : I → BoundedMatrixSequence dims),
      (∀ n, IsStarProjection (P.val n)) ∧
      (matrixFiniteEmbedding dims hd U (matrixQuotientMk dims (U : Filter ℕ) P)=E) ∧
      (∀ i n, 0≤(B i).val n) ∧ (∀ n, ∑ i, (B i).val n=P.val n) ∧
      (∀ i n, P.val n*(B i).val n*P.val n=(B i).val n) ∧
      ∀ i, matrixFiniteEmbedding dims hd U (matrixQuotientMk dims (U : Filter ℕ) (B i))=T i := by
  exact SynchronousBinary.MatrixAnalysis.matrixFinite_corner_povm_lift dims hd U hU E hE T hT hs hET

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

theorem corner_povm_moments_realizable {d : ℕ} {I : Type*} [Fintype I]
    (E : CMatrix d) (hE : IsStarProjection E) (hne : E≠0)
    (A : I → CMatrix d) (hA : ∀ i, 0≤A i)
    (hs : ∑ i, A i=E) (hEA : ∀ i, E*A i*E=A i) :
    MatrixPOVMRealizable (fun i j => (A i*A j).trace.re/E.trace.re) := by
  exact SynchronousBinary.MatrixAnalysis.corner_povm_moments_realizable E hE hne A hA hs hEA

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

theorem matrixFinite_corner_povm_moments_approximable {I : Type*} [Fintype I] [Nonempty I]
    (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (E : MatrixFiniteOperatorAlgebra dims hd U) (hE : IsStarProjection E) (hne : E≠0)
    (T : I → MatrixFiniteOperatorAlgebra dims hd U)
    (hT : ∀ i, 0≤T i) (hs : ∑ i, T i=E) (hET : ∀ i, E*T i*E=T i) :
    MatrixPOVMApproximable (fun i j =>
      (matrixFiniteTrace dims hd U (T i*T j)).re/(matrixFiniteTrace dims hd U E).re) := by
  exact SynchronousBinary.MatrixAnalysis.matrixFinite_corner_povm_moments_approximable dims hd U hU E hE hne T hT hs hET

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis Filter
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

theorem matrixQuotient_equiv_corner_povm_moments {A I : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype I] [Nonempty I]
    (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (τ : A →ₚ[ℂ] ℂ) (F : MatrixTracialQuotient dims (U : Filter ℕ) ≃⋆ₐ[ℂ] A)
    (hF : ∀ x, τ (F x)=matrixUltratrace dims hd U x)
    (E : A) (hE : IsStarProjection E) (hne : E≠0)
    (T : I → A) (hT : ∀ i, 0≤T i) (hs : ∑ i, T i=E) (hET : ∀ i, E*T i*E=T i) :
    MatrixPOVMApproximable (fun i j => (τ (T i*T j)).re/(τ E).re) := by
  exact SynchronousBinary.MatrixAnalysis.matrixQuotient_equiv_corner_povm_moments dims hd U hU τ F hF E hE hne T hT hs hET

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis SynchronousBinary.IntervalWord
open SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixSpectral SynchronousBinary.ClockTrace
open SynchronousBinary.VonNeumannProjection SynchronousBinary.VonNeumannFactor Filter
open scoped Topology ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

theorem cycle_raw_eight_comparison_coordinates {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N₀ : VonNeumannAlgebra H) (ρ : N₀.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hρtr : ∀ a b, ρ (a*b)=ρ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N₀.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1)
    (t : ℝ) (ht : 0<t) (hsmall : t<FiniteSpectral.expansionRadius (levels 256 (cycleLevel S p R)))
    (M : VonNeumannAlgebra K) (hfactor : IsFactor M) (hdiffuse : Diffuse M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0) (hnormal : NormalOnPositive M τ)
    (P : Fin 8 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (hmatch : ∀ i j, τ (P i*P j)=1/(2*(word m S p R).length:ℂ)*
      representedTrace (amplificationEquiv N₀) ρ
        (cycleEight hm S p R N₀ g₀ t i*cycleEight hm S p R N₀ g₀ t j)) :
    ∃ (L : M.toStarSubalgebra) (_hL : IsStarProjection L),
      let V := (L:K →L[ℂ] K).range.topologicalClosure
      ∃ (N : VonNeumannAlgebra V) (σ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
        (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra)
        (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ]
          Matrix (Cycle S p R ⊕ Cycle S p R) (Cycle S p R ⊕ Cycle S p R) N.toStarSubalgebra),
        IsFactor N ∧ NormalOnPositive N σ ∧ σ 1=1 ∧
        (∀ a b, σ (a*b)=σ (b*a)) ∧ (∀ a, σ (star a*a)=0 → a=0) ∧
        IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
        (∀ a, (∑ i, σ (Φ a i i))=(2*(word m S p R).length:ℂ)*τ a) ∧
        amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g₀)-
          amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)≤
          cycleComparisonError S p R+cycleRemainderConstant S p R*t := by
  exact SynchronousBinary.IntervalWord.cycle_raw_eight_comparison_coordinates hm S p hS R N₀ ρ hρ hρtr g₀ hg₀ ht₀ t ht hsmall M hfactor hdiffuse τ hτ htr hfaith hnormal P hP hmatch

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis SynchronousBinary.IntervalWord
open SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixSpectral SynchronousBinary.ClockTrace
open SynchronousBinary.VonNeumannProjection SynchronousBinary.VonNeumannFactor Filter
open scoped Topology ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

theorem matrixQuotient_embedded_projection_blocks_approximable {A B I : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [Fintype I] [DecidableEq I] [Nonempty I]
    (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (τ : B →ₚ[ℂ] ℂ) (F : MatrixTracialQuotient dims (U : Filter ℕ) ≃⋆ₐ[ℂ] B)
    (hF : ∀ x, τ (F x)=matrixUltratrace dims hd U x)
    (σ : A →ₚ[ℂ] ℂ) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (ψ : Matrix I I A →⋆ₙₐ[ℂ] B) (c : ℝ) (hc : c≠0)
    (hψ : ∀ X, τ (ψ X)=(c:ℂ)*(∑ i, σ (X i i)))
    (G : Matrix I I A) (hG : IsStarProjection G) (hGt : (∑ i, σ (G i i))=1) :
    MatrixPOVMApproximable (fun i j => (σ (star (G i j)*G i j)).re) := by
  exact SynchronousBinary.MatrixAnalysis.matrixQuotient_embedded_projection_blocks_approximable dims hd U hU τ F hF σ hσtr ψ c hc hψ G hG hGt

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis SynchronousBinary.IntervalWord
open SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixSpectral SynchronousBinary.ClockTrace
open SynchronousBinary.VonNeumannProjection SynchronousBinary.VonNeumannFactor Filter
open scoped Topology ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

theorem matrixQuotient_clock_projection_blocks_approximable {A B I J : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
    (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (τ : B →ₚ[ℂ] ℂ) (F : MatrixTracialQuotient dims (U : Filter ℕ) ≃⋆ₐ[ℂ] B)
    (hF : ∀ x, τ (F x)=matrixUltratrace dims hd U x)
    (σ : A →ₚ[ℂ] ℂ) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (Φ : B ≃⋆ₐ[ℂ] Matrix (I ⊕ I) (I ⊕ I) A) (d : ℝ) (hdne : d≠0)
    (hΦ : ∀ a, (∑ i, σ (Φ a i i))=(d:ℂ)*τ a)
    (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (G : Matrix J J A) (hG : IsStarProjection G) (hGt : (∑ i, σ (G i i))=1) :
    MatrixPOVMApproximable (fun i j => (σ (star (G i j)*G i j)).re) := by
  exact SynchronousBinary.MatrixAnalysis.matrixQuotient_clock_projection_blocks_approximable dims hd U hU τ F hF σ hσtr Φ d hdne hΦ p hp x hx hx1 G hG hGt

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis SynchronousBinary.IntervalWord
open SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixSpectral SynchronousBinary.ClockTrace
open SynchronousBinary.VonNeumannProjection SynchronousBinary.VonNeumannFactor Filter
open scoped Topology ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

theorem cycle_approximable_eight_competitor {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N₀ : VonNeumannAlgebra H) (ρ : N₀.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hρtr : ∀ a b, ρ (a*b)=ρ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N₀.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1)
    (t : ℝ) (ht : 0<t) (hsmall : t<FiniteSpectral.expansionRadius (levels 256 (cycleLevel S p R)))
    (happrox : MatrixApproximable (fun i j =>
      (1/(2*(word m S p R).length:ℂ)*representedTrace (amplificationEquiv N₀) ρ
        (cycleEight hm S p R N₀ g₀ t i*cycleEight hm S p R N₀ g₀ t j)).re)) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K),
      ∃ (N : VonNeumannAlgebra K) (σ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
        (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra),
        σ 1=1 ∧ (∀ a b, σ (a*b)=σ (b*a)) ∧ IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
        MatrixPOVMApproximable (fun i j => (σ (star (g i j)*g i j)).re) ∧
        amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g₀)-
          amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)≤
          cycleComparisonError S p R+cycleRemainderConstant S p R*t := by
  exact SynchronousBinary.IntervalWord.cycle_approximable_eight_competitor hm S p hS R N₀ ρ hρ hρtr g₀ hg₀ ht₀ t ht hsmall happrox

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis SynchronousBinary.IntervalWord
open SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixSpectral SynchronousBinary.ClockTrace
open SynchronousBinary.VonNeumannProjection SynchronousBinary.VonNeumannFactor Filter
open scoped Topology ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

theorem nonapproximable_povm_eight_encoding {m : ℕ} (hm : 0<m)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hρtr : ∀ a b, ρ (a*b)=ρ (b*a))
    (T : Fin m → N.toStarSubalgebra) (hT : ∀ i, 0≤T i) (hs : ∑ i, T i=1)
    (hnot : ¬MatrixPOVMApproximable (fun i j => (ρ (T i*T j)).re)) :
    ∃ (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) (t : ℝ),
      (∀ i, IsStarProjection (cycleEight hm S p R N (povmBlockProjection T) t i)) ∧
      ¬MatrixApproximable (fun i j =>
        (1/(2*(word m S p R).length:ℂ)*representedTrace (amplificationEquiv N) ρ
          (cycleEight hm S p R N (povmBlockProjection T) t i*
            cycleEight hm S p R N (povmBlockProjection T) t j)).re) := by
  exact SynchronousBinary.IntervalWord.nonapproximable_povm_eight_encoding hm N ρ hρ hρtr T hT hs hnot

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis SynchronousBinary.IntervalWord
open SynchronousBinary.HilbertMatrix SynchronousBinary.MatrixSpectral SynchronousBinary.ClockTrace
open SynchronousBinary.VonNeumannProjection SynchronousBinary.VonNeumannFactor Filter
open scoped Topology ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

theorem eight_projection_compression {h : ℕ} (hh : 0<h)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (P : Fin h → N.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (hnot : ¬MatrixApproximable (fun i j => (τ (P i*P j)).re)) :
    ∃ k : ℕ, 0<k ∧ ∃ X : Fin 8 → Matrix (Fin (2*k)) (Fin (2*k)) N.toStarSubalgebra,
      (∀ i, IsStarProjection (X i)) ∧
      ¬MatrixApproximable (fun i j => (1/(2*k:ℂ)*(∑ r, τ ((X i*X j) r r))).re) := by
  exact SynchronousBinary.eight_projection_compression hh N τ hτ htr P hP hnot

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis
open scoped BigOperators
universe u

theorem prime_five_uniform_kazhdan_bound :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (d : ℕ)
      (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (ρ : PrimeFiveRankThreeCover.Cover d →* (H ≃ₗᵢ[ℂ] H)) (x : H),
      x ∈ (hilbertUnitaryInvariants ρ)ᗮ →
      ∃ g ∈ PrimeFiveRankThreeCover.rootGeneratingSet d, κ * ‖x‖ ≤ ‖ρ g x - x‖ := by
  refine ⟨primeFiveKazhdanConstant, primeFiveKazhdanConstant_pos, ?_⟩
  intro d H _ _ _ ρ x hx
  exact coverRootGeneratingSet_displacement d ρ x hx

theorem integral_shear_generator_kazhdan_bound
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : IntegralShear.ShearGroup →* (H ≃ₗᵢ[ℂ] H)) (x : H)
    (hx : x ∈ (hilbertUnitaryInvariants ρ)ᗮ) :
    ∃ r : Compressor.Root, (1 / 2401 : ℝ) * ‖x‖ ≤ ‖ρ (IntegralShear.of r) x - x‖ := by
  classical
  obtain ⟨g, hg, hmove⟩ := integralShear_hilbertKazhdanBound H ρ x hx
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hg
  exact ⟨r, hmove⟩

theorem compressor_uniform_generator_gap :
    ∃ κ : ℝ, 0 < κ ∧ ∀
      (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (ρ : Compressor.GroupQ →* (H ≃ₗᵢ[ℂ] H)) (x : H),
      x ∈ (hilbertUnitaryInvariants ρ)ᗮ →
      (∃ j : Fin 48, κ * ‖x‖ ≤ ‖ρ (Compressor.generatorTuple j) x - x‖) ∧
      κ ^ 2 * ‖x‖ ^ 2 ≤ ∑ j : Fin 48, ‖ρ (Compressor.generatorTuple j) x - x‖ ^ 2 := by
  refine ⟨Compressor.generatorKazhdanConstant, Compressor.generatorKazhdanConstant_pos, ?_⟩
  intro H _ _ _ ρ x hx
  exact ⟨Compressor.generatorTuple_displacement ρ x hx,
    Compressor.generatorTuple_energy ρ x hx⟩

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis SynchronousBinary.Compressor Filter
open scoped Topology

theorem matrixQuotient_unitary_lift {ι : Type*} (dims : ι → ℕ)
    (hd : ∀ i, 0 < dims i) (L : Filter ι)
    (u : unitary (MatrixTracialQuotient dims L)) :
    ∃ U : (i : ι) → UnitaryMatrix (dims i),
      matrixQuotientMk dims L (boundedUnitarySequence dims U) = u.val := by
  exact exists_matrixQuotient_unitary_lift dims hd L u

theorem matrixMarkov_diagonal_internal_iff (dims : ℕ → ℕ) {h : ℕ} [NeZero h]
    (V : (n : ℕ) → Fin h → UnitaryMatrix (dims n)) (hd : ∀ n, 0 < dims n)
    (L : Ultrafilter ℕ) (hL : (L : Filter ℕ) ≤ atTop)
    (κ : ℝ) (hgap : MatrixMarkovSpectralGap dims V hd L κ)
    (S : (n : ℕ) → StarSubalgebra ℂ (CMatrix (dims n))) :
    matrixInternalQuotient dims S (L : Filter ℕ) = matrixRelativeCommutant dims V (L : Filter ℕ) ↔
      Tendsto (((matrixUniformMarkovPower dims V hd (matrixMarkovDiagonalPower dims V hd κ)).sub
        (matrixUniformExpectation dims S hd)).coordinateMixedNorm hd) (L : Filter ℕ) (𝓝 0) := by
  exact matrixMarkovDiagonalPower_internal_iff dims V hd L hL κ hgap S

theorem compressor_uniform_matrix_trace_gap :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      ∀ (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n) (L : Ultrafilter ℕ), (L : Filter ℕ) ≤ atTop →
        ∀ (φ : GroupQ →* unitary (MatrixTracialQuotient dims (L : Filter ℕ))),
          ∃ V : (n : ℕ) → Fin 48 → UnitaryMatrix (dims n),
            (∀ j, matrixTupleClass dims V (L : Filter ℕ) j = (φ (generatorTuple j)).val) ∧
            MatrixMarkovSpectralGap dims V hd L κ := by
  exact SynchronousBinary.Compressor.exists_uniform_generatorTuple_matrixGap

theorem compressor_uniform_matrix_expectation :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      ∀ (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n) (L : Ultrafilter ℕ)
        (hL : (L : Filter ℕ) ≤ atTop)
        (φ : GroupQ →* unitary (MatrixTracialQuotient dims (L : Filter ℕ))),
        ∃ (V : (n : ℕ) → Fin 48 → UnitaryMatrix (dims n)) (ell : ℕ → ℕ),
          (∀ j, matrixTupleClass dims V (L : Filter ℕ) j = (φ (generatorTuple j)).val) ∧
          MatrixMarkovSpectralGap dims V hd L κ ∧
          (∀ n, 0 < ell n) ∧ Tendsto ell (L : Filter ℕ) atTop ∧
          (matrixUniformMarkovPower dims V hd ell).quotientMap (L : Filter ℕ) =
            matrixRelativeExpectation dims V hd L hL ∧
          (∀ k : ℕ → ℕ, Tendsto k (L : Filter ℕ) atTop → (∀ᶠ n in (L : Filter ℕ), k n ≤ ell n) →
            (matrixUniformMarkovPower dims V hd k).quotientMap (L : Filter ℕ) =
              matrixRelativeExpectation dims V hd L hL) ∧
          LinearMap.range (matrixRelativeExpectation dims V hd L hL) =
            (unitaryRepresentationCommutant φ ⊤).toSubalgebra.toSubmodule ∧
          (∀ x : MatrixTracialQuotient dims (L : Filter ℕ),
            κ * ‖matrixHilbertEmbedding dims hd L (x - matrixRelativeExpectation dims V hd L hL x)‖ ^ 2 ≤
              matrixMarkovEnergy dims V hd L x) := by
  exact SynchronousBinary.Compressor.exists_uniform_generatorTuple_expectation

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis SynchronousBinary.Compressor Filter

theorem matrix_spectral_gap_internal_commutant (dims : ℕ → ℕ) {h : ℕ} [NeZero h]
    (U : (n : ℕ) → Fin h → UnitaryMatrix (dims n)) (hd : ∀ n, 0 < dims n)
    (L : Ultrafilter ℕ) (hL : (L : Filter ℕ) ≤ atTop) (κ : ℝ)
    (hgap : MatrixMarkovSpectralGap dims U hd L κ) :
    ∃ A : (n : ℕ) → StarSubalgebra ℂ (CMatrix (dims n)),
      matrixRelativeExpectation dims U hd L hL = matrixQuotientExpectation dims A hd (L : Filter ℕ) ∧
      matrixRelativeCommutant dims U (L : Filter ℕ) = matrixInternalQuotient dims A (L : Filter ℕ) ∧
      starSubalgebraCenter (matrixRelativeCommutant dims U (L : Filter ℕ)) =
        matrixInternalQuotient dims (fun n => starSubalgebraCenter (A n)) (L : Filter ℕ) := by
  exact exists_matrixALT_internal_relative_commutant_and_center dims U hd L hL κ hgap

theorem compressor_matrix_internal_commutant (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (L : Ultrafilter ℕ) (hL : (L : Filter ℕ) ≤ atTop)
    (φ : GroupQ →* unitary (MatrixTracialQuotient dims (L : Filter ℕ))) :
    ∃ A : (n : ℕ) → StarSubalgebra ℂ (CMatrix (dims n)),
      unitaryRepresentationCommutant φ ⊤ = matrixInternalQuotient dims A (L : Filter ℕ) ∧
      starSubalgebraCenter (unitaryRepresentationCommutant φ ⊤) =
        matrixInternalQuotient dims (fun n => starSubalgebraCenter (A n)) (L : Filter ℕ) := by
  exact SynchronousBinary.Compressor.exists_matrix_internal_commutant dims hd L hL φ

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis SynchronousBinary.Compressor Filter

theorem compressor_positive_internal_commutant (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (L : Ultrafilter ℕ) (hL : (L : Filter ℕ) ≤ atTop)
    (φ : GroupQ →* unitary (MatrixTracialQuotient dims (L : Filter ℕ))) :
    ∃ A : (n : ℕ) → StarSubalgebra ℂ (CMatrix (dims n)),
      unitaryRepresentationCommutant φ positiveSubgroup = matrixInternalQuotient dims A (L : Filter ℕ) ∧
      starSubalgebraCenter (unitaryRepresentationCommutant φ positiveSubgroup) =
        matrixInternalQuotient dims (fun n => starSubalgebraCenter (A n)) (L : Filter ℕ) := by
  exact SynchronousBinary.Compressor.exists_positive_matrix_internal_commutant dims hd L hL φ

theorem compressor_matrix_centralizer_normalized (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (L : Ultrafilter ℕ) (hL : (L : Filter ℕ) ≤ atTop)
    (φ : GroupQ →* unitary (MatrixTracialQuotient dims (L : Filter ℕ))) :
    ∀ g, φ g ∈ Subgroup.normalizer
      (Subgroup.centralizer (Set.range (φ.comp positiveSubgroup.subtype)) :
        Set (unitary (MatrixTracialQuotient dims (L : Filter ℕ)))) := by
  exact SynchronousBinary.Compressor.matrixCentralizer_normalized dims hd L hL φ

theorem lambda_matrix_J_trivial (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (L : Ultrafilter ℕ) (hL : (L : Filter ℕ) ≤ atTop)
    (φ : Lambda.GroupLambda →* unitary (MatrixTracialQuotient dims (L : Filter ℕ))) :
    φ Lambda.JElement = 1 := by
  exact SynchronousBinary.Construction.lambda_matrix_J_eq_one dims hd L hL φ

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis Filter

theorem lambda_matrix_nonembedding (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (L : Ultrafilter ℕ) (hL : (L : Filter ℕ) ≤ atTop)
    (φ : Lambda.GroupLambda →* unitary (MatrixTracialQuotient dims (L : Filter ℕ))) :
    Lambda.JElement ≠ 1 ∧ ¬Function.Injective φ := by
  exact SynchronousBinary.Construction.lambda_matrix_nonembedding dims hd L hL φ

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.MatrixAnalysis SynchronousBinary.Construction

theorem sigma_nontrivial_uniform_approximation :
    J_sigma ≠ 1 ∧ ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 0 < d →
        ∀ f : MatrixAssignment (SolutionGroup.Generator (Fin 1889684)) d,
          IsApproxRepresentation (SolutionGroup.relators numberedSystem) δ f →
            unitaryLength (f (FreeGroup.of none)) < η := by
  exact sigma_nontrivial_and_approximation_bound

theorem sigma_uniform_matrix_obstruction :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℕ), 0 < d →
      ∀ f : MatrixAssignment (SolutionGroup.Generator (Fin 1889684)) d,
        IsApproxRepresentation (SolutionGroup.relators numberedSystem) δ f →
          f (FreeGroup.of none) ≠ -1 := by
  exact sigma_matrix_uniform_obstruction

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.QuantumCorrelations Filter

theorem sigma_matrix_J_trivial (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (φ : Construction.SigmaGroup →*
      unitary (MatrixAnalysis.MatrixTracialQuotient dims (hyperfilter ℕ : Filter ℕ))) :
    φ Construction.J_sigma = 1 := by
  exact Construction.sigma_matrix_J_eq_one dims hd φ

theorem finite_nonapproximable_projection_family :
    ∃ h : ℕ, 0 < h ∧ ∃ (m : Moments (Fin h)) (r : NormalTracialRealization m),
      ∃ ε : ℝ, 0 < ε ∧ ∀ (d : ℕ), 0 < d →
        ∀ E : Fin h → Matrix (Fin d) (Fin d) ℂ, (∀ i, IsMatrixProjection (E i)) →
          ∃ i j, ε ≤ ‖r.trace (r.projections i * r.projections j) -
            Matrix.trace (E i * E j) / (d : ℂ)‖ := by
  exact exists_finite_projection_uniform_gap

theorem eight_question_strict_separation :
    {p : Table (Fin 8) | p ∈ closure {q : Table (Fin 8) | FiniteTensorRealizable q} ∧ SynchronousTable p} ⊂
      {p : Table (Fin 8) | CommutingRealizable p ∧ SynchronousTable p} := by
  exact eight_question_synchronous_quantum_strict_subset

theorem four_eight_main :
    ({p : Table (Fin 4) | p ∈ closure {q : Table (Fin 4) | FiniteTensorRealizable q} ∧ SynchronousTable p} =
      {p : Table (Fin 4) | CommutingRealizable p ∧ SynchronousTable p}) ∧
    ({p : Table (Fin 8) | p ∈ closure {q : Table (Fin 8) | FiniteTensorRealizable q} ∧ SynchronousTable p} ⊂
      {p : Table (Fin 8) | CommutingRealizable p ∧ SynchronousTable p}) := by
  exact SynchronousBinary.QuantumCorrelations.four_eight_main

end PaperChecks

namespace PaperChecks
open SynchronousBinary SynchronousBinary.FourGraded

theorem four_associated_graded_all_degrees
    {A : Type*} [CStarAlgebra A] (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i))
    (c : Fin 4 → Fin 4 → ℂ) (hc : ∀ i, Commute (P i) (∑ j, c i j • P j)) (k : ℕ) :
    Module.finrank ℂ (AssociatedWordDegree (K := ℂ) P k) ≤
      Module.finrank ℂ (universalDegree c k) := by
  exact associated_word_degree_dimension_le P (fun i => (hP i).isIdempotentElem) c hc k

theorem four_complex_equal_specialization (a : Fin 6 → ℝ)
    (ha : AlgebraicIndependent ℚ a) (k : ℕ) :
    Module.finrank ℂ (universalDegree (sixWeights (fun e => (a e : ℂ))) k) ≤
      Module.finrank ℂ (universalDegree (sixWeights (fun _ : Fin 6 => (1 : ℂ))) k) := by
  exact real_six_weights_equal_specialization a ha k

theorem four_normal_stationary_counterexample
    (h : (normalTracialMomentSet (Fin 4) \ closure (finiteNormalTracialMomentSet (Fin 4))).Nonempty) :
    ∃ (m : Moments (Fin 4)) (r : NormalTracialRealization m) (a : Fin 6 → ℝ),
      m ∉ closure (finiteNormalTracialMomentSet (Fin 4)) ∧
      AlgebraicIndependent ℚ a ∧
      ∀ i, Commute (r.projections i) (∑ j, sixWeights a i j • r.projections j) := by
  exact normal_stationary_counterexample h

end PaperChecks

namespace PaperChecks
open SynchronousBinary
open scoped ComplexOrder

theorem four_equal_weight_sharp_degree (k : ℕ) :
    Module.finrank ℂ (FourGraded.universalDegree
      (FourGraded.sixWeights (fun _ : Fin 6 => (1 : ℂ))) k) ≤ (k+1)^2 := by
  exact FourGraded.paper_equal_weights_degree_sharp k

theorem subexponential_arbitrary_tracial_approximation
    {N : ℕ} {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (P : Fin N → A) (hP : ∀ i, IsStarProjection (P i))
    (hg : Filter.Tendsto (fun n : ℕ =>
      (Module.finrank ℂ (FourWordSpan.wordSpace (K:=ℂ) P n):ℝ)^((1:ℝ)/n))
      Filter.atTop (nhds 1)) :
    (fun i j => (τ (P i*P j)).re) ∈ closure {m : Moments (Fin N) | MatrixRealizable m} := by
  exact (matrixApproximable_iff_mem_closure _).mp
    (GrowthAnalysis.arbitrary_tracial_subexponential_matrixApproximable τ hτ htr P hP hg)

end PaperChecks

namespace PaperChecks
open SynchronousBinary.TracialUltrapower
open scoped ComplexOrder
variable {ι A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
variable (hτ : τ 1=1) (U : Ultrafilter ι)

theorem tracial_ultrapower_trace :
    ultratrace τ htr hτ U 1=1 ∧
    (∀ x y, ultratrace τ htr hτ U (x+y)=ultratrace τ htr hτ U x+ultratrace τ htr hτ U y) ∧
    (∀ z x, ultratrace τ htr hτ U (z • x)=z*ultratrace τ htr hτ U x) ∧
    (∀ x, ultratrace τ htr hτ U (star x)=star (ultratrace τ htr hτ U x)) ∧
    (∀ x y, ultratrace τ htr hτ U (x*y)=ultratrace τ htr hτ U (y*x)) := by
  exact ⟨ultratrace_one τ htr hτ U,ultratrace_add τ htr hτ U,
    ultratrace_smul τ htr hτ U,ultratrace_star τ htr hτ U,ultratrace_mul_comm τ htr hτ U⟩

theorem tracial_ultrapower_positive_faithful :
    ∀ x : TraceQuotient τ htr (U : Filter ι),
      0 ≤ (ultratrace τ htr hτ U (star x*x)).re ∧
      (ultratrace τ htr hτ U (star x*x)).im=0 ∧
      (ultratrace τ htr hτ U (star x*x)=0 ↔ x=0) := by
  intro x
  exact ⟨ultratrace_gram_nonneg τ htr hτ U x,ultratrace_gram_im τ htr hτ U x,
    ultratrace_faithful τ htr hτ U x⟩

theorem tracial_ultrapower_diagonal (hfaith : ∀ a, τ (star a*a)=0 → a=0) :
    (∀ a, ultratrace τ htr hτ U (diagonal τ htr U a)=τ a) ∧
      Function.Injective (diagonal τ htr U) := by
  exact ⟨diagonal_trace τ htr hτ U,diagonal_injective τ htr hτ U hfaith⟩

end PaperChecks

namespace PaperChecks
open SynchronousBinary
open scoped ComplexOrder

theorem hyperfinite_factor_and_trace :
    VonNeumannFactor.IsFactor Hyperfinite.R ∧ VonNeumannProjection.Diffuse Hyperfinite.R ∧
    Hyperfinite.trace 1=1 ∧
    (∀ a b, Hyperfinite.trace (a*b)=Hyperfinite.trace (b*a)) ∧
    (∀ a, Hyperfinite.trace (star a*a)=0 → a=0) ∧
    VonNeumannProjection.NormalOnPositive Hyperfinite.R Hyperfinite.trace := by
  exact ⟨Hyperfinite.isFactor,Hyperfinite.diffuse,Hyperfinite.trace_one,Hyperfinite.trace_cyclic,
    Hyperfinite.trace_faithful,Hyperfinite.trace_normal⟩

theorem hyperfinite_matrix_copies (d : ℕ) (hd : 0<d) :
    ∃ π : MatrixAnalysis.CMatrix d →⋆ₐ[ℂ] Hyperfinite.R.toStarSubalgebra,
      Function.Injective π ∧ ∀ a, Hyperfinite.trace (π a)=MatrixAnalysis.normalizedTrace a := by
  exact Hyperfinite.every_matrix_dimension d hd

theorem hyperfinite_matrix_stages :
    (∀ n, Fintype.card (HyperfiniteConstruction.Stage n)=(n+1).factorial) ∧
    (∀ n, Function.Injective (Hyperfinite.stageMap n)) ∧
    (∀ n a, Hyperfinite.trace (Hyperfinite.stageMap n a)=HyperfiniteConstruction.stageTrace a) ∧
    (∀ (n m : ℕ) (h : n ≤ m) (a : HyperfiniteConstruction.StageMatrix n),
      Hyperfinite.stageMap n a=Hyperfinite.stageMap m (HyperfiniteConstruction.embed h a)) := by
  exact ⟨HyperfiniteConstruction.stage_card,Hyperfinite.stageMap_injective,
    Hyperfinite.stageMap_trace,fun n m h a => Hyperfinite.stageMap_compatible h a⟩

theorem hyperfinite_stage_vector_density (T : Hyperfinite.R.toStarSubalgebra)
    (v : Hyperfinite.H) (ε : ℝ) (hε : 0<ε) :
    ∃ (n : ℕ) (a : HyperfiniteConstruction.StageMatrix n),
      ‖(Hyperfinite.stageMap n a).val v-T.val v‖<ε := by
  exact Hyperfinite.finite_stage_vector_approximation T v ε hε

theorem hyperfinite_stage_weak_density (T : Hyperfinite.R.toStarSubalgebra) :
    ContinuousLinearMapWOT.ofCLM T.val ∈ closure
      {S | ∃ (n : ℕ) (a : HyperfiniteConstruction.StageMatrix n),
        S=ContinuousLinearMapWOT.ofCLM (Hyperfinite.stageMap n a).val} := by
  exact Hyperfinite.finite_stage_weak_density T

theorem hyperfinite_ultrapower_diagonal :
    (∀ x : Hyperfinite.Ultrapower, Hyperfinite.ultrapowerTrace (star x*x)=0 ↔ x=0) ∧
    (∀ a, Hyperfinite.ultrapowerTrace (Hyperfinite.diagonal a)=Hyperfinite.trace a) ∧
    Function.Injective Hyperfinite.diagonal := by
  exact ⟨Hyperfinite.ultrapowerTrace_faithful,Hyperfinite.diagonal_trace,Hyperfinite.diagonal_injective⟩

end PaperChecks

namespace PaperChecks
open SynchronousBinary
open scoped ComplexOrder MatrixOrder

theorem hyperfinite_positive_contraction_approximation {ι : Type*} [Fintype ι]
    (x : ι → Hyperfinite.R.toStarSubalgebra) (hx : ∀ i, 0≤x i ∧ x i≤1) (ε : ℝ) (hε : 0<ε) :
    ∃ (n : ℕ) (a : ι → HyperfiniteConstruction.StageMatrix n),
      (∀ i, 0≤a i ∧ a i≤1) ∧ ∀ i,
        ‖Hyperfinite.trace.toPreGNS (Hyperfinite.stageMap n (a i)-x i)‖<ε := by
  obtain ⟨n,a,ha,he⟩ := Hyperfinite.finite_positive_contraction_approximation x hx ε hε
  exact ⟨n,a,ha,fun i => by simpa only [Hyperfinite.vectorMap_norm_preGNS] using he i⟩

theorem hyperfinite_projection_approximation {ι : Type*} [Fintype ι]
    (P : ι → Hyperfinite.R.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i)) (ε : ℝ) (hε : 0<ε) :
    ∃ (n : ℕ) (Q : ι → HyperfiniteConstruction.StageMatrix n),
      (∀ i, IsStarProjection (Q i)) ∧ ∀ i,
        ‖Hyperfinite.trace.toPreGNS (Hyperfinite.stageMap n (Q i)-P i)‖<ε := by
  obtain ⟨n,Q,hQ,he⟩ := Hyperfinite.finite_projection_approximation P hP ε hε
  exact ⟨n,Q,hQ,fun i => by simpa only [Hyperfinite.vectorMap_norm_preGNS] using he i⟩

theorem hyperfinite_ultrapower_projection_matrix_representatives {ι : Type*} [Fintype ι]
    (x : ι → Hyperfinite.Ultrapower) (hx : ∀ i, IsStarProjection (x i)) :
    ∃ (s : ℕ → ℕ)
      (P : ι → MatrixAnalysis.BoundedMatrixSequence (fun k => HyperfiniteConstruction.dims (s k)))
      (B : ι → TracialUltrapower.BoundedSequence ℕ Hyperfinite.R.toStarSubalgebra),
      (∀ i k, IsStarProjection ((P i).val k)) ∧
      (∀ i k, (B i).val k=Hyperfinite.stageMap (s k)
        ((HyperfiniteConstruction.coordinates (s k)).symm ((P i).val k))) ∧
      ∀ i, TracialUltrapower.quotientMk Hyperfinite.trace Hyperfinite.trace_cyclic
        (Filter.hyperfilter ℕ : Filter ℕ) (B i)=x i := by
  obtain ⟨s,P,hP,he⟩ := Hyperfinite.ultrapower_projection_matrix_representatives x hx
  exact ⟨s,P,fun i => Hyperfinite.stageSequenceMap s (P i),hP,fun _ _ => rfl,he⟩

theorem hyperfinite_ultrapower_moment_characterization {ι : Type*} [Fintype ι] (m : Moments ι) :
    m ∈ closure {m : Moments ι | FiniteTracialRealizable m} ↔
      ∃ Q : ι → Hyperfinite.Ultrapower, (∀ i, IsStarProjection (Q i)) ∧
        ∀ i j, Hyperfinite.ultrapowerTrace (Q i*Q j)=(m i j : ℂ) := by
  exact Hyperfinite.finite_tracial_closure_iff_ultrapower_realization m

end PaperChecks

namespace PaperChecks
open SynchronousBinary
open scoped ComplexOrder MatrixOrder

theorem normal_tracial_ultrapower {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hτ : τ 1=1)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.atTop) :
    ∃ (M : VonNeumannAlgebra (TracialUltrapower.TraceHilbert τ htr hτ U))
      (σ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (F : TracialUltrapower.TraceQuotient τ htr (U : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra),
      σ 1=1 ∧ (∀ a b, σ (a*b)=σ (b*a)) ∧
      (∀ a, σ (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnPositive M σ ∧
      ∀ x, σ (F x)=TracialUltrapower.ultratrace τ htr hτ U x := by
  exact TracialUltrapower.exists_normal_tracial_ultrapower τ htr hτ U hU

theorem hyperfinite_ultrapower_normal_factor :
    VonNeumannFactor.IsFactor Hyperfinite.ultrapowerAlgebra ∧
    VonNeumannProjection.Diffuse Hyperfinite.ultrapowerAlgebra ∧
    Hyperfinite.ultrapowerNormalTrace 1=1 ∧
    (∀ a b, Hyperfinite.ultrapowerNormalTrace (a*b)=Hyperfinite.ultrapowerNormalTrace (b*a)) ∧
    (∀ a, Hyperfinite.ultrapowerNormalTrace (star a*a)=0 → a=0) ∧
    VonNeumannProjection.NormalOnPositive Hyperfinite.ultrapowerAlgebra Hyperfinite.ultrapowerNormalTrace ∧
    ∀ x, Hyperfinite.ultrapowerNormalTrace (Hyperfinite.ultrapowerEquiv x)=Hyperfinite.ultrapowerTrace x := by
  exact ⟨Hyperfinite.ultrapowerAlgebra_isFactor,Hyperfinite.ultrapowerAlgebra_diffuse,
    Hyperfinite.ultrapowerNormalTrace_one,Hyperfinite.ultrapowerNormalTrace_cyclic,
    Hyperfinite.ultrapowerNormalTrace_faithful,Hyperfinite.ultrapowerNormalTrace_normal,
    Hyperfinite.ultrapowerEquiv_trace⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem hyperfinite_ultrapower_matrix_representatives {ι : Type*} [Fintype ι]
    (x : ι → Hyperfinite.ultrapowerAlgebra.toStarSubalgebra) (hx : ∀ i, 0≤x i ∧ x i≤1) :
    ∃ (s : ℕ → ℕ)
      (P : ι → MatrixAnalysis.BoundedMatrixSequence (fun k => HyperfiniteConstruction.dims (s k)))
      (B : ι → TracialUltrapower.BoundedSequence ℕ Hyperfinite.R.toStarSubalgebra),
      (∀ i k, 0≤(P i).val k ∧ (P i).val k≤1) ∧
      (∀ i, IsStarProjection (x i) → ∀ k, IsStarProjection ((P i).val k)) ∧
      (∀ i k, (B i).val k=Hyperfinite.stageMap (s k)
        ((HyperfiniteConstruction.coordinates (s k)).symm ((P i).val k))) ∧
      ∀ i, Hyperfinite.ultrapowerEquiv (TracialUltrapower.quotientMk Hyperfinite.trace
        Hyperfinite.trace_cyclic (Filter.hyperfilter ℕ : Filter ℕ) (B i))=x i := by
  obtain ⟨s,P,hP,hproj,he⟩ := Hyperfinite.normal_ultrapower_matrix_representatives x hx
  exact ⟨s,P,fun i => Hyperfinite.stageSequenceMap s (P i),hP,hproj,fun _ _ => rfl,he⟩


open IntervalWord HilbertMatrix MatrixSpectral ClockTrace VonNeumannProjection VonNeumannFactor Filter MatrixAnalysis
open scoped ComplexOrder CStarAlgebra Topology MatrixOrder Matrix.Norms.L2Operator

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem hyperfinite_corner_povm_sequence {I : Type*} [Fintype I]
    (E : Hyperfinite.ultrapowerAlgebra.toStarSubalgebra) (hE : IsStarProjection E) (hne : E≠0)
    (T : I → Hyperfinite.ultrapowerAlgebra.toStarSubalgebra) (hT : ∀ i, 0≤T i)
    (hs : ∑ i, T i=E) (hET : ∀ i, E*T i*E=T i) :
    ∃ (dims : ℕ → ℕ), (∀ n, 0<dims n) ∧
      ∃ P : (n : ℕ) → I → CMatrix (dims n), (∀ n i, 0≤P n i) ∧
        (∀ n, ∑ i, P n i=1) ∧
        ∀ i j, Tendsto (fun n => normalizedTrace (P n i*P n j)) atTop
          (𝓝 (Hyperfinite.ultrapowerNormalTrace (T i*T j)/Hyperfinite.ultrapowerNormalTrace E)) := by
  exact Hyperfinite.normal_ultrapower_corner_povm_sequence E hE hne T hT hs hET

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem hyperfinite_seven_eight_replacement {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N₀ : VonNeumannAlgebra H) (ρ : N₀.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hρtr : ∀ a b, ρ (a*b)=ρ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N₀.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1)
    (P : Fin 7 → Hyperfinite.ultrapowerAlgebra.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (hmatch : ∀ i j, Hyperfinite.ultrapowerNormalTrace (P i*P j)=1/(2*(word m S p R).length:ℂ)*
      representedTrace (amplificationEquiv N₀) ρ
        (cycleEight hm S p R N₀ g₀ 0 i.castSucc*cycleEight hm S p R N₀ g₀ 0 j.castSucc)) :
    ∃ (L : Hyperfinite.ultrapowerAlgebra.toStarSubalgebra) (_hL : IsStarProjection L),
      let V := (L:Hyperfinite.UltrapowerHilbert →L[ℂ] Hyperfinite.UltrapowerHilbert).range.topologicalClosure
      ∃ (N : VonNeumannAlgebra V) (σ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
        (Φ : Hyperfinite.ultrapowerAlgebra.toStarSubalgebra ≃⋆ₐ[ℂ]
          Matrix (Cycle S p R ⊕ Cycle S p R) (Cycle S p R ⊕ Cycle S p R) N.toStarSubalgebra)
        (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra),
        IsFactor N ∧ NormalOnPositive N σ ∧ σ 1=1 ∧
        (∀ a b, σ (a*b)=σ (b*a)) ∧ (∀ a, σ (star a*a)=0 → a=0) ∧
        (∀ a, (∑ i, σ (Φ a i i))=(2*(word m S p R).length:ℂ)*Hyperfinite.ultrapowerNormalTrace a) ∧
        let Ψ := amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) N
        let F := Φ.trans Ψ
        let U := representedTrace Ψ σ
        let G' := Ψ (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)
        let D := Ψ (ClockPartition.compression (cyclePartition hm S p R).label
          (cycleLevel S p R) (1 : Matrix (Fin m) (Fin m) N.toStarSubalgebra))
        (∀ i : Fin 6, F (P i.castSucc)=Ψ (scalarEmbedding (cycleClock S p R i))) ∧
        Ψ (scalarEmbedding (ClockScalar.q (cycleLevel S p R) (Equiv.refl _)))*F (P 6)=0 ∧
        U (F (P 6))=1 ∧ IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
        IsStarProjection G' ∧ G'≤D ∧ U G'=1 ∧ G'*F (P 6)=D*F (P 6) ∧
        (Real.sqrt (U (star (F (P 6)-G')*(F (P 6)-G'))).re)^2=2*(U ((1-D)*F (P 6))).re ∧
        (Real.sqrt (U (star (F (P 6)-G')*(F (P 6)-G'))).re)^2≤cycleReplacementError S p R ∧
        MatrixPOVMApproximable (fun i j => (σ (star (g i j)*g i j)).re) ∧
        ∀ (t : ℝ), 0<t → t<FiniteSpectral.expansionRadius (levels 256 (cycleLevel S p R)) →
        ∀ P₈ : Fin 8 → Hyperfinite.ultrapowerAlgebra.toStarSubalgebra, (∀ i, IsStarProjection (P₈ i)) →
        (∀ i : Fin 7, P₈ i.castSucc=P i) →
        (∀ i j, Hyperfinite.ultrapowerNormalTrace (P₈ i*P₈ j)=1/(2*(word m S p R).length:ℂ)*
          representedTrace (amplificationEquiv N₀) ρ
            (cycleEight hm S p R N₀ g₀ t i*cycleEight hm S p R N₀ g₀ t j)) →
        amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g₀)-
          amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)≤
          cycleComparisonError S p R+cycleRemainderConstant S p R*t := by
  exact IntervalWord.hyperfinite_seven_eight_replacement hm S p hS R N₀ ρ hρ hρtr g₀ hg₀ ht₀ P hP hmatch

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem cycle_comparison_uniform_parameters {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ R : ℕ,
      cycleComparisonError S p R=C*((word m S p R).length:ℝ)/(2:ℝ)^((3*(R:ℝ))/2) ∧
      0<FiniteSpectral.expansionRadius (ClockTrace.levels 256 (cycleLevel S p R)) ∧
      0≤cycleRemainderConstant S p R := by
  exact IntervalWord.cycle_comparison_uniform_parameters S p

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem hyperfinite_eight_competitor {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N₀ : VonNeumannAlgebra H) (ρ : N₀.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hρtr : ∀ a b, ρ (a*b)=ρ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N₀.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1)
    (t : ℝ) (ht : 0<t) (hsmall : t<FiniteSpectral.expansionRadius (levels 256 (cycleLevel S p R)))
    (P : Fin 8 → Hyperfinite.ultrapowerAlgebra.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (hmatch : ∀ i j, Hyperfinite.ultrapowerNormalTrace (P i*P j)=1/(2*(word m S p R).length:ℂ)*
      representedTrace (amplificationEquiv N₀) ρ
        (cycleEight hm S p R N₀ g₀ t i*cycleEight hm S p R N₀ g₀ t j)) :
    ∃ (L : Hyperfinite.ultrapowerAlgebra.toStarSubalgebra) (_hL : IsStarProjection L),
      let V := (L:Hyperfinite.UltrapowerHilbert →L[ℂ] Hyperfinite.UltrapowerHilbert).range.topologicalClosure
      ∃ (N : VonNeumannAlgebra V) (σ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
        (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra),
        IsFactor N ∧ NormalOnPositive N σ ∧ σ 1=1 ∧
        (∀ a b, σ (a*b)=σ (b*a)) ∧ (∀ a, σ (star a*a)=0 → a=0) ∧
        IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
        MatrixPOVMApproximable (fun i j => (σ (star (g i j)*g i j)).re) ∧
        amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g₀)-
          amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)≤
          cycleComparisonError S p R+cycleRemainderConstant S p R*t := by
  exact IntervalWord.hyperfinite_eight_competitor hm S p hS R N₀ ρ hρ hρtr g₀ hg₀ ht₀ t ht hsmall P hP hmatch

end PaperChecks
