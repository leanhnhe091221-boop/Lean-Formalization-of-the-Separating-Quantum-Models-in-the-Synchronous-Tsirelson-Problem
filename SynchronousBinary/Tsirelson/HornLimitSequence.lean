import SynchronousBinary.Tsirelson.HornGridMesh

/-! Diagonalization of the grid approximation in a single tracial matrix
quotient. The sum becomes an identity there, and no bound on the order
of the matched moments is retained. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open MatrixAnalysis Filter VonNeumannOrder
open scoped ComplexOrder CStarAlgebra MatrixOrder Matrix.Norms.L2Operator Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma finite_simplex (h : GridApprox) (N : VonNeumannAlgebra H)
    (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (h1 : τ 1 = 1)
    (ht : ∀ x y, τ (x*y) = τ (y*x))
    (X : Fin 3 → N.toStarSubalgebra) (hx : ∀ i, 0 ≤ X i) (hs : ∑ i, X i = 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ (d : ℕ) (_ : 0 < d) (Y : Fin 3 → CMatrix d) (A : Fin 3 → N.toStarSubalgebra),
      (∀ j, IsSelfAdjoint (Y j)) ∧ (∀ j, matrixOpNorm (Y j) ≤ 1) ∧
      hsNorm ((∑ j, Y j) - 1) ≤ η ∧
      (∀ j, ‖A j - X j‖ ≤ η) ∧
      ∀ j (k : ℕ), |(normalizedTrace ((Y j)^k)).re - (τ ((A j)^k)).re| ≤ η := by
  have hm : ∀ᶠ D : ℕ in atTop, 1 / (D:ℝ) ≤ η :=
    ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun D : ℕ => 1/(D:ℝ)) atTop (𝓝 0)).eventually (gt_mem_nhds hη)).mono
      fun _ ht' => ht'.le
  obtain ⟨D,hD,hsmall,ha⟩ := ((eventually_gt_atTop 0).and (hm.and (h η hη))).exists
  have hx' (i : Fin 3) : X i ≤ 1 := by
    rw [←hs]
    exact Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
  choose E hE using fun i => grid_mesh N hD (X i) (hx i) (hx' i)
  have hsum : ‖(∑ j, (E j).grid) - 1‖ ≤ 3 / (D:ℝ) := by
    rw [←hs,←Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hE i)).trans ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat]
    rw [←mul_div_assoc,mul_one]
  obtain ⟨d,hd,Y,hy,hb,hs',hp⟩ := ha N τ h1 ht E hsum
  exact ⟨d,hd,Y,fun i => (E i).grid,hy,hb,hs',fun i => (hE i).trans hsmall,
    fun i k => (hp i k).trans hsmall⟩

lemma quotient_total (d : ℕ → ℕ) (B : Fin 3 → BoundedMatrixSequence d)
    (h : Tendsto (fun m => hsNorm ((∑ j, (B j).val m) - 1)) atTop (𝓝 0)) :
    ∑ j, quot d (B j) = 1 := by
  have he : ∀ m, ((∑ j, B j) - 1).val m = (∑ j, (B j).val m) - 1 := by
    intro m
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    rfl
  rw [←map_sum,←sub_eq_zero]
  have hu : quot d ((∑ j, B j)-1) = 0 := by
    apply (matrixQuotientMk_eq_zero_iff d _ _).mpr
    simp only [he]
    exact h.mono_left Nat.hyperfilter_le_atTop
  rwa [map_sub,map_one] at hu

/-- Exact realization of a positive three-term resolution of the identity.
The target equations concern the full moment sequences, including the
zeroth moments. -/
theorem simplex_of_grid (h : GridApprox) (N : VonNeumannAlgebra H)
    (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (h1 : τ 1 = 1)
    (ht : ∀ x y, τ (x*y) = τ (y*x))
    (X : Fin 3 → N.toStarSubalgebra) (hx : ∀ i, 0 ≤ X i) (hs : ∑ i, X i = 1) :
    ∃ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (Y : Fin 3 → MQ d),
      (∀ i, IsSelfAdjoint (Y i)) ∧ ∑ i, Y i = 1 ∧
      ∀ i (k : ℕ), (utrace d hd ((Y i)^k)).re = (τ ((X i)^k)).re := by
  let η (m : ℕ) := 1 / ((m:ℝ)+1)
  have hη : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose d hd Y A hy hb hs' ha hm using fun m =>
    finite_simplex h N τ h1 ht X hx hs (η := η m) (by unfold η; positivity)
  let B (i : Fin 3) : BoundedMatrixSequence d :=
    ⟨fun m => Y m i,1,by norm_num,fun m => hb m i⟩
  refine ⟨d,hd,fun i => quot d (B i),?_,quotient_total d B ?_,?_⟩
  · intro i
    have hsa : IsSelfAdjoint (B i) := Subtype.ext (funext fun m => (hy m i).star_eq)
    exact hsa.map (matrixQuotientStarAlgHom d (hyperfilter ℕ : Filter ℕ))
  · exact squeeze_zero (fun _ => hsNorm_nonneg _) hs' hη
  · intro i k
    have hlim : Tendsto (fun m => A m i) atTop (𝓝 (X i)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simp only [dist_eq_norm]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun m => ha m i) hη
    have htrace : Tendsto (fun m => (τ ((A m i)^k)).re) atTop (𝓝 (τ ((X i)^k)).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp
        ((map_continuous τ).continuousAt.tendsto.comp (hlim.pow k))
    apply tendsto_nhds_unique (powers_tendsto d hd (B i) k)
    apply Tendsto.mono_left _ Nat.hyperfilter_le_atTop
    apply htrace.congr_dist
    exact squeeze_zero (fun _ => dist_nonneg) (fun m => by
      rw [Real.dist_eq,abs_sub_comm]
      exact hm m i k) hη

end SynchronousBinary.Tsirelson.Weighted.Horn
