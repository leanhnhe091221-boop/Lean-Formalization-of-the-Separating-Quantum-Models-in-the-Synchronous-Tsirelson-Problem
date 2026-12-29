import SynchronousBinary.Tsirelson.ResponseDaggerPhysical

/-! The response of an actual analytic projection section, expressed in
physical tangent coordinates at the moving anchor of (12.1). -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open MatrixAnalysis Matrix Band Filter Topology Full
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n d : ℕ}

/-- The joint-conjugation invariant data at a critical projection tuple. -/
def physicalDagger (c : Edges) (r : Fin 4 → Mat d) (z : ℝ) (v : Family d) : Data d :=
  let G := fun i => (∑ j, r j) - z • 1 + ∑ j, c i j • r j
  fullResponse c (complexify ∘ r) (complexify ∘ G)
    (fun j => complexify (vecMulVec (v j) (v j)))

variable {L M : Fin 4 → V (2*n+1) → Mat (2*n+1)}

/-- The matrix in (12.2) is L H† Lᵀ, with the full physical Hessian and
ordinary trace pairing. No simplicity assumption is needed once a basis
diagonalizing the sum is given. -/
theorem Section.response_dagger (h : Section n L) :
    ∀ᶠ p in 𝓝 ((0:Edges),(0:V (2*n+1))),
      (∀ i j, p.1 i j = p.1 j i) → p.2 + grad (score p.1 L) p.2 = 0 →
      ∀ (z : ℝ) (v : Family (2*n+1)) (hv : OrthoRows v) (e : Fin (2*n+1) → ℝ),
      (∀ i, Eig (SmoothTrace.anchor z p.2) (e i) (v i)) →
      response (1 + hess (score p.1 L) p.2) (eigVec v hv) =
        physicalDagger p.1 (projection L p.2) z v := by
  have ht := continuous_snd.tendsto ((0:Edges),(0:V (2*n+1)))
  filter_upwards [ht.eventually h.trial_anchor,ht.eventually h.velocity_spec,invertible_near h]
    with p ha hw hu
  intro hc hx z v hv e he
  let H := 1 + hess (score p.1 L) p.2
  have hn := ha p.1 hc hx H rfl hu z v hv e he (fun _ => 0)
  have hs := hw H (eigVec v hv)
  have heq := response_of_test hc hn hs.2.2.1 H hs.2.2.2.2
  have hp : Lift.probe (eigVec v hv) = fun j => vecMulVec (v j) (v j) := by
    funext j
    rw [Lift.probe,eigVec_val,sub_add_cancel]
  rw [hp] at heq
  simpa only [physicalDagger,zero_smul,add_zero] using! heq


/-- At a fixed critical tuple the transversal and its derivatives can
be changed without changing the response. -/
theorem Section.response_independent (h : Section n L) (h' : Section n M) :
    ∀ᶠ p in 𝓝 ((0:Edges),(0:V (2*n+1))),
      (∀ i j, p.1 i j = p.1 j i) → p.2 + grad (score p.1 L) p.2 = 0 →
      p.2 + grad (score p.1 M) p.2 = 0 → projection L p.2 = projection M p.2 →
      ∀ (z : ℝ) (v : Family (2*n+1)) (hv : OrthoRows v) (e : Fin (2*n+1) → ℝ),
      (∀ i, Eig (SmoothTrace.anchor z p.2) (e i) (v i)) →
      response (1 + hess (score p.1 L) p.2) (eigVec v hv) =
        response (1 + hess (score p.1 M) p.2) (eigVec v hv) := by
  filter_upwards [h.response_dagger,h'.response_dagger] with p hp hp'
  intro hc hx hx' hr z v hv e he
  rw [hp hc hx z v hv e he,hp' hc hx' z v hv e he,hr]

/-- In particular, the limiting correction (13.1) on the commutant of
the multiplier is independent of the initial section. -/
theorem Section.variation_independent (h : Section n L) (h' : Section n M)
    (c : Edges) (x : V (2*n+1)) (hk : KPhys n c * x.val = x.val * KPhys n c) :
    dual _ (hess (score c L) 0 x) x = dual _ (hess (score c M) 0 x) x := by
  rw [h.hess_score c x hk,h'.hess_score c x hk]

end SynchronousBinary.Tsirelson.Response.Phys
