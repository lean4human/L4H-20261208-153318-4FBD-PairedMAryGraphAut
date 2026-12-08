-- trureturing-ref: 6c7958c1a9364a81a5d84f1ec67bd3484a2915ea
import Target
import D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphAutomorphismFunctor

open scoped BigOperators
open D5.S3.QuadraticForms.EvolutionAlgebras
open PairedDigraphAutomorphismFunctor
open PairedDigraphRingPoints (Automorphisms automorphismMatrix automorphismMulEquiv)

universe v w w'

private theorem kmvGraphProduct {V : Type v} {R : Type w} [Fintype V] [DecidableEq V] [CommRing R]
    (E : V → V → Prop) [DecidableRel E] {m : ℕ} (x : Fin m → KMVPairedSpace V R) :
    PairedDigraphRingPoints.graphProduct E m x = KMVPairedProduct E x := by
  let d := fun i : V ⊕ V => ∏ k, x k i
  let block : KMVPairedSpace V R →ₗ[R] KMVPairedSpace V R :=
    { toFun := fun y =>
        Sum.elim (fun w => y (.inl w) + (∑ v, if E v w then y (.inl v) else 0) + y (.inr w))
          (fun w => y (.inl w))
      map_add' := by
        intro y z
        have h (w : V) :
            (∑ v, if E v w then (y + z) (.inl v) else 0) =
              (∑ v, if E v w then y (.inl v) else 0) +
              (∑ v, if E v w then z (.inl v) else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro v _
          split <;> simp [*]
        funext i
        cases i with
        | inl w =>
          simp only [Pi.add_apply] at h
          simp only [Sum.elim_inl, Pi.add_apply, h]
          ac_rfl
        | inr w => rfl
      map_smul' := by
        intro c y
        have h (w : V) :
            (∑ v, if E v w then (c • y) (.inl v) else 0) =
              c * (∑ v, if E v w then y (.inl v) else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v _
          split <;> simp [*]
        funext i
        cases i with
        | inl w =>
          simp only [Pi.smul_apply, smul_eq_mul] at h
          simp only [Sum.elim_inl, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, h, mul_add]
        | inr w => rfl }
  rw [PairedDigraphRingPoints.graphProduct, PairedDigraphRingPoints.diagonal_apply]
  simp only [PairedDigraphRingPoints.naturalBasis, Pi.basisFun_equivFun, LinearEquiv.refl_apply]
  change (∑ i, d i • block (Pi.basisFun R (V ⊕ V) i)) = block d
  simp only [← map_smul, ← map_sum]
  congr 1
  funext i
  simp [Pi.basisFun_apply, Pi.single_apply]

private theorem kmvAutEq {V : Type v} {R : Type w} [Fintype V] [DecidableEq V] [CommRing R]
    (E : V → V → Prop) [DecidableRel E] (m : ℕ) :
    PairedDigraphRingPoints.Aut (PairedDigraphRingPoints.graphProduct (K := R) E m) =
      KMVPairedAut E m := by
  ext f
  change (∀ x, f (PairedDigraphRingPoints.graphProduct E m x) =
      PairedDigraphRingPoints.graphProduct E m (f ∘ x)) ↔
    (∀ x, f (KMVPairedProduct E x) = KMVPairedProduct E (f ∘ x))
  simp only [kmvGraphProduct]

private noncomputable def kmvAutEquiv {V : Type v} {R : Type w} [Fintype V] [DecidableEq V] [CommRing R]
    (E : V → V → Prop) [DecidableRel E] (m : ℕ) :
    Automorphisms E R m ≃* KMVPairedAut (R := R) E m :=
  MulEquiv.subgroupCongr (kmvAutEq E m)

private theorem kmvMatrixInjective {V : Type v} {R : Type w}
    [Fintype V] [DecidableEq V] [CommRing R]
    (E : V → V → Prop) [DecidableRel E] (m : ℕ) :
    Function.Injective (KMVPairedMatrix (R := R) (E := E) (m := m)) := by
  intro f g h
  apply (kmvAutEquiv E m).symm.injective
  exact PairedDigraphRingPoints.automorphismMatrix_injective E h

private noncomputable def kmvBaseChange {V : Type v} [Fintype V] [DecidableEq V] [Nonempty V]
    (E : V → V → Prop) [DecidableRel E] {m : ℕ} (hm : 2 ≤ m)
    (hE : ∀ v, ¬ E v v) (hc : ∀ v w, Relation.ReflTransGen E v w)
    {R : Type w} {S : Type w'} [CommRing R] [CommRing S] (g : R →+* S) :
    KMVPairedAut (R := R) E m →* KMVPairedAut (R := S) E m :=
  (kmvAutEquiv E m).toMonoidHom.comp
    ((baseChange E hm hE hc g).comp (kmvAutEquiv E m).symm.toMonoidHom)

private theorem kmvBaseChangeMatrix {V : Type v} [Fintype V] [DecidableEq V] [Nonempty V]
    (E : V → V → Prop) [DecidableRel E] {m : ℕ} (hm : 2 ≤ m)
    (hE : ∀ v, ¬ E v v) (hc : ∀ v w, Relation.ReflTransGen E v w)
    {R : Type w} {S : Type w'} [CommRing R] [CommRing S] (g : R →+* S)
    (f : KMVPairedAut (R := R) E m) :
    KMVPairedMatrix (kmvBaseChange E hm hE hc g f) = (KMVPairedMatrix f).map g :=
  baseChange_matrix E hm hE hc g ((kmvAutEquiv E m).symm f)

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ _ _ E _ hE hc m hm K _
  refine ⟨{
    parameterGroup := fun R _ _ => PairedDigraphRingPoints.parameterGroup (K := R) E hm hE hc
    classify := fun R _ _ => by
      letI := PairedDigraphRingPoints.parameterGroup (K := R) E hm hE hc
      exact (automorphismMulEquiv E hm hE hc).trans (kmvAutEquiv E m)
    matrix_classify := ?_
    mul_parameters := ?_
    baseChange := fun g => kmvBaseChange E hm hE hc g.toRingHom
    matrix_baseChange := fun g f => kmvBaseChangeMatrix E hm hE hc g.toRingHom f
    baseChange_id := ?_
    baseChange_comp := ?_
    natural := ?_
    coordinatePoint := fun R _ _ =>
      (coordinatePointEquiv E hm hE hc).trans (kmvAutEquiv (R := R) E m).toEquiv
    coordinate_natural := ?_ }⟩
  · intro R _ _ p i j
    exact congrFun (congrFun (PairedDigraphRingPoints.actionAut_matrix E hm hE p) i) j
  · intro R _ _ p q
    have h := PairedDigraphRingPoints.parameter_mul E hm hE hc p q
    exact ⟨congrArg (fun t : PairedDigraphRingPoints.Parameters E R m => (t.1.val : R)) h,
      fun υ => congrArg (fun t : PairedDigraphRingPoints.Parameters E R m => t.2.val υ) h⟩
  · intro R _ _ f
    apply kmvMatrixInjective E m
    rw [kmvBaseChangeMatrix]
    rfl
  · intro R S T _ _ _ _ _ _ g h f
    apply kmvMatrixInjective E m
    rw [kmvBaseChangeMatrix, kmvBaseChangeMatrix, kmvBaseChangeMatrix]
    rfl
  · intro R S _ _ _ _ g p
    change (((mapParametersHom E hm hE hc g.toRingHom p).1.val : S) =
      g (p.1.val : R)) ∧
      (∀ σ, (mapParametersHom E hm hE hc g.toRingHom p).2.val σ = g (p.2.val σ))
    have h := mapParametersHom_apply E hm hE hc g.toRingHom
      (show PairedDigraphRingPoints.Parameters E R m from p)
    exact ⟨congrArg (fun t : PairedDigraphRingPoints.Parameters E S m => (t.1.val : S)) h,
      fun σ => congrArg (fun t : PairedDigraphRingPoints.Parameters E S m => t.2.val σ) h⟩
  · intro R S _ _ _ _ g p
    change kmvAutEquiv E m (coordinatePointEquiv E hm hE hc (g.comp p)) =
      kmvAutEquiv E m (baseChange E hm hE hc g.toRingHom
        ((kmvAutEquiv E m).symm (kmvAutEquiv E m (coordinatePointEquiv E hm hE hc p))))
    rw [MulEquiv.symm_apply_apply]
    exact congrArg (kmvAutEquiv E m) (coordinatePointEquiv_natural E hm hE hc g
      (show CoordinateRing E K m →ₐ[K] R from p))
