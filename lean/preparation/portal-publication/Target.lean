import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.TensorProduct.Pi

open scoped BigOperators Polynomial TensorProduct

universe v u w

abbrev KMVPairedSpace (V : Type v) (R : Type w) := (V ⊕ V) → R

def KMVPairedProduct {V : Type v} {R : Type w} [Fintype V] [DecidableEq V] [CommRing R]
    (E : V → V → Prop) [DecidableRel E] {m : ℕ}
    (x : Fin m → KMVPairedSpace V R) : KMVPairedSpace V R :=
  let diagonal := fun i : V ⊕ V => ∏ k, x k i
  Sum.elim
    (fun w => diagonal (.inl w) + (∑ v, if E v w then diagonal (.inl v) else 0) +
      diagonal (.inr w))
    (fun w => diagonal (.inl w))

def KMVPairedAut {V : Type v} {R : Type w} [Fintype V] [DecidableEq V] [CommRing R]
    (E : V → V → Prop) [DecidableRel E] (m : ℕ) :
    Subgroup (KMVPairedSpace V R ≃ₗ[R] KMVPairedSpace V R) where
  carrier := { f | ∀ x, f (KMVPairedProduct E (m := m) x) = KMVPairedProduct E (f ∘ x) }
  one_mem' := by
    intro x
    rfl
  mul_mem' := by
    intro f g hf hg x
    change f (g (KMVPairedProduct E (m := m) x)) = KMVPairedProduct E (f ∘ (g ∘ x))
    rw [hg x, hf (g ∘ x)]
  inv_mem' := by
    intro f hf x
    apply f.injective
    change f (f.symm (KMVPairedProduct E (m := m) x)) = f (KMVPairedProduct E (f.symm ∘ x))
    rw [hf (f.symm ∘ x)]
    simp [Function.comp_def]

abbrev KMVPairedMatrix {V : Type v} {R : Type w} [Fintype V] [DecidableEq V] [CommRing R]
    {E : V → V → Prop} [DecidableRel E] {m : ℕ}
    (f : KMVPairedAut (R := R) E m) : Matrix (V ⊕ V) (V ⊕ V) R :=
  LinearMap.toMatrix' f.val.toLinearMap

def KMVGraphAut {V : Type v} (E : V → V → Prop) : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∀ x y, E (σ x) (σ y) ↔ E x y}
  one_mem' := by intro x y; rfl
  mul_mem' := by
    intro σ τ hσ hτ x y
    exact (hσ (τ x) (τ y)).trans (hτ x y)
  inv_mem' := by
    intro σ hσ x y
    change E (σ.symm x) (σ.symm y) ↔ E x y
    simpa only [Equiv.apply_symm_apply] using (hσ (σ.symm x) (σ.symm y)).symm

noncomputable instance {V : Type v} [Fintype V] (E : V → V → Prop) :
    Fintype (KMVGraphAut E) := Fintype.ofFinite _

abbrev KMVPairedParameters {V : Type v} [Fintype V] (E : V → V → Prop)
    (R : Type w) [CommRing R] (m : ℕ) :=
  rootsOfUnity (m - 1) R × {q : KMVGraphAut E → R // CompleteOrthogonalIdempotents q}

abbrev KMVPairedCoordinateRing {V : Type v} (E : V → V → Prop) (K : Type u)
    [CommRing K] (m : ℕ) :=
  AdjoinRoot (Polynomial.X ^ (m - 1) - 1 : K[X]) ⊗[K] (KMVGraphAut E → K)

structure KMVPairedClassification {V : Type v} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) [DecidableRel E] (m : ℕ) (K : Type u) [Field K] where
  parameterGroup (R : Type w) [CommRing R] [Algebra K R] : Group (KMVPairedParameters E R m)
  classify (R : Type w) [CommRing R] [Algebra K R] :
    letI := parameterGroup R
    KMVPairedParameters E R m ≃* KMVPairedAut (R := R) E m
  matrix_classify (R : Type w) [CommRing R] [Algebra K R]
      (p : KMVPairedParameters E R m) (i j : V ⊕ V) :
    KMVPairedMatrix (classify R p) i j =
      (p.1.val : R) * ∑ σ : KMVGraphAut E,
        if j = (Equiv.sumCongr σ.val σ.val).symm i then p.2.val σ else 0
  mul_parameters (R : Type w) [CommRing R] [Algebra K R] (p q : KMVPairedParameters E R m) :
    letI := parameterGroup R
    (((p * q).1.val : R) = (p.1.val : R) * (q.1.val : R)) ∧
      ∀ υ, (p * q).2.val υ = ∑ σ : KMVGraphAut E, p.2.val σ * q.2.val (σ⁻¹ * υ)
  baseChange {R S : Type w} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
      (g : R →ₐ[K] S) : KMVPairedAut (R := R) E m →* KMVPairedAut (R := S) E m
  matrix_baseChange {R S : Type w} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
      (g : R →ₐ[K] S) (f : KMVPairedAut (R := R) E m) :
    KMVPairedMatrix (baseChange g f) = (KMVPairedMatrix f).map g
  baseChange_id {R : Type w} [CommRing R] [Algebra K R]
      (f : KMVPairedAut (R := R) E m) :
    baseChange (AlgHom.id K R) f = f
  baseChange_comp {R S T : Type w} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
      [CommRing T] [Algebra K T] (g : R →ₐ[K] S) (h : S →ₐ[K] T)
      (f : KMVPairedAut (R := R) E m) :
    baseChange (h.comp g) f = baseChange h (baseChange g f)
  natural {R S : Type w} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
      (g : R →ₐ[K] S) (p : KMVPairedParameters E R m) :
    let q := (classify S).symm (baseChange g (classify R p))
    (q.1.val : S) = g (p.1.val : R) ∧ ∀ σ, q.2.val σ = g (p.2.val σ)
  coordinatePoint (R : Type w) [CommRing R] [Algebra K R] :
    (KMVPairedCoordinateRing E K m →ₐ[K] R) ≃ KMVPairedAut (R := R) E m
  coordinate_natural {R S : Type w} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
      (g : R →ₐ[K] S) (p : KMVPairedCoordinateRing E K m →ₐ[K] R) :
    coordinatePoint S (g.comp p) = baseChange g (coordinatePoint R p)

/-- The ring-valued automorphism classification for the paired construction. -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type v) [Fintype V] [DecidableEq V] [Nonempty V]
    (E : V → V → Prop) [DecidableRel E],
    (∀ v, ¬ E v v) → (∀ v w, Relation.ReflTransGen E v w) →
    ∀ (m : ℕ), 2 ≤ m → ∀ (K : Type u) [Field K], Nonempty (KMVPairedClassification.{v, u, w} E m K)
