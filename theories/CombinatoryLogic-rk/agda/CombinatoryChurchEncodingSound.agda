{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryChurchEncodingSound where

-- Forward beta only. No typing of a compiled expansion is inferred from
-- the type of its reduct; that separate annotation/coherence bridge remains.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import BinderFreeCore using (Ty; ι; _⇒_)
import SKSource as L
import SKSourceEquality as View
import CombinatoryChurchEncoding as C
import CombinatoryChurchSurface as Surface
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as Bracket
import CombinatoryAnnotatedBracketProofs as BracketProof
import CombinatoryCanonicalAtoms as Atoms
import CombinatoryPrefixReannotation as Prefix
import CombinatoryPrefixReannotationErasure as PrefixProof
import CombinatoryRawBracket as Erase
import CatalogueBasis as Basis
import DependentBracketImages as Image
import DependentCombinatoryMachine as Machine
import DependentStrongEquality as Equality
import DependentCombinatoryReadback as Readback
import BoundedReduction as R
import NativeTyping as N
open import NativeConfluence using (steps-beta)
private module T = A.Syntax A.CatalogueAtom
open Image using (_·_)
private variable n m : Nat

expand : T.Code n → N.Term n
expand t = Image.expand (Erase.erase t)

code : Ty → Fin n → N.Term n
code ι o = R.var o
code (D ⇒ E) o = R.pi (code D o) (code E (fsuc o))

code-rename : (ρ : Fin n → Fin m) (D : Ty) (o : Fin n)
  → R.rename ρ (code D o) ≡ code D (ρ o)
code-rename ρ ι o = refl
code-rename ρ (D ⇒ E) o = cong₂ R.pi (code-rename ρ D o)
  (code-rename (R.liftRenaming ρ) E (fsuc o))

constant-product : (a b : Nat) (D E : T.Code n)
  → R.Steps (expand (Prefix.annotated (Prefix.original (Basis.P a b))
      (Prefix.snoc (Prefix.snoc Prefix.empty D)
        (Bracket.constant zero a (T.universe b) D E))))
    (R.pi (expand D) (R.shift (expand E)))
constant-product a b D E = subst (λ t → R.Steps t (R.pi (expand D) (R.shift (expand E))))
  (sym (cong Image.expand erased))
  (subst (R.Steps _) (cong (R.pi (expand D)) (Image.expand-rename fsuc (Erase.erase E)))
    (Equality.product-image-sound {A = Erase.erase D} a b
      (Image.constant zero a (Image.atom (Machine.universe b)) (Erase.erase E))))
  where
  erased : Erase.erase (Prefix.annotated (Prefix.original (Basis.P a b))
    (Prefix.snoc (Prefix.snoc Prefix.empty D) (Bracket.constant zero a (T.universe b) D E)))
    ≡ Image.atom (Machine.p a b) · Erase.erase D
      · (Image.atom (Machine.k zero a) · Image.atom (Machine.universe b)
        · Erase.erase D · Erase.erase E)
  erased = PrefixProof.annotated-erase (Prefix.original (Basis.P a b))
      (Prefix.snoc (Prefix.snoc Prefix.empty D) (Bracket.constant zero a (T.universe b) D E))
      (zero , refl)
    ∙ cong (λ f → Image.atom (Machine.p a b) · Erase.erase D · f)
      (BracketProof.constant-erase zero a (T.universe b) D E)

simple-steps : (D : Ty) (o : Fin n) → R.Steps (expand (C.simple D o)) (code D o)
simple-steps ι o = R.done
simple-steps (D ⇒ E) o = R.steps-trans
  (constant-product (C.order D) (C.order E) (C.simple D o) (C.simple E o))
  (R.steps-pi (simple-steps D o)
    (subst (R.Steps _) (code-rename fsuc E o)
      (Readback.rename-steps fsuc (simple-steps E o))))

erase : ∀ {Γ D} → L.Source Γ D → N.Term (suc (L.length Γ))
erase (L.var i) = R.var (C.slot i)
erase (L.ground i) = R.U i
erase {Γ} (L.lam {A = D} b) = R.lam (code D (C.ground-index Γ)) (erase b)
erase (L.app f x) = R.app (erase f) (erase x)

close : ∀ {D} → L.Source L.ε D → N.Term zero
close t = R.lam (R.U zero) (erase t)

compile-steps : (Γ : Bracket.Context n) (a : Nat) (D : T.Code n) (t : T.Code (suc n))
  → R.Steps (expand (Bracket.compile-fixed Γ a D t)) (R.lam (expand D) (expand t))
compile-steps Γ a D t = Image.image-sound
  (BracketProof.compiles-to-image A.classifier-program Γ a D t)

encode-steps : ∀ {Γ D} (t : L.Source Γ D) → R.Steps (expand (C.encode t)) (erase t)
encode-steps (L.var i) = R.done
encode-steps (L.ground i) = R.done
encode-steps {Γ} (L.lam {A = D} b) = R.steps-trans
  (compile-steps (C.declarations Γ) (C.order D) (C.simple D (C.ground-index Γ)) (C.encode b))
  (R.steps-lam (simple-steps D (C.ground-index Γ)) (encode-steps b))
encode-steps (L.app f x) = R.steps-app (encode-steps f) (encode-steps x)

close-steps : ∀ {D} (t : L.Source L.ε D) → R.Steps (expand (C.close t)) (close t)
close-steps t = R.steps-trans (compile-steps Atoms.empty zero (T.universe zero) (C.encode t))
  (R.steps-lam R.done (encode-steps t))

preserve : ∀ {D} (t u : L.Source L.ε D) → N.Beta (close t) (close u)
  → N.Beta (expand (C.close t)) (expand (C.close u))
preserve t u e = N.beta-trans (steps-beta (close-steps t))
  (N.beta-trans e (N.beta-sym (steps-beta (close-steps u))))

reflect : ∀ {D} (t u : L.Source L.ε D)
  → N.Beta (expand (C.close t)) (expand (C.close u)) → N.Beta (close t) (close u)
reflect t u e = N.beta-trans (N.beta-sym (steps-beta (close-steps t)))
  (N.beta-trans e (steps-beta (close-steps u)))

surface-steps : ∀ {D} (t : L.Source L.ε D)
  → R.Steps (expand (Surface.close (View.forget t))) (close t)
surface-steps t = subst (λ s → R.Steps s (close t))
  (sym (cong expand (Surface.close-agrees t))) (close-steps t)

surface-preserve : ∀ {D} (t u : L.Source L.ε D) → N.Beta (close t) (close u)
  → N.Beta (expand (Surface.close (View.forget t))) (expand (Surface.close (View.forget u)))
surface-preserve t u e = N.beta-trans (steps-beta (surface-steps t))
  (N.beta-trans e (N.beta-sym (steps-beta (surface-steps u))))

surface-reflect : ∀ {D} (t u : L.Source L.ε D)
  → N.Beta (expand (Surface.close (View.forget t))) (expand (Surface.close (View.forget u)))
  → N.Beta (close t) (close u)
surface-reflect t u e = N.beta-trans (N.beta-sym (steps-beta (surface-steps t)))
  (N.beta-trans e (steps-beta (surface-steps u)))
