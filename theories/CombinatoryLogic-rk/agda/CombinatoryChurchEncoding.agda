{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryChurchEncoding where

-- A non-normalizing input encoder into the ACTUAL four-child annotated
-- combinatory grammar. The outer ground-type binder matches ChurchSTLC's
-- code/close convention; the existing intrinsic STLC syntax is reused.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import BinderFreeCore using (Ty; ι; _⇒_)
import SKSource as L
import CatalogueBasis as Basis
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as Bracket
import CombinatoryCanonicalAtoms as Atoms
import CombinatoryPrefixReannotation as Prefix
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

order : Ty → Nat
order ι = zero
order (D ⇒ E) = max (suc (order D)) (order E)

simple : Ty → Fin n → T.Code n
simple ι o = T.var o
simple (D ⇒ E) o = Prefix.annotated (Prefix.original (Basis.P (order D) (order E)))
  (Prefix.snoc (Prefix.snoc Prefix.empty (simple D o))
    (Bracket.constant zero (order D) (T.universe (order E)) (simple D o) (simple E o)))

family : Ty → Ty → Fin n → T.Code n
family D E o = Bracket.constant zero (order D)
  (T.universe (order E)) (simple D o) (simple E o)

ground-index : (Γ : L.Con) → Fin (suc (L.length Γ))
ground-index L.ε = fzero
ground-index (Γ L.▻ D) = fsuc (ground-index Γ)

slot : ∀ {Γ D} → L.Var Γ D → Fin (suc (L.length Γ))
slot L.vz = fzero
slot (L.vs i) = fsuc (slot i)

declarations : (Γ : L.Con) → Bracket.Context (suc (L.length Γ))
declarations L.ε = Atoms.extend Atoms.empty zero (T.universe zero)
declarations (Γ L.▻ D) = Atoms.extend (declarations Γ) (order D) (simple D (ground-index Γ))

encode : ∀ {Γ D} → L.Source Γ D → T.Code (suc (L.length Γ))
encode (L.var i) = T.var (slot i)
encode (L.ground i) = T.universe i
encode {Γ} (L.lam {A = D} b) = Bracket.compile-fixed
  (declarations Γ) (order D) (simple D (ground-index Γ)) (encode b)
encode {Γ} (L.app {A = D} {D = E} f x) = T.application (order D) (order E)
  (simple D (ground-index Γ)) (family D E (ground-index Γ)) (encode f) (encode x)

close : ∀ {D} → L.Source L.ε D → T.Code zero
close t = Bracket.compile-fixed Atoms.empty zero (T.universe zero) (encode t)

-- Church STLC has no ground literals. This proof-side restriction excludes
-- the optional constants of SKSource, without changing the encoder's data.
data Pure : ∀ {Γ D} → L.Source Γ D → Set where
  pure-var : ∀ {Γ D} (i : L.Var Γ D) → Pure (L.var i)
  pure-lam : ∀ {Γ D E} {b : L.Source (Γ L.▻ D) E} → Pure b → Pure (L.lam b)
  pure-app : ∀ {Γ D E} {f : L.Source Γ (D ⇒ E)} {x : L.Source Γ D}
    → Pure f → Pure x → Pure (L.app f x)
