{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralCanonicalReplacement where

-- Replacement for the actual compiler's supported vocabulary. The omitted
-- S fifth-domain family is excluded by a proved syntactic certificate, not
-- supplied recursively as a replacement assumption.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueBasis as B
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryCanonicalSupport as Support
import CombinatoryCanonicalStages as Canonical
import CombinatoryNativeAnnotations as Ann
import CombinatoryForwardHilbert as Forward
import NativeApplicativeHilbert as H
import NativeLiteralCatalogue as L
import NativeLiteralStages as Exact
import NativeLiteralReplacement as Rep
import NativeLiteralAtomicReplacement as Atomic
import NativeLiteralNonSDomains as NonS
import NativeLiteralSSecondDomain as Second
import NativeLiteralSCompletedDomains as Completed
import NativeLiteralSFourthExposures as Fourth
import NativeLiteralPrograms as P
import NativeCatalogueTelescope as Telescope
import NativeTyping as N
import BoundedReduction as R
private module T = A.Syntax A.CatalogueAtom

S-domain : (a b c : Nat) (j : Fin 6) (e : Fin (suc (St.index j)))
  → Support.Safe (A.stage (St.domain-prefix (B.S a b c) j e))
  → Rep.Program (St.domain-prefix (B.S a b c) j e)
S-domain a b c j = St.fin-cases (λ j → (e : Fin (suc (St.index j))) → Support.Safe (A.stage (St.domain-prefix (B.S a b c) j e)) → Rep.Program (St.domain-prefix (B.S a b c) j e)) j
  (λ e → St.fin-cases (λ e → Support.Safe (A.stage (St.domain-prefix (B.S a b c) fzero e)) → Rep.Program (St.domain-prefix (B.S a b c) fzero e)) e
  (λ _ → Rep.from-open (St.domain-prefix (B.S a b c) fzero fzero) (P.universe a) (_ , N.universe a) R.done) (λ ()))
  (λ j1 → St.fin-cases (λ j1 → (e : Fin (suc (St.index (fsuc j1)))) → Support.Safe (A.stage (St.domain-prefix (B.S a b c) (fsuc j1) e)) → Rep.Program (St.domain-prefix (B.S a b c) (fsuc j1) e)) j1
  (λ e → St.fin-cases (λ e → Support.Safe (A.stage (St.domain-prefix (B.S a b c) (fsuc fzero) e)) → Rep.Program (St.domain-prefix (B.S a b c) (fsuc fzero) e)) e
  (λ _ → Rep.from-open (St.domain-prefix (B.S a b c) (fsuc fzero) fzero) (P.atom (L.I5 a b)) (_ , L.scheme-typed N.empty (L.I5 a b)) R.done) (λ e1 → St.fin-cases (λ e1 → Support.Safe (A.stage (St.domain-prefix (B.S a b c) (fsuc fzero) (fsuc e1))) → Rep.Program (St.domain-prefix (B.S a b c) (fsuc fzero) (fsuc e1))) e1
  (λ _ → Rep.from-open (St.domain-prefix (B.S a b c) (fsuc fzero) (fsuc fzero)) (P.atom (L.I6 a b)) (_ , L.scheme-typed N.empty (L.I6 a b)) R.done) (λ ())))
  (λ j2 → St.fin-cases (λ j2 → (e : Fin (suc (St.index (fsuc (fsuc j2))))) → Support.Safe (A.stage (St.domain-prefix (B.S a b c) (fsuc (fsuc j2)) e)) → Rep.Program (St.domain-prefix (B.S a b c) (fsuc (fsuc j2)) e)) j2
  (λ e → St.fin-cases (λ e → Support.Safe (A.stage (St.domain-prefix (B.S a b c) (fsuc (fsuc fzero)) e)) → Rep.Program (St.domain-prefix (B.S a b c) (fsuc (fsuc fzero)) e)) e
  (λ _ → Second.Build.zero-program a b c) (λ e1 → St.fin-cases (λ e1 → Support.Safe (A.stage (St.domain-prefix (B.S a b c) (fsuc (fsuc fzero)) (fsuc e1))) → Rep.Program (St.domain-prefix (B.S a b c) (fsuc (fsuc fzero)) (fsuc e1))) e1
  (λ _ → Second.Build.one a b c) (λ e2 → St.fin-cases (λ e2 → Support.Safe (A.stage (St.domain-prefix (B.S a b c) (fsuc (fsuc fzero)) (fsuc (fsuc e2)))) → Rep.Program (St.domain-prefix (B.S a b c) (fsuc (fsuc fzero)) (fsuc (fsuc e2)))) e2
  (λ _ → Second.Build.full a b c) (λ ()))))
  (λ j3 → St.fin-cases (λ j3 → (e : Fin (suc (St.index (fsuc (fsuc (fsuc j3)))))) → Support.Safe (A.stage (St.domain-prefix (B.S a b c) (fsuc (fsuc (fsuc j3))) e)) → Rep.Program (St.domain-prefix (B.S a b c) (fsuc (fsuc (fsuc j3))) e)) j3
  (λ e _ → Completed.third a b c e)
  (λ j4 → St.fin-cases (λ j4 → (e : Fin (suc (St.index (fsuc (fsuc (fsuc (fsuc j4))))))) → Support.Safe (A.stage (St.domain-prefix (B.S a b c) (fsuc (fsuc (fsuc (fsuc j4)))) e)) → Rep.Program (St.domain-prefix (B.S a b c) (fsuc (fsuc (fsuc (fsuc j4)))) e)) j4
  (λ e _ → Fourth.Build.certificate a b c e)
  (λ j5 → St.fin-cases (λ j5 → (e : Fin (suc (St.index (fsuc (fsuc (fsuc (fsuc (fsuc j5)))))))) → Support.Safe (A.stage (St.domain-prefix (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc j5))))) e)) → Rep.Program (St.domain-prefix (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc j5))))) e)) j5
  (λ e ())
  (λ ()))))))

scheme : (s : St.Scheme) → Support.Safe (A.stage s) → Rep.Program s
scheme (St.full h e) _ = Rep.from-exact (Exact.full-certificate h e)
scheme (St.sort-tail h k e d) _ = Rep.from-exact (Exact.sort-certificate h k e d)
scheme (St.domain-prefix (B.K a b) j e) _ = NonS.K-certificate a b j e
scheme (St.domain-prefix (B.P a b) j e) _ = NonS.P-certificate a b j e
scheme (St.domain-prefix (B.S a b c) j e) p = S-domain a b c j e p
scheme (St.domain-prefix (B.I1 a) j e) _ = NonS.I1-certificate a j e
scheme (St.domain-prefix (B.I6 a b) j e) _ = NonS.I6-certificate a b j e
scheme (St.domain-prefix (B.I7 a b) j e) _ = NonS.I7-certificate a b j e
scheme (St.domain-prefix (B.P3 a b c) j e) _ = NonS.P3-certificate a b c j e

atom : (h : A.CatalogueAtom) → Support.Safe h → Atomic.AtomicProgram h
atom (A.base (A.K a b)) _ = Atomic.exact _ (L.Theory.atom (L.K1 a b)) refl
atom (A.base (A.P a b)) _ = Atomic.exact _ (L.Theory.atom (L.P1 a b)) refl
atom (A.base (A.S a b c)) _ = Atomic.exact _ (L.Theory.atom (L.S1 a b c zero)) refl
atom (A.classifier h) _ = Atomic.classifier h
atom (A.stage s) p = Atomic.stage s (scheme s p)
atom (A.I1 a) _ = Atomic.exact _ (L.Theory.atom (L.I1 a)) refl
atom (A.I6 a b) _ = Atomic.exact _ (L.Theory.atom (L.I6 a b)) refl
atom (A.I7 a b) _ = Atomic.exact _ (L.Theory.atom (L.I7 a b)) refl
atom (A.P3 a b c) _ = Atomic.exact _ (L.Theory.atom (L.P3 a b c)) refl

vocabulary : H.Vocabulary
vocabulary = record
  { Label = Σ A.CatalogueAtom Support.Safe
  ; subject = λ h → H.Vocabulary.subject Forward.catalogue (fst h)
  ; classifier = λ h → H.Vocabulary.classifier Forward.catalogue (fst h)
  ; atom-typed = λ h → H.Vocabulary.atom-typed Forward.catalogue (fst h)
  }
private module Source = H.Theory vocabulary

replacement : H.Replacement.Atomic vocabulary L.vocabulary
replacement = record
  { code = λ h → Atomic.AtomicProgram.code (atom (fst h) (snd h))
  ; typed = λ h → Atomic.AtomicProgram.typed (atom (fst h) (snd h))
  ; forward = λ h → Atomic.AtomicProgram.forward (atom (fst h) (snd h))
  }
private module Map = H.Replacement.Apply vocabulary L.vocabulary replacement

erase : (t : T.Code zero) → Support.All t → Source.Code
erase ._ (Support.universe i) = Source.universe i
erase ._ (Support.atom {h = h} p) = Source.atom (h , p)
erase ._ (Support.var ())
erase ._ (Support.application {f = f} {x = x} p q r s) = Source.apply (erase f r) (erase x s)

agrees : (t : T.Code zero) (p : Support.All t) → Source.expand (erase t p) ≡ Ann.expand t
agrees ._ (Support.universe i) = refl
agrees ._ (Support.atom {h = h} p) = refl
agrees ._ (Support.var ())
agrees ._ (Support.application {f = f} {x = x} p q r s) = cong₂ R.app (agrees f r) (agrees x s)

translate : (t : T.Code zero) → Support.All t → L.Theory.Code
translate t p = Map.translate (erase t p)

forward : (t : T.Code zero) (p : Support.All t) → R.Steps (L.Theory.expand (translate t p)) (Ann.expand t)
forward t p = subst (R.Steps _) (agrees t p) (Map.forward-code (erase t p))

typing : (t : T.Code zero) (p : Support.All t) {A : N.Term zero}
  → N.Typ N.empty (Ann.expand t) A → N.Typ N.empty (L.Theory.expand (translate t p)) A
typing t p {A} ht = Map.typing (erase t p) (subst (λ t → N.Typ N.empty t A) (sym (agrees t p)) ht)
