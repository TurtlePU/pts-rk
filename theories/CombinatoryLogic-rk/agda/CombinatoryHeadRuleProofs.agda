{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryHeadRuleProofs where

-- Actual certificates for every fixed catalogue head, at all numeric labels.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import CatalogueBasis as B
import CombinatoryAnnotatedCode as A
import CombinatoryLiteralReadback as L
import CombinatoryLiteralHeads as H
import CombinatoryDataTree as D
import CombinatoryEqualityRules as Equality
import CombinatoryHeadRules as Rules
import ChurchRuleSyntax as R
import ChurchRuleExtension as E
open import CombinatoryImageRules using (Tuple; []; _∷_; lookup; one; two)
open import CombinatoryReadbackRules using (three)
private variable n k r : Nat

telescope : {rs : St.Ranks k} → H.Telescope n rs r → D.Tree
telescope (H.end T) = D.tag 0 (D.field1 (L.shape T))
telescope (H.bind A ts) = D.tag 1 (D.field2 (L.shape A) (telescope ts))

maximum : (a b : Nat) → R.Derivation Rules.rules (Rules.maximum-judgment (D.number a) (D.number b) (D.number (max a b)))
maximum zero b = R.apply (E.right 38 fzero) (lookup (D.number b ∷ [])) (λ ())
maximum (suc a) zero = R.apply (E.right 38 (fsuc fzero)) (lookup (D.number a ∷ [])) (λ ())
maximum (suc a) (suc b) = R.apply (E.right 38 (fsuc (fsuc fzero))) (lookup (D.number a ∷ D.number b ∷ D.number (max a b) ∷ [])) (one (maximum a b))

fixed : (h : B.Atom) → R.Derivation Rules.rules (Rules.fixed-judgment (D.basis h) (telescope (H.fixed {n} h)))
fixed (B.K a b) = R.apply (E.right 38 (fsuc (fsuc (fsuc fzero)))) (lookup (D.number a ∷ D.number b ∷ [])) (λ ())
fixed (B.S a b c) = R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (lookup (D.number a ∷ D.number b ∷ D.number c ∷ [])) (λ ())
fixed (B.I1 a) = R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (lookup (D.number a ∷ [])) (λ ())
fixed (B.I6 a b) = R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (lookup (D.number a ∷ D.number b ∷ [])) (λ ())
fixed (B.I7 a b) = R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (lookup (D.number a ∷ D.number b ∷ [])) (λ ())
fixed (B.P3 a b c) = R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (lookup (D.number a ∷ D.number b ∷ D.number c ∷ [])) (λ ())
fixed (B.P a b) = R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc fzero))))) (lookup (D.number a ∷ D.number b ∷ D.number (max (suc a) b) ∷ [])) (one (maximum (suc a) b))

term : {rs : St.Ranks k} (ts : H.Telescope n rs r) → R.Derivation Rules.rules
  (Rules.term-judgment (telescope ts) (L.shape (H.term ts)))
term (H.end T) = R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (lookup (L.shape T ∷ [])) (λ ())
term (H.bind A ts) = R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (lookup (L.shape A ∷ telescope ts ∷ L.shape (H.term ts) ∷ [])) (one (term ts))

cut : {rs : St.Ranks k} (ts : H.Telescope n rs r) (j : Fin (suc k)) (d : Nat)
  → R.Derivation Rules.rules (Rules.cut-judgment (telescope ts) (D.number (St.index j)) (D.number d) (telescope (H.cut ts j d)))
cut whole@(H.end T) j d = St.fin-cases
  (λ j → R.Derivation Rules.rules (Rules.cut-judgment (telescope whole) (D.number (St.index j)) (D.number d) (telescope (H.cut whole j d)))) j
  (R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (lookup (telescope whole ∷ D.number d ∷ [])) (λ ())) (λ ())
cut whole@(H.bind A ts) j d = St.fin-cases
  (λ j → R.Derivation Rules.rules (Rules.cut-judgment (telescope whole) (D.number (St.index j)) (D.number d) (telescope (H.cut whole j d)))) j
  (R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (lookup (telescope whole ∷ D.number d ∷ [])) (λ ()))
  (λ q → R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))
    (lookup (L.shape A ∷ telescope ts ∷ D.number (St.index q) ∷ D.number d ∷ telescope (H.cut ts q d) ∷ []))
    (one (cut ts q d)))

domain : {rs : St.Ranks k} (ts : H.Telescope n rs r) (j : Fin k)
  → R.Derivation Rules.rules (Rules.domain-judgment (telescope ts) (D.number (St.index j)) (telescope (H.domain-telescope ts j)))
domain (H.end T) ()
domain whole@(H.bind A ts) j = St.fin-cases
  (λ j → R.Derivation Rules.rules (Rules.domain-judgment (telescope whole) (D.number (St.index j)) (telescope (H.domain-telescope whole j)))) j
  (R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) (lookup (L.shape A ∷ telescope ts ∷ [])) (λ ()))
  (λ q → R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) (lookup (L.shape A ∷ telescope ts ∷ D.number (St.index q) ∷ telescope (H.domain-telescope ts q) ∷ [])) (one (domain ts q)))

exposed : {rs : St.Ranks k} (ts : H.Telescope n rs r) (e : Fin (suc k))
  → R.Derivation Rules.rules (Rules.exposed-judgment (telescope ts) (D.number (St.index e)) (L.shape (H.exposed ts e)))
exposed whole@(H.end T) e = St.fin-cases
  (λ e → R.Derivation Rules.rules (Rules.exposed-judgment (telescope whole) (D.number (St.index e)) (L.shape (H.exposed whole e)))) e
  (R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) (lookup (telescope whole ∷ L.shape T ∷ [])) (one (term whole))) (λ ())
exposed whole@(H.bind A ts) e = St.fin-cases
  (λ e → R.Derivation Rules.rules (Rules.exposed-judgment (telescope whole) (D.number (St.index e)) (L.shape (H.exposed whole e)))) e
  (R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) (lookup (telescope whole ∷ L.shape (H.term whole) ∷ [])) (one (term whole)))
  (λ q → R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) (lookup (L.shape A ∷ telescope ts ∷ D.number (St.index q) ∷ L.shape (H.exposed ts q) ∷ [])) (one (exposed ts q)))

stage : (s : St.Scheme) → R.Derivation Rules.rules
  (Equality.head-judgment (D.atom (A.stage s)) (L.shape (H.subject {zero} s)))
stage (St.full h e) = R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))
  (lookup (D.basis h ∷ D.number (St.index e) ∷ telescope (H.fixed {zero} h) ∷ L.shape (H.subject {zero} (St.full h e)) ∷ []))
  (two (fixed {n = zero} h) (exposed (H.fixed {zero} h) e))
stage (St.sort-tail h k e d) = R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))
  (lookup (D.basis h ∷ D.number (St.index k) ∷ D.number (St.index e) ∷ D.number d ∷ telescope (H.fixed {zero} h) ∷ telescope (H.cut (H.fixed {zero} h) k d) ∷ L.shape (H.subject {zero} (St.sort-tail h k e d)) ∷ []))
  (three (fixed {n = zero} h) (cut (H.fixed {zero} h) k d) (exposed (H.cut (H.fixed {zero} h) k d) e))
stage (St.domain-prefix h j e) = R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))
  (lookup (D.basis h ∷ D.number (St.index j) ∷ D.number (St.index e) ∷ telescope (H.fixed {zero} h) ∷ telescope (H.domain-telescope (H.fixed {zero} h) j) ∷ L.shape (H.subject {zero} (St.domain-prefix h j e)) ∷ []))
  (three (fixed {n = zero} h) (domain (H.fixed {zero} h) j) (exposed (H.domain-telescope (H.fixed {zero} h) j) e))

head : (h : A.CatalogueAtom) → R.Derivation Rules.rules (Equality.head-judgment (D.atom h) (L.shape (H.head {zero} h)))
head (A.base (A.K a b)) = R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) (lookup (D.number a ∷ D.number b ∷ [])) (λ ())
head (A.base (A.P a b)) = R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) (lookup (D.number a ∷ D.number b ∷ [])) (λ ())
head (A.base (A.S a b c)) = R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) (lookup (D.number a ∷ D.number b ∷ D.number c ∷ [])) (λ ())
head (A.I1 a) = R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) (lookup (D.number a ∷ [])) (λ ())
head (A.I6 a b) = R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) (lookup (D.number a ∷ D.number b ∷ [])) (λ ())
head (A.I7 a b) = R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) (lookup (D.number a ∷ D.number b ∷ [])) (λ ())
head (A.P3 a b c) = R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) (lookup (D.number a ∷ D.number b ∷ D.number c ∷ [])) (λ ())
head (A.classifier h) = R.apply (E.right 38 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))
  (lookup (D.basis h ∷ telescope (H.fixed {zero} h) ∷ L.shape (H.term (H.fixed {zero} h)) ∷ []))
  (two (fixed {n = zero} h) (term (H.fixed {zero} h)))
head (A.stage s) = stage s
