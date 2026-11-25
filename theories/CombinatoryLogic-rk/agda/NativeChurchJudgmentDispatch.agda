{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchJudgmentDispatch where

-- Actual native judgment-tag dispatch, including arbitrary constructor fields.
-- The finite method table supplies the numerical bound; no source proof or
-- computation result is supplied as a native operation argument.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import CatalogueStages as St
import CombinatoryDataTree as D
import NativeTyping as N
import NativeChurchTree as Tree
import NativeChurchTreeConstructors as Node
import NativeChurchTreeView as View
import NativeChurchTagDispatch as Tag
import NativeChurchTagProgram as Program
import NativeConfluence as Confluence
import BoundedReduction as R
private variable n : Nat

input-rank : (r bound : Nat) → Nat
input-rank r bound = View.input-rank (Tag.input-rank r bound)
apply : (r bound : Nat) → N.Term n → N.Term n → (Fin (suc bound) → N.Term n) → N.Term n
apply r bound J X xs = Program.apply r bound
  (View.left (Tag.input-rank r bound) (View.view (Tag.input-rank r bound) J)) X xs
apply-typed : {Γ : N.Context n} {J X : N.Term n} (r k : Nat) (xs : Fin (suc k) → N.Term n)
  → N.Typ Γ J (Tree.code-type (input-rank r k)) → N.Typ Γ X (R.U r)
  → ((i : Fin (suc k)) → N.Typ Γ (xs i) X) → N.Typ Γ (apply r k J X xs) X
apply-typed r k xs hJ hX hxs = Program.apply-typed r k xs
  (View.left-typed (Tag.input-rank r k) (View.view-typed (Tag.input-rank r k) hJ)) hX hxs
apply-types : {Γ : N.Context n} {J : N.Term n} (q k : Nat) (xs : Fin (suc k) → N.Term n)
  → N.Typ Γ J (Tree.code-type (input-rank zero k))
  → ((i : Fin (suc k)) → N.Typ Γ (xs i) (R.U q))
  → N.Typ Γ (apply zero k J (R.U q) xs) (R.U q)
apply-types q k xs hJ hxs = apply-typed zero k xs hJ (N.universe q) hxs

-- Fields are arbitrary native terms, including open handler variables.
-- Only the fixed constructor tag is a literal numeral.
constructor-beta : (r k : Nat) (i : Fin (suc k)) (fields X : N.Term n)
  (xs : Fin (suc k) → N.Term n)
  → N.Beta
      (apply r k (Node.node (input-rank r k) (Tree.encode (input-rank r k) (D.number (St.index i))) fields) X xs)
      (xs i)
constructor-beta r k i fields X xs = N.beta-trans
  (Program.congruence r k X xs
    (N.beta-trans (Confluence.steps-beta (View.left-node (Tag.input-rank r k)
      (Tree.encode (input-rank r k) (D.number (St.index i))) fields))
      (View.lower-encoded (Tag.input-rank r k) (D.number (St.index i)))))
  (Confluence.steps-beta (Program.tag-beta r k i X xs))
quoted-beta : (r k : Nat) (i : Fin (suc k)) (fields : D.Tree) (X : N.Term n)
  (xs : Fin (suc k) → N.Term n)
  → N.Beta (apply r k (Tree.encode (input-rank r k) (D.tag (St.index i) fields)) X xs) (xs i)
quoted-beta r k i fields X xs = N.beta-trans
  (Program.congruence r k X xs (View.left-encoded (Tag.input-rank r k) (D.number (St.index i)) fields))
  (Confluence.steps-beta (Program.tag-beta r k i X xs))
