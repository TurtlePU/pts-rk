(** Write the guarded or selected row on a surviving original leaf. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalConstructors ArithmeticCallBounds ArithmeticPairDeductions ArithmeticFactTransport ArithmeticGuardedStampProgram ArithmeticSelectedStampProgram ArithmeticSelectedStampCases ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalRows.
Module ArithmeticStampCopyLexicalLeafRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage.
Local Abbreviation fs:=(nat->term).
Local Abbreviation bit_tag:=ArithmeticNormalConstructors.leaf_tag.
Local Abbreviation sv:=ArithmeticSelectedStampProgram.VarLeaf.
Local Abbreviation sg:=ArithmeticGuardedStampProgram.Leaf.
Local Abbreviation store_guard:=ArithmeticStampCopyLexicalRows.guard.
Local Abbreviation store_select:=ArithmeticStampCopyLexicalRows.select.
Definition slots (p:fs) j i g c v l a:=match a with 0=>Add (p 19) j|1=>i|2=>g|3=>c|4=>v|7=>l|_=>Zero end.
Record bounds G p (bit:bool) j c l:=Bounds { depth:derives G (Le (Add (p 19) j) (scalar p));code:derives G (Le (unary (bit_tag bit) c) (scalar p));stamp:derives G (Le l (scalar p)) }.
Arguments depth {G p bit j c l} _.
Arguments code {G p bit j c l} _.
Arguments stamp {G p bit j c l} _.
Definition name G p bit j c l (B:bounds G p bit j c l):derives G (Le c (scalar p)).
Proof. eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact (code B)]. Defined.
Definition guard G p bit j c l (T:tables G p) (B:bounds G p bit j c (if bit then l else Zero)):derives G (targetG p j (unary (bit_tag bit) c) (if bit then l else Zero)).
Proof.
 destruct bit;[eapply (store_guard G p (sg true) (slots p j Zero Zero c Zero l) T)|eapply (store_guard G p (sg false) (slots p j Zero Zero c Zero Zero) T)];try exact (depth B);try exact (code B);try exact (stamp B);try exact tt.
 all: intros [|[|[|[|[|[|[|[|z]]]]]]]] e;cbn [slots];first [exact (depth B)|exact (name _ _ _ _ _ _ B)|exact (stamp B)|apply zero|cbn in e;lia].
Defined.
Definition sort G p j i c (T:tables G p) (B:bounds G p false j c Zero) (I:derives G (Le i (scalar p))) (W:derives G (Le (p 8) (scalar p))):
 derives G (targetS p j i (unary TSort c) Zero (p 8)).
Proof.
 eapply (store_select G p ArithmeticSelectedStampProgram.SortLeaf (slots p j i (p 8) c Zero Zero) T);first [exact (depth B)|exact I|exact W|exact (code B)|apply zero|apply eq_reflexivity|exact tt|idtac].
 intros [|[|[|[|z]]]] e;cbn [slots];first [exact (depth B)|exact I|exact W|exact (name _ _ _ _ _ _ B)|cbn in e;lia].
Defined.
Definition variable G p j i c v l o (T:tables G p) (B:bounds G p true j c l) (I:derives G (Le i (scalar p))) (W:derives G (Le (p 8) (scalar p)))
 (H:derives G (match o with Datatypes.Eq=>Eq l (p 8)|Lt=>Le (Succ v) i|Gt=>Le (Succ i) v end))
 (N:derives G (ArithmeticCheckerFacts.fact (p 5) (Succ(p 4)) Natural [c;if match o with Datatypes.Eq=>true|_=>false end then i else v])):
 derives G (targetS p j i (unary TVar c) l (p 8)).
Proof.
 pose (v':=match o with Datatypes.Eq=>i|_=>v end);pose (add:=store_select G p (sv o) (slots p j i (p 8) c v' l) T).
 destruct o;[eapply ArithmeticFactTransport.transport;[|apply add];[repeat split;first [apply symmetry;exact H|apply eq_reflexivity|exact tt]|..]|apply add|apply add];try exact (depth B);try exact I;try exact W;try exact (code B);try exact (stamp B);try apply eq_reflexivity;try (apply and_intro;[exact H|apply eq_reflexivity]);try exact N.
 all: intros [|[|[|[|[|[|[|[|z]]]]]]]] e;cbn [slots];first [exact (depth B)|exact I|exact W|exact (name _ _ _ _ _ _ B)|exact (ArithmeticStampCopyLexicalRows.numeral _ _ _ _ N 1)|exact (stamp B)|apply zero|cbn in e;lia].
Defined.
End ArithmeticStampCopyLexicalLeafRows.
Print Assumptions ArithmeticStampCopyLexicalLeafRows.variable.
